//! A small CDCL SAT solver: two watched literals with blockers, first-UIP learning with local minimization,
//! VSIDS on an indexed heap, phase saving, Luby restarts, and LBD-ranked removal of learnt clauses.

pub type Lit = u32;
pub const NO_REASON: u32 = u32::MAX;

#[inline]
pub fn mk(v: usize, negated: bool) -> Lit {
    ((v as u32) << 1) | negated as u32
}
#[inline]
pub fn var(l: Lit) -> usize {
    (l >> 1) as usize
}
#[inline]
pub fn not(l: Lit) -> Lit {
    l ^ 1
}
#[inline]
pub fn is_neg(l: Lit) -> bool {
    l & 1 == 1
}

const F: u8 = 0;
const T: u8 = 1;
const U: u8 = 2;

#[inline]
fn value(assigns: &[u8], l: Lit) -> u8 {
    let a = assigns[var(l)];
    if a == U { U } else { a ^ (l & 1) as u8 }
}

struct Clause {
    lits: Vec<Lit>,
    learnt: bool,
    lbd: u32,
    /// The proof step that derived it (NO_STEP for a problem clause or when no proof is kept).
    step: u32,
}

const NO_STEP: u32 = u32::MAX;

/// One line of a refutation.
pub enum Step {
    /// A clause the solver derived: it must follow by unit propagation from what is there.
    Learn(Vec<Lit>),
    /// The solver dropped the clause derived at this step index: the checker may drop it too.
    Forget(u32),
}

#[derive(Clone, Copy)]
struct Watch {
    cref: u32,
    blocker: Lit,
}

/// Max-heap of variables by activity, with each variable's position kept so a bump can re-sort it.
struct Heap {
    heap: Vec<u32>,
    pos: Vec<i32>,
}

impl Heap {
    fn new(n: usize) -> Self {
        Self {
            heap: (0..n as u32).collect(),
            pos: (0..n as i32).collect(),
        }
    }
    fn up(&mut self, mut i: usize, act: &[f64]) {
        let x = self.heap[i];
        while i > 0 {
            let p = (i - 1) / 2;
            if act[x as usize] <= act[self.heap[p] as usize] {
                break;
            }
            self.heap[i] = self.heap[p];
            self.pos[self.heap[i] as usize] = i as i32;
            i = p;
        }
        self.heap[i] = x;
        self.pos[x as usize] = i as i32;
    }
    fn down(&mut self, mut i: usize, act: &[f64]) {
        let x = self.heap[i];
        let n = self.heap.len();
        loop {
            let l = 2 * i + 1;
            if l >= n {
                break;
            }
            let r = l + 1;
            let c = if r < n && act[self.heap[r] as usize] > act[self.heap[l] as usize] {
                r
            } else {
                l
            };
            if act[self.heap[c] as usize] <= act[x as usize] {
                break;
            }
            self.heap[i] = self.heap[c];
            self.pos[self.heap[i] as usize] = i as i32;
            i = c;
        }
        self.heap[i] = x;
        self.pos[x as usize] = i as i32;
    }
    fn insert(&mut self, v: usize, act: &[f64]) {
        if self.pos[v] >= 0 {
            return;
        }
        let i = self.heap.len();
        self.heap.push(v as u32);
        self.pos[v] = i as i32;
        self.up(i, act);
    }
    fn bumped(&mut self, v: usize, act: &[f64]) {
        if self.pos[v] >= 0 {
            self.up(self.pos[v] as usize, act);
        }
    }
    fn pop(&mut self, act: &[f64]) -> Option<usize> {
        let top = *self.heap.first()?;
        let last = self.heap.pop().unwrap();
        self.pos[top as usize] = -1;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.pos[last as usize] = 0;
            self.down(0, act);
        }
        Some(top as usize)
    }
}

#[derive(Default, Clone, Debug)]
pub struct Stats {
    pub conflicts: u64,
    pub decisions: u64,
    pub propagations: u64,
    pub restarts: u64,
    pub reductions: u64,
    pub learnt_lits: u64,
    pub removed_by_minimization: u64,
}

pub struct Solver {
    nvars: usize,
    clauses: Vec<Clause>,
    watches: Vec<Vec<Watch>>,
    assigns: Vec<u8>,
    level: Vec<u32>,
    reason: Vec<u32>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    activity: Vec<f64>,
    var_inc: f64,
    heap: Heap,
    phase: Vec<bool>,
    seen: Vec<bool>,
    ok: bool,
    num_learnts: usize,
    max_learnts: usize,
    /// Restart when recent learnt clauses are worse (higher LBD) than the run's average, instead of on the
    /// Luby schedule.
    pub dynamic_restarts: bool,
    /// Also remove literals implied through chains of reasons, not only by one reason clause.
    pub deep_minimization: bool,
    /// Every learnt clause in the order it was derived, and when each was dropped: a refutation the checker
    /// can replay.
    pub proof: Option<Vec<Step>>,
    pub stats: Stats,
}

impl Solver {
    pub fn new(nvars: usize) -> Self {
        Self {
            nvars,
            clauses: Vec::new(),
            watches: vec![Vec::new(); 2 * nvars],
            assigns: vec![U; nvars],
            level: vec![0; nvars],
            reason: vec![NO_REASON; nvars],
            trail: Vec::new(),
            trail_lim: Vec::new(),
            qhead: 0,
            activity: vec![0.0; nvars],
            var_inc: 1.0,
            heap: Heap::new(nvars),
            phase: vec![false; nvars],
            seen: vec![false; nvars],
            ok: true,
            num_learnts: 0,
            max_learnts: 4000,
            dynamic_restarts: std::env::var("SATLAB_RESTART").map_or(true, |v| v != "luby"),
            deep_minimization: std::env::var("SATLAB_MIN").map_or(true, |v| v != "local"),
            proof: None,
            stats: Stats::default(),
        }
    }

    pub fn record_proof(&mut self) {
        self.proof = Some(Vec::new());
    }

    fn decision_level(&self) -> u32 {
        self.trail_lim.len() as u32
    }

    fn enqueue(&mut self, l: Lit, reason: u32) {
        let v = var(l);
        debug_assert!(self.assigns[v] == U);
        self.assigns[v] = !is_neg(l) as u8;
        self.level[v] = self.decision_level();
        self.reason[v] = reason;
        self.trail.push(l);
    }

    fn attach(&mut self, cref: u32) {
        let c = &self.clauses[cref as usize];
        let (a, b) = (c.lits[0], c.lits[1]);
        self.watches[a as usize].push(Watch { cref, blocker: b });
        self.watches[b as usize].push(Watch { cref, blocker: a });
    }

    /// Adds a problem clause. Only before `solve`. Returns false once the formula is known unsatisfiable.
    pub fn add_clause(&mut self, lits: &[Lit]) -> bool {
        if !self.ok {
            return false;
        }
        debug_assert!(self.decision_level() == 0);
        let mut c: Vec<Lit> = lits.to_vec();
        c.sort_unstable();
        c.dedup();
        // A literal and its negation are neighbours after sorting.
        if c.windows(2).any(|w| w[0] == not(w[1])) {
            return true;
        }
        if c.iter().any(|&l| value(&self.assigns, l) == T) {
            return true;
        }
        c.retain(|&l| value(&self.assigns, l) != F);
        match c.len() {
            0 => self.ok = false,
            1 => {
                self.enqueue(c[0], NO_REASON);
                self.ok = self.propagate().is_none();
            }
            _ => {
                self.clauses.push(Clause {
                    lits: c,
                    learnt: false,
                    lbd: 0,
                    step: NO_STEP,
                });
                self.attach(self.clauses.len() as u32 - 1);
            }
        }
        self.ok
    }

    /// Unit propagation. Returns the clause that became false, if any.
    fn propagate(&mut self) -> Option<u32> {
        let mut conflict = None;
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            self.stats.propagations += 1;
            let fl = not(p);
            let mut ws = std::mem::take(&mut self.watches[fl as usize]);
            let (mut i, mut j) = (0, 0);
            while i < ws.len() {
                let w = ws[i];
                i += 1;
                if value(&self.assigns, w.blocker) == T {
                    ws[j] = w;
                    j += 1;
                    continue;
                }
                let lits = &mut self.clauses[w.cref as usize].lits;
                if lits[0] == fl {
                    lits.swap(0, 1);
                }
                let first = lits[0];
                let keep = Watch {
                    cref: w.cref,
                    blocker: first,
                };
                if first != w.blocker && value(&self.assigns, first) == T {
                    ws[j] = keep;
                    j += 1;
                    continue;
                }
                let mut moved = false;
                for k in 2..lits.len() {
                    if value(&self.assigns, lits[k]) != F {
                        lits.swap(1, k);
                        self.watches[lits[1] as usize].push(keep);
                        moved = true;
                        break;
                    }
                }
                if moved {
                    continue;
                }
                ws[j] = keep;
                j += 1;
                if value(&self.assigns, first) == F {
                    while i < ws.len() {
                        ws[j] = ws[i];
                        j += 1;
                        i += 1;
                    }
                    self.qhead = self.trail.len();
                    conflict = Some(w.cref);
                } else {
                    self.enqueue(first, w.cref);
                }
            }
            ws.truncate(j);
            self.watches[fl as usize] = ws;
            if conflict.is_some() {
                break;
            }
        }
        conflict
    }

    fn bump_var(&mut self, v: usize) {
        self.activity[v] += self.var_inc;
        if self.activity[v] > 1e100 {
            for a in &mut self.activity {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        self.heap.bumped(v, &self.activity);
    }

    /// First-UIP conflict analysis. Returns the learnt clause (asserting literal first, a literal of the
    /// backjump level second), the backjump level and the clause's LBD.
    fn analyze(&mut self, mut confl: u32) -> (Vec<Lit>, u32, u32) {
        let cur = self.decision_level();
        let mut learnt: Vec<Lit> = vec![0];
        let mut counter = 0i32;
        let mut p: Lit = u32::MAX;
        let mut idx = self.trail.len();
        loop {
            debug_assert!(confl != NO_REASON);
            for k in 0..self.clauses[confl as usize].lits.len() {
                let q = self.clauses[confl as usize].lits[k];
                if q == p {
                    continue;
                }
                let v = var(q);
                if !self.seen[v] && self.level[v] > 0 {
                    self.bump_var(v);
                    self.seen[v] = true;
                    if self.level[v] >= cur {
                        counter += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }
            loop {
                idx -= 1;
                if self.seen[var(self.trail[idx])] {
                    break;
                }
            }
            p = self.trail[idx];
            confl = self.reason[var(p)];
            self.seen[var(p)] = false;
            counter -= 1;
            if counter <= 0 {
                break;
            }
        }
        learnt[0] = not(p);

        // Local minimization: a literal whose reason holds only literals already in the clause (or fixed at
        // level 0) follows from them, so it can go.
        let before: Vec<Lit> = learnt[1..].to_vec();
        let levels_in_clause = before
            .iter()
            .fold(0u32, |m, &q| m | 1 << (self.level[var(q)] & 31));
        let mut marked: Vec<usize> = Vec::new();
        let mut kept = 1;
        for i in 1..learnt.len() {
            let q = learnt[i];
            let r = self.reason[var(q)];
            let redundant = r != NO_REASON
                && if self.deep_minimization {
                    self.implied_by_clause(q, levels_in_clause, &mut marked)
                } else {
                    self.clauses[r as usize]
                        .lits
                        .iter()
                        .all(|&x| var(x) == var(q) || self.seen[var(x)] || self.level[var(x)] == 0)
                };
            if !redundant {
                learnt[kept] = q;
                kept += 1;
            }
        }
        self.stats.removed_by_minimization += (learnt.len() - kept) as u64;
        learnt.truncate(kept);
        for q in before {
            self.seen[var(q)] = false;
        }
        for v in marked {
            self.seen[v] = false;
        }

        let mut bt = 0;
        if learnt.len() > 1 {
            let mut best = 1;
            for i in 2..learnt.len() {
                if self.level[var(learnt[i])] > self.level[var(learnt[best])] {
                    best = i;
                }
            }
            learnt.swap(1, best);
            bt = self.level[var(learnt[1])];
        }
        let mut levels: Vec<u32> = learnt.iter().map(|&l| self.level[var(l)]).collect();
        levels[0] = cur;
        levels.sort_unstable();
        levels.dedup();
        self.stats.learnt_lits += learnt.len() as u64;
        (learnt, bt, levels.len() as u32)
    }

    /// Is the false literal `q` forced by the clause's other literals, following reasons as deep as needed?
    /// Variables proved forced on the way are marked in `seen` (and listed in `marked`) so later calls reuse them.
    /// `levels` is a bit set of the decision levels in the clause: a literal of another level can't be forced by it.
    fn implied_by_clause(&mut self, q: Lit, levels: u32, marked: &mut Vec<usize>) -> bool {
        let top = marked.len();
        let mut stack = vec![q];
        while let Some(p) = stack.pop() {
            let r = self.reason[var(p)] as usize;
            for k in 0..self.clauses[r].lits.len() {
                let x = self.clauses[r].lits[k];
                let v = var(x);
                if v == var(p) || self.seen[v] || self.level[v] == 0 {
                    continue;
                }
                if self.reason[v] != NO_REASON && levels & (1 << (self.level[v] & 31)) != 0 {
                    self.seen[v] = true;
                    marked.push(v);
                    stack.push(x);
                } else {
                    for &m in &marked[top..] {
                        self.seen[m] = false;
                    }
                    marked.truncate(top);
                    return false;
                }
            }
        }
        true
    }

    fn cancel_until(&mut self, lvl: u32) {
        if self.decision_level() <= lvl {
            return;
        }
        let start = self.trail_lim[lvl as usize];
        for i in (start..self.trail.len()).rev() {
            let l = self.trail[i];
            let v = var(l);
            self.phase[v] = !is_neg(l);
            self.assigns[v] = U;
            self.reason[v] = NO_REASON;
            self.heap.insert(v, &self.activity);
        }
        self.trail.truncate(start);
        self.trail_lim.truncate(lvl as usize);
        self.qhead = start;
    }

    /// At level 0 with propagation done: drops satisfied clauses and the worse half of the learnt ones, strips
    /// false literals, and rebuilds the watch lists.
    fn reduce_db(&mut self, drop_learnts: bool) {
        debug_assert!(self.decision_level() == 0 && self.qhead == self.trail.len());
        for &l in &self.trail {
            self.reason[var(l)] = NO_REASON;
        }
        let mut lbd_limit = u32::MAX;
        let mut len_limit = usize::MAX;
        if drop_learnts {
            let mut ranks: Vec<(u32, usize)> = self
                .clauses
                .iter()
                .filter(|c| c.learnt && c.lbd > 2)
                .map(|c| (c.lbd, c.lits.len()))
                .collect();
            ranks.sort_unstable();
            if let Some(&(lbd, len)) = ranks.get(ranks.len() / 2) {
                lbd_limit = lbd;
                len_limit = len;
            }
            self.stats.reductions += 1;
        }
        let old = std::mem::take(&mut self.clauses);
        self.num_learnts = 0;
        for mut c in old {
            let ranked_out =
                c.learnt && c.lbd > 2 && (c.lbd, c.lits.len()) > (lbd_limit, len_limit);
            if ranked_out || c.lits.iter().any(|&l| value(&self.assigns, l) == T) {
                if let (Some(p), true) = (&mut self.proof, c.step != NO_STEP) {
                    p.push(Step::Forget(c.step));
                }
                continue;
            }
            c.lits.retain(|&l| value(&self.assigns, l) != F);
            debug_assert!(c.lits.len() >= 2);
            self.num_learnts += c.learnt as usize;
            self.clauses.push(c);
        }
        for w in &mut self.watches {
            w.clear();
        }
        for cref in 0..self.clauses.len() as u32 {
            self.attach(cref);
        }
    }

    /// Some(true): satisfiable (see `model`); Some(false): unsatisfiable; None: the conflict limit ran out.
    pub fn solve(&mut self, conflict_limit: Option<u64>) -> Option<bool> {
        if !self.ok {
            return Some(false);
        }
        let mut restart_no = 0u64;
        let mut budget = 100 * luby(restart_no);
        let mut since_restart = 0u64;
        let mut tidy = true;
        // The last 50 learnt clauses' LBDs against the average of all of them.
        let mut recent: std::collections::VecDeque<u32> =
            std::collections::VecDeque::with_capacity(50);
        let (mut recent_sum, mut lbd_sum) = (0u64, 0u64);
        loop {
            if let Some(confl) = self.propagate() {
                self.stats.conflicts += 1;
                since_restart += 1;
                if self.decision_level() == 0 {
                    self.ok = false;
                    if let Some(p) = &mut self.proof {
                        p.push(Step::Learn(Vec::new()));
                    }
                    return Some(false);
                }
                let (learnt, bt, lbd) = self.analyze(confl);
                self.cancel_until(bt);
                lbd_sum += lbd as u64;
                recent_sum += lbd as u64;
                recent.push_back(lbd);
                if recent.len() > 50 {
                    recent_sum -= recent.pop_front().unwrap() as u64;
                }
                let mut step = NO_STEP;
                if let Some(p) = &mut self.proof {
                    step = p.len() as u32;
                    p.push(Step::Learn(learnt.clone()));
                }
                if learnt.len() == 1 {
                    self.enqueue(learnt[0], NO_REASON);
                    tidy = true;
                } else {
                    let first = learnt[0];
                    self.clauses.push(Clause {
                        lits: learnt,
                        learnt: true,
                        lbd,
                        step,
                    });
                    let cref = self.clauses.len() as u32 - 1;
                    self.attach(cref);
                    self.num_learnts += 1;
                    self.enqueue(first, cref);
                }
                self.var_inc /= 0.95;
                continue;
            }
            if self.decision_level() == 0 {
                let too_many = self.num_learnts >= self.max_learnts;
                if too_many || tidy {
                    self.reduce_db(too_many);
                    if too_many {
                        self.max_learnts += self.max_learnts / 10 + 500;
                    }
                    tidy = false;
                }
            }
            let due = if self.dynamic_restarts {
                recent.len() == 50
                    && recent_sum as f64 / 50.0 * 0.8 > lbd_sum as f64 / self.stats.conflicts as f64
            } else {
                since_restart >= budget
            };
            if due {
                recent.clear();
                recent_sum = 0;
                if conflict_limit.is_some_and(|limit| self.stats.conflicts >= limit) {
                    return None;
                }
                self.stats.restarts += 1;
                restart_no += 1;
                budget = 100 * luby(restart_no);
                since_restart = 0;
                self.cancel_until(0);
                continue;
            }
            let mut next = None;
            while let Some(v) = self.heap.pop(&self.activity) {
                if self.assigns[v] == U {
                    next = Some(v);
                    break;
                }
            }
            let Some(v) = next else { return Some(true) };
            self.stats.decisions += 1;
            self.trail_lim.push(self.trail.len());
            self.enqueue(mk(v, !self.phase[v]), NO_REASON);
        }
    }

    /// The satisfying assignment after `solve` returned Some(true).
    pub fn model(&self) -> Vec<bool> {
        (0..self.nvars).map(|v| self.assigns[v] == T).collect()
    }
}

/// The Luby sequence 1 1 2 1 1 2 4 1 1 2 1 1 2 4 8 ... (index from 0).
fn luby(mut x: u64) -> u64 {
    let (mut size, mut seq) = (1u64, 0u32);
    while size < x + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    while size - 1 != x {
        size = (size - 1) >> 1;
        seq -= 1;
        x %= size;
    }
    1 << seq
}

#[cfg(test)]
mod tests {
    #[test]
    fn luby_prefix() {
        let got: Vec<u64> = (0..15).map(super::luby).collect();
        assert_eq!(got, [1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8]);
    }
}
