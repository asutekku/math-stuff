//! An independent checker for the solver's refutations. Each learnt clause must follow from the formula and the
//! clauses before it by unit propagation alone (reverse unit propagation, RUP): assume all its literals false,
//! propagate, and a clause must become false. The proof is accepted when the formula with the checked clauses
//! is refuted by propagation with no assumption.
//!
//! Shares no code with the solver beyond the literal encoding.

use crate::solver::{Lit, Step, is_neg, not, var};

const F: u8 = 0;
const T: u8 = 1;
const U: u8 = 2;

pub struct Checker {
    assigns: Vec<u8>,
    trail: Vec<Lit>,
    clauses: Vec<Vec<Lit>>,
    watches: Vec<Vec<u32>>,
    /// The clauses so far are refuted by propagation alone.
    refuted: bool,
}

impl Checker {
    pub fn new(nvars: usize) -> Self {
        Self {
            assigns: vec![U; nvars],
            trail: Vec::new(),
            clauses: Vec::new(),
            watches: vec![Vec::new(); 2 * nvars],
            refuted: false,
        }
    }

    fn val(&self, l: Lit) -> u8 {
        let a = self.assigns[var(l)];
        if a == U { U } else { a ^ (l & 1) as u8 }
    }

    fn set(&mut self, l: Lit) {
        self.assigns[var(l)] = !is_neg(l) as u8;
        self.trail.push(l);
    }

    /// Propagates the trail from `head`. True when a clause became false.
    fn propagate(&mut self, mut head: usize) -> bool {
        while head < self.trail.len() {
            let fl = not(self.trail[head]);
            head += 1;
            let ws = std::mem::take(&mut self.watches[fl as usize]);
            let mut kept = Vec::with_capacity(ws.len());
            let mut conflict = false;
            for (n, &cref) in ws.iter().enumerate() {
                let c = cref as usize;
                if self.clauses[c].is_empty() {
                    continue; // forgotten: its watch goes too
                }
                if self.clauses[c][0] == fl {
                    self.clauses[c].swap(0, 1);
                }
                let other = self.clauses[c][0];
                if self.val(other) == T {
                    kept.push(cref);
                    continue;
                }
                let found = (2..self.clauses[c].len()).find(|&k| self.val(self.clauses[c][k]) != F);
                if let Some(k) = found {
                    self.clauses[c].swap(1, k);
                    let w = self.clauses[c][1];
                    self.watches[w as usize].push(cref);
                    continue;
                }
                kept.push(cref);
                if self.val(other) == F {
                    kept.extend_from_slice(&ws[n + 1..]);
                    conflict = true;
                    break;
                }
                self.set(other);
            }
            self.watches[fl as usize] = kept;
            if conflict {
                return true;
            }
        }
        false
    }

    /// Adds a clause as given (a formula clause, or a lemma that passed `follows`). Returns where it is kept,
    /// unless it was a unit, already true, or refuted the formula.
    pub fn add(&mut self, lits: &[Lit]) -> Option<u32> {
        if self.refuted {
            return None;
        }
        let mut c: Vec<Lit> = lits.to_vec();
        c.sort_unstable();
        c.dedup();
        if c.windows(2).any(|w| w[0] == not(w[1])) || c.iter().any(|&l| self.val(l) == T) {
            return None;
        }
        // The assignment outside a check is permanent: literals false under it never come back.
        c.retain(|&l| self.val(l) != F);
        match c.len() {
            0 => self.refuted = true,
            1 => {
                let head = self.trail.len();
                self.set(c[0]);
                self.refuted = self.propagate(head);
            }
            _ => {
                let cref = self.clauses.len() as u32;
                self.watches[c[0] as usize].push(cref);
                self.watches[c[1] as usize].push(cref);
                self.clauses.push(c);
                return Some(cref);
            }
        }
        None
    }

    /// Drops a kept clause. What it already forced outside a check stays: that still follows from the formula.
    pub fn forget(&mut self, cref: u32) {
        self.clauses[cref as usize] = Vec::new();
    }

    /// Does the clause follow by unit propagation from what was added so far?
    pub fn follows(&mut self, lits: &[Lit]) -> bool {
        if self.refuted {
            return true;
        }
        let mark = self.trail.len();
        let mut holds = false;
        for &l in lits {
            match self.val(l) {
                T => {
                    holds = true;
                    break;
                }
                U => self.set(not(l)),
                _ => {}
            }
        }
        let holds = holds || self.propagate(mark);
        for i in mark..self.trail.len() {
            self.assigns[var(self.trail[i])] = U;
        }
        self.trail.truncate(mark);
        holds
    }

    pub fn refuted(&self) -> bool {
        self.refuted
    }
}

/// Replays a refutation. Ok(number of lemmas checked) or the first lemma that does not follow.
pub fn check_refutation(nvars: usize, cnf: &[Vec<Lit>], steps: &[Step]) -> Result<usize, String> {
    let mut ck = Checker::new(nvars);
    for c in cnf {
        ck.add(c);
    }
    let mut kept_at: Vec<Option<u32>> = vec![None; steps.len()];
    let mut lemmas = 0;
    for (n, step) in steps.iter().enumerate() {
        if ck.refuted() {
            return Ok(lemmas);
        }
        match step {
            Step::Learn(lemma) => {
                if !ck.follows(lemma) {
                    return Err(format!(
                        "step {n} of {} does not follow by unit propagation: {lemma:?}",
                        steps.len()
                    ));
                }
                kept_at[n] = ck.add(lemma);
                lemmas += 1;
            }
            Step::Forget(of) => {
                if let Some(cref) = kept_at[*of as usize].take() {
                    ck.forget(cref);
                }
            }
        }
    }
    if ck.refuted() {
        Ok(lemmas)
    } else {
        Err("the lemmas do not refute the formula".into())
    }
}
