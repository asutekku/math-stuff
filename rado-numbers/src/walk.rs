//! Local search for satisfiable formulas (probSAT, Balint and Schoning 2012): start from a random assignment,
//! pick a false clause at random, and flip one of its variables, preferring the ones whose flip makes few
//! other clauses false. It can only ever answer "satisfiable"; it proves nothing when it finds no assignment.

use crate::solver::{Lit, is_neg, mk, not, var};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }
}

const ABSENT: u32 = u32::MAX;

/// Returns a satisfying assignment, or None when `max_flips` ran out. `cb` sets how strongly a variable that
/// would break clauses is avoided: its weight is (1 + clauses broken)^-cb.
pub fn walk(
    nvars: usize,
    cnf: &[Vec<Lit>],
    max_flips: u64,
    seed: u64,
    cb: f64,
) -> Option<(Vec<bool>, u64)> {
    let mut clauses: Vec<Vec<Lit>> = Vec::with_capacity(cnf.len());
    for c in cnf {
        let mut c = c.clone();
        c.sort_unstable();
        c.dedup();
        if c.windows(2).any(|w| w[0] == not(w[1])) {
            continue;
        }
        if c.is_empty() {
            return None;
        }
        clauses.push(c);
    }
    let mut occ: Vec<Vec<u32>> = vec![Vec::new(); 2 * nvars];
    for (i, c) in clauses.iter().enumerate() {
        for &l in c {
            occ[l as usize].push(i as u32);
        }
    }
    let mut rng = Rng(seed | 1);
    let mut val: Vec<bool> = (0..nvars).map(|_| rng.next() & 1 == 1).collect();
    // Per clause: how many literals are true, and the XOR of their variables (the variable itself when one is).
    let mut num_true = vec![0u32; clauses.len()];
    let mut true_xor = vec![0u32; clauses.len()];
    // Per variable: the clauses it alone keeps true (flipping it breaks them).
    let mut breaks = vec![0u32; nvars];
    let mut unsat: Vec<u32> = Vec::new();
    let mut unsat_pos = vec![ABSENT; clauses.len()];
    for (i, c) in clauses.iter().enumerate() {
        for &l in c {
            if val[var(l)] != is_neg(l) {
                num_true[i] += 1;
                true_xor[i] ^= var(l) as u32;
            }
        }
        match num_true[i] {
            0 => {
                unsat_pos[i] = unsat.len() as u32;
                unsat.push(i as u32);
            }
            1 => breaks[true_xor[i] as usize] += 1,
            _ => {}
        }
    }
    let table: Vec<f64> = (0..64).map(|b| (1.0 + b as f64).powf(-cb)).collect();
    let mut weights: Vec<f64> = Vec::new();
    for flips in 0..max_flips {
        if unsat.is_empty() {
            return Some((val, flips));
        }
        let c = unsat[(rng.next() % unsat.len() as u64) as usize] as usize;
        weights.clear();
        let mut sum = 0.0;
        for &l in &clauses[c] {
            sum += table[(breaks[var(l)] as usize).min(table.len() - 1)];
            weights.push(sum);
        }
        let r = rng.unit() * sum;
        let pick = weights
            .iter()
            .position(|&w| r < w)
            .unwrap_or(weights.len() - 1);
        let v = var(clauses[c][pick]);

        val[v] = !val[v];
        let now_true = mk(v, !val[v]);
        for &ci in &occ[not(now_true) as usize] {
            let ci = ci as usize;
            num_true[ci] -= 1;
            true_xor[ci] ^= v as u32;
            match num_true[ci] {
                0 => {
                    breaks[v] -= 1;
                    unsat_pos[ci] = unsat.len() as u32;
                    unsat.push(ci as u32);
                }
                1 => breaks[true_xor[ci] as usize] += 1,
                _ => {}
            }
        }
        for &ci in &occ[now_true as usize] {
            let ci = ci as usize;
            num_true[ci] += 1;
            true_xor[ci] ^= v as u32;
            match num_true[ci] {
                1 => {
                    breaks[v] += 1;
                    let at = unsat_pos[ci] as usize;
                    let last = unsat.pop().unwrap();
                    if last as usize != ci {
                        unsat[at] = last;
                        unsat_pos[last as usize] = at as u32;
                    }
                    unsat_pos[ci] = ABSENT;
                }
                2 => breaks[(true_xor[ci] ^ v as u32) as usize] -= 1,
                _ => {}
            }
        }
    }
    None
}
