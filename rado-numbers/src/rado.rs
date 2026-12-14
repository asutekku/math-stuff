//! The 2-colour Rado numbers for x_1^2 + x_2^2 + ... + x_n^2 = z^2 (OEIS A250026): the least N such that
//! every red/blue colouring of 1..=N has a solution in one colour. The x_i may repeat.
//!
//! A solution uses some set T of distinct values plus z, so it forbids "T and z all one colour". There are far
//! too many such sets to list up front, so they are found on demand: solve with the sets known so far, test the
//! colouring that comes back exactly, and add the solutions it contains. When the solver says "no colouring",
//! that holds for the full problem (every clause used comes from a real solution); when a colouring passes the
//! exact test, it is a real one.

use crate::problems::Cnf;
use crate::solver::mk;
use std::collections::HashSet;

/// A solution: z, and how many times each value is used. The counts add up to n, count * value^2 to z^2.
#[derive(Clone)]
pub struct Solution {
    pub z: usize,
    pub parts: Vec<(usize, usize)>,
}

fn bit(words: &[u64], i: usize) -> bool {
    words[i / 64] >> (i % 64) & 1 == 1
}

/// dst |= src << by
fn or_shifted(dst: &mut [u64], src: &[u64], by: usize) {
    let (ws, bs) = (by / 64, by % 64);
    for i in ws..dst.len() {
        let mut w = src[i - ws] << bs;
        if bs > 0 && i > ws {
            w |= src[i - ws - 1] >> (64 - bs);
        }
        dst[i] |= w;
    }
}

/// z^2 as a sum of exactly n squares of members of `set` (repeats allowed): the members used, or None.
fn represent(set: &[usize], n: usize, z: usize) -> Option<Vec<usize>> {
    let target = z * z;
    let usable: Vec<usize> = set.iter().copied().filter(|&t| t * t <= target).collect();
    let words = target / 64 + 1;
    // reach[c]: the sums of exactly c squares.
    let mut reach = vec![vec![0u64; words]; n + 1];
    reach[0][0] = 1;
    for c in 0..n {
        let (done, rest) = reach.split_at_mut(c + 1);
        for &t in &usable {
            or_shifted(&mut rest[0], &done[c], t * t);
        }
    }
    if !bit(&reach[n], target) {
        return None;
    }
    // Walk back, reusing values already taken where possible so few distinct values are used.
    let mut used: Vec<usize> = Vec::new();
    let mut picked: Vec<usize> = Vec::with_capacity(n);
    let mut sum = target;
    for c in (1..=n).rev() {
        let fits = |t: usize| t * t <= sum && bit(&reach[c - 1], sum - t * t);
        let t = used
            .iter()
            .copied()
            .find(|&t| fits(t))
            .or_else(|| usable.iter().rev().copied().find(|&t| fits(t)))
            .expect("a reachable sum has a last square");
        if !used.contains(&t) {
            used.push(t);
        }
        picked.push(t);
        sum -= t * t;
    }
    debug_assert!(sum == 0);
    Some(picked)
}

/// A solution with z from the given colour class, using as few distinct values as greedy removal finds.
fn solution_in(class: &[usize], n: usize, z: usize) -> Option<Solution> {
    let picked = represent(class, n, z)?;
    let mut values: Vec<usize> = picked.clone();
    values.sort_unstable();
    values.dedup();
    let mut picked = picked;
    for t in values.clone() {
        let without: Vec<usize> = values.iter().copied().filter(|&v| v != t).collect();
        if let Some(p) = represent(&without, n, z) {
            picked = p;
            let mut still: Vec<usize> = picked.clone();
            still.sort_unstable();
            still.dedup();
            values = still;
        }
    }
    let parts = values.iter().map(|&v| (v, picked.iter().filter(|&&p| p == v).count())).collect();
    Some(Solution { z, parts })
}

/// Every z whose colour class holds a solution for it, with one solution each. Empty: the colouring is good.
pub fn solutions_in_colouring(colour: &[bool], n: usize) -> Vec<Solution> {
    let mut found = Vec::new();
    for side in [false, true] {
        let class: Vec<usize> = (1..=colour.len()).filter(|&i| colour[i - 1] == side).collect();
        for (k, &z) in class.iter().enumerate() {
            if let Some(s) = solution_in(&class[..=k], n, z) {
                found.push(s);
            }
        }
    }
    found
}

/// The numbers that must not all share a colour because of this solution.
fn forbidden(s: &Solution) -> Vec<usize> {
    let mut set: Vec<usize> = s.parts.iter().map(|&(v, _)| v).collect();
    if !set.contains(&s.z) {
        set.push(s.z);
    }
    set.sort_unstable();
    set
}

pub fn formula(big_n: usize, pool: &[Solution]) -> Cnf {
    // Swapping the colours changes nothing, so 1 can be red.
    let mut clauses = vec![vec![mk(0, false)]];
    for s in pool.iter().filter(|s| s.z <= big_n) {
        let set = forbidden(s);
        for red in [false, true] {
            clauses.push(set.iter().map(|&i| mk(i - 1, red)).collect());
        }
    }
    Cnf { nvars: big_n, clauses }
}

pub struct Rado {
    pub value: usize,
    /// A colouring of 1..value-1 with no solution in one colour (true = red).
    pub colouring: Vec<bool>,
    /// The solutions whose clauses made up the formula with no colouring.
    pub used: Vec<Solution>,
    pub rounds: usize,
    pub conflicts: u64,
    pub proof_steps: usize,
}

/// Climbs N from 1. `solve` returns the model, or None with (conflicts, proof steps checked).
pub fn rado_number(
    n: usize,
    check: fn(&[bool], usize) -> Vec<Solution>,
    mut solve: impl FnMut(&Cnf) -> Result<Vec<bool>, (u64, usize)>,
) -> Rado {
    let mut pool: Vec<Solution> = Vec::new();
    let mut known: HashSet<Vec<usize>> = HashSet::new();
    let mut colouring: Vec<bool> = Vec::new();
    let mut rounds = 0;
    for big_n in 1.. {
        loop {
            rounds += 1;
            let cnf = formula(big_n, &pool);
            match solve(&cnf) {
                Err((conflicts, proof_steps)) => {
                    let used = pool.into_iter().filter(|s| s.z <= big_n).collect();
                    return Rado { value: big_n, colouring, used, rounds, conflicts, proof_steps };
                }
                Ok(model) => {
                    let found = check(&model[..big_n], n);
                    if found.is_empty() {
                        colouring = model[..big_n].to_vec();
                        break;
                    }
                    let before = pool.len();
                    for s in found {
                        if known.insert(forbidden(&s)) {
                            pool.push(s);
                        }
                    }
                    assert!(pool.len() > before, "a colouring that breaks a known clause came back");
                }
            }
        }
    }
    unreachable!()
}
