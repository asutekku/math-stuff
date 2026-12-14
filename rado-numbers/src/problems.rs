//! Encodings of three colouring problems as CNF, with decoders and direct checks of a found colouring.

use crate::solver::{Lit, mk};

pub struct Cnf {
    pub nvars: usize,
    pub clauses: Vec<Vec<Lit>>,
}

/// Variable "item i has colour c" for `colours` colours.
fn x(i: usize, c: usize, colours: usize) -> usize {
    i * colours + c
}

/// Each item gets exactly one colour.
fn one_colour_each(clauses: &mut Vec<Vec<Lit>>, items: usize, colours: usize) {
    // SATLAB_LOOSE: at least one colour. An item given several can take any of them, so the answer is the same;
    // local search does much better without the extra clauses.
    let loose = std::env::var_os("SATLAB_LOOSE").is_some();
    for i in 0..items {
        clauses.push((0..colours).map(|c| mk(x(i, c, colours), false)).collect());
        if loose {
            continue;
        }
        for a in 0..colours {
            for b in a + 1..colours {
                clauses.push(vec![mk(x(i, a, colours), true), mk(x(i, b, colours), true)]);
            }
        }
    }
}

/// Colours that can be swapped freely are used in order: colour c first appears after colour c-1 did.
/// Any colouring can be renamed to one like that, so no solution is lost.
fn colours_in_order(clauses: &mut Vec<Vec<Lit>>, items: usize, colours: usize) {
    for c in 1..colours {
        for i in 0..items {
            let mut cl = vec![mk(x(i, c, colours), true)];
            cl.extend((0..i).map(|j| mk(x(j, c - 1, colours), false)));
            clauses.push(cl);
        }
    }
}

fn decode(model: &[bool], items: usize, colours: usize) -> Vec<usize> {
    (0..items)
        .map(|i| {
            (0..colours)
                .find(|&c| model[x(i, c, colours)])
                .expect("an item with no colour")
        })
        .collect()
}

/// Colour 1..=n so that colour c holds no arithmetic progression of ks[c] terms.
pub fn vdw(n: usize, ks: &[usize], break_symmetry: bool) -> Cnf {
    let r = ks.len();
    let mut clauses = Vec::new();
    one_colour_each(&mut clauses, n, r);
    for (c, &k) in ks.iter().enumerate() {
        for a in 0..n {
            for d in 1.. {
                if a + (k - 1) * d >= n {
                    break;
                }
                clauses.push((0..k).map(|j| mk(x(a + j * d, c, r), true)).collect());
            }
        }
    }
    if break_symmetry && ks.iter().all(|&k| k == ks[0]) {
        colours_in_order(&mut clauses, n, r);
    }
    Cnf {
        nvars: n * r,
        clauses,
    }
}

pub fn vdw_colouring(model: &[bool], n: usize, ks: &[usize]) -> Vec<usize> {
    decode(model, n, ks.len())
}

/// Checked on the colouring itself, not through the clauses.
pub fn vdw_valid(col: &[usize], ks: &[usize]) -> bool {
    let n = col.len();
    for a in 0..n {
        let k = ks[col[a]];
        for d in 1.. {
            if a + (k - 1) * d >= n {
                break;
            }
            if (1..k).all(|j| col[a + j * d] == col[a]) {
                return false;
            }
        }
    }
    true
}

/// Colour 1..=n with k colours so that no colour holds a, b and a+b (a = b allowed).
pub fn schur(n: usize, k: usize, break_symmetry: bool) -> Cnf {
    let mut clauses = Vec::new();
    one_colour_each(&mut clauses, n, k);
    for a in 1..=n {
        for b in a..=n {
            if a + b > n {
                break;
            }
            for c in 0..k {
                clauses.push(vec![
                    mk(x(a - 1, c, k), true),
                    mk(x(b - 1, c, k), true),
                    mk(x(a + b - 1, c, k), true),
                ]);
            }
        }
    }
    if break_symmetry {
        colours_in_order(&mut clauses, n, k);
    }
    Cnf {
        nvars: n * k,
        clauses,
    }
}

pub fn schur_colouring(model: &[bool], n: usize, k: usize) -> Vec<usize> {
    decode(model, n, k)
}

pub fn schur_valid(col: &[usize]) -> bool {
    let n = col.len();
    for a in 1..=n {
        for b in a..=n {
            if a + b > n {
                break;
            }
            if col[a - 1] == col[b - 1] && col[b - 1] == col[a + b - 1] {
                return false;
            }
        }
    }
    true
}

fn edge(i: usize, j: usize, n: usize) -> usize {
    let (i, j) = if i < j { (i, j) } else { (j, i) };
    i * n - i * (i + 1) / 2 + (j - i - 1)
}

fn subsets(n: usize, k: usize, mut each: impl FnMut(&[usize])) {
    if k > n {
        return;
    }
    let mut s: Vec<usize> = (0..k).collect();
    loop {
        each(&s);
        let Some(i) = (0..k).rev().find(|&i| s[i] != i + n - k) else {
            return;
        };
        s[i] += 1;
        for j in i + 1..k {
            s[j] = s[j - 1] + 1;
        }
    }
}

/// Colour the edges of the complete graph on n points red (true) or blue with no red clique of s points and
/// no blue clique of t points.
///
/// With `break_symmetry`, the points are put in an order: each point's row of the adjacency matrix is no later
/// in dictionary order than the next point's row, the two points' own columns left out. Every graph can be
/// renumbered that way (Codish, Miller, Prosser and Stuckey, "Breaking symmetries in graph representation"),
/// so no solution is lost up to renaming the points. Costs one helper variable per compared pair of entries.
pub fn ramsey(n: usize, s: usize, t: usize, break_symmetry: bool) -> Cnf {
    let mut clauses = Vec::new();
    let mut nvars = n * (n - 1) / 2;
    if break_symmetry {
        for i in 0..n.saturating_sub(1) {
            // same: the rows agree on every column before this one (None: nothing compared yet).
            let mut same: Option<usize> = None;
            for k in (0..n).filter(|&k| k != i && k != i + 1) {
                let (a, b) = (edge(i, k, n), edge(i + 1, k, n));
                let guard: Vec<Lit> = same.iter().map(|&e| mk(e, true)).collect();
                // While they agree, row i may not have red where row i+1 has blue.
                clauses.push([guard.clone(), vec![mk(a, true), mk(b, false)]].concat());
                let next = nvars;
                nvars += 1;
                clauses.push(
                    [
                        guard.clone(),
                        vec![mk(a, false), mk(b, false), mk(next, false)],
                    ]
                    .concat(),
                );
                clauses.push([guard, vec![mk(a, true), mk(b, true), mk(next, false)]].concat());
                same = Some(next);
            }
        }
    }
    for (size, red) in [(s, true), (t, false)] {
        subsets(n, size, |set| {
            let mut cl = Vec::with_capacity(size * (size - 1) / 2);
            for a in 0..size {
                for b in a + 1..size {
                    cl.push(mk(edge(set[a], set[b], n), red));
                }
            }
            clauses.push(cl);
        });
    }
    Cnf { nvars, clauses }
}

pub fn ramsey_valid(model: &[bool], n: usize, s: usize, t: usize) -> bool {
    let mut ok = true;
    for (size, red) in [(s, true), (t, false)] {
        subsets(n, size, |set| {
            let mut mono = true;
            for a in 0..size {
                for b in a + 1..size {
                    mono &= model[edge(set[a], set[b], n)] == red;
                }
            }
            ok &= !mono;
        });
    }
    ok
}

/// Pigeonhole: p pigeons into h holes, one pigeon per hole. Unsatisfiable when p > h, and hard for resolution.
pub fn pigeonhole(p: usize, h: usize) -> Cnf {
    let mut clauses = Vec::new();
    for i in 0..p {
        clauses.push((0..h).map(|c| mk(x(i, c, h), false)).collect());
    }
    for c in 0..h {
        for i in 0..p {
            for j in i + 1..p {
                clauses.push(vec![mk(x(i, c, h), true), mk(x(j, c, h), true)]);
            }
        }
    }
    Cnf {
        nvars: p * h,
        clauses,
    }
}

/// Colour 1..=n red or blue with no a*a + b*b = c*c in one colour. Returns the formula and the number of triples.
pub fn pythagorean(n: usize) -> (Cnf, usize) {
    let mut clauses = Vec::new();
    let mut triples = 0;
    for a in 1..=n {
        for b in a + 1..=n {
            let c2 = a * a + b * b;
            let mut c = (c2 as f64).sqrt() as usize;
            while c * c > c2 {
                c -= 1;
            }
            while (c + 1) * (c + 1) <= c2 {
                c += 1;
            }
            if c > n {
                break;
            }
            if c * c == c2 {
                triples += 1;
                for red in [false, true] {
                    clauses.push(vec![mk(a - 1, red), mk(b - 1, red), mk(c - 1, red)]);
                }
            }
        }
    }
    (Cnf { nvars: n, clauses }, triples)
}

pub fn pythagorean_valid(col: &[bool]) -> bool {
    let n = col.len();
    for a in 1..=n {
        for b in a + 1..=n {
            let c2 = a * a + b * b;
            if c2 > n * n {
                break;
            }
            let c = (c2 as f64).sqrt().round() as usize;
            if c * c == c2 && col[a - 1] == col[b - 1] && col[b - 1] == col[c - 1] {
                return false;
            }
        }
    }
    true
}

/// A sequence x_1..x_n of +1 and -1 whose sums x_d + x_2d + .. + x_jd stay within -c..=c for every step d and
/// every length j (the Erdos discrepancy problem). Each step size gets a row of helper variables "the sum of the
/// first j terms is v"; a move that would leave the range is forbidden.
pub fn discrepancy(n: usize, c: usize) -> Cnf {
    let mut nvars = n;
    // Negating a whole sequence keeps every sum in range, so the first term can be +1.
    let mut clauses = vec![vec![mk(0, false)]];
    let width = 2 * c + 1;
    let ci = c as isize;
    for d in 1..=n {
        let m = n / d;
        if m <= c {
            break; // c terms or fewer can't leave the range
        }
        let base = nvars;
        nvars += (m + 1) * width;
        let state = |j: usize, v: isize| base + j * width + (v + ci) as usize;
        clauses.push(vec![mk(state(0, 0), false)]);
        for j in 1..=m {
            let term = j * d - 1;
            for v in -ci..=ci {
                // After j-1 terms the sum is at most j-1 in size and has the parity of j-1.
                if v.unsigned_abs() > j - 1 || (v.unsigned_abs() + j - 1) % 2 != 0 {
                    continue;
                }
                let from = mk(state(j - 1, v), true);
                for (step, negated) in [(1isize, true), (-1, false)] {
                    let mut cl = vec![from, mk(term, negated)];
                    if (v + step).abs() <= ci {
                        cl.push(mk(state(j, v + step), false));
                    }
                    clauses.push(cl);
                }
            }
        }
    }
    Cnf { nvars, clauses }
}

/// The largest |x_d + x_2d + .. + x_jd| over all d and j, computed from the sequence itself.
pub fn discrepancy_of(seq: &[bool]) -> usize {
    let n = seq.len();
    let mut worst = 0;
    for d in 1..=n {
        let mut sum = 0isize;
        for i in (d..=n).step_by(d) {
            sum += if seq[i - 1] { 1 } else { -1 };
            worst = worst.max(sum.unsigned_abs());
        }
    }
    worst
}

/// How many red edges meet each point.
pub fn red_degrees(model: &[bool], n: usize) -> Vec<usize> {
    (0..n)
        .map(|i| (0..n).filter(|&j| j != i && model[edge(i, j, n)]).count())
        .collect()
}
