//! Faster exact test for the sums-of-squares Rado numbers, and the "block colouring" lower bound.
//!
//! If b is the smallest member of a colour class, a solution x_1^2 + .. + x_n^2 = z^2 inside the class is the
//! same as writing z^2 - n*b^2 as a sum of at most n "steps" x^2 - b^2 with x in the class (the other terms
//! are b itself). One table per class, "fewest steps to reach each total", answers that for every z at once.

use crate::rado::Solution;

const FAR: u32 = u32::MAX / 2;

/// fewest[s]: the fewest steps (x^2 - b^2, x in `class`, x > b) that add up to s. `class` is ascending.
fn fewest_steps(class: &[usize], upto: usize) -> Vec<u32> {
    let b = class[0];
    let mut fewest = vec![FAR; upto + 1];
    fewest[0] = 0;
    for &x in &class[1..] {
        let step = x * x - b * b;
        for s in step..=upto {
            let via = fewest[s - step] + 1;
            if via < fewest[s] {
                fewest[s] = via;
            }
        }
    }
    fewest
}

/// One solution for every z of the class that has one.
fn solutions_in_class(class: &[usize], n: usize, out: &mut Vec<Solution>) {
    let (Some(&b), Some(&top)) = (class.first(), class.last()) else { return };
    if top * top < n * b * b {
        return;
    }
    let upto = top * top - n * b * b;
    let fewest = fewest_steps(class, upto);
    for &z in class {
        if z * z < n * b * b {
            continue;
        }
        let total = z * z - n * b * b;
        if fewest[total] as usize > n {
            continue;
        }
        // Walk back through the table to the values used.
        let mut counts: Vec<(usize, usize)> = Vec::new();
        let mut s = total;
        while s > 0 {
            let x = counts
                .iter()
                .map(|&(v, _)| v)
                .chain(class[1..].iter().rev().copied())
                .find(|&x| {
                    let step = x * x - b * b;
                    step <= s && fewest[s - step] + 1 == fewest[s]
                })
                .expect("a reachable total has a last step");
            match counts.iter_mut().find(|(v, _)| *v == x) {
                Some(entry) => entry.1 += 1,
                None => counts.push((x, 1)),
            }
            s -= x * x - b * b;
        }
        let steps: usize = counts.iter().map(|&(_, c)| c).sum();
        if steps < n {
            counts.push((b, n - steps));
        }
        counts.sort_unstable();
        debug_assert!(counts.iter().map(|&(v, c)| c * v * v).sum::<usize>() == z * z);
        out.push(Solution { z, parts: counts });
    }
}

/// Every z whose colour class holds a solution for it, with one solution each. Empty: the colouring is good.
pub fn solutions_in_colouring(colour: &[bool], n: usize) -> Vec<Solution> {
    let mut found = Vec::new();
    for side in [false, true] {
        let class: Vec<usize> = (1..=colour.len()).filter(|&i| colour[i - 1] == side).collect();
        solutions_in_class(&class, n, &mut found);
    }
    found
}

/// The best colouring made of at most four runs: 1..k red, then blue, then red, then blue.
pub struct Blocks {
    /// One more than the length of the longest such colouring: a lower bound for the Rado number.
    pub bound: usize,
    pub k: usize,
    pub blue: usize,
    pub red_cap: usize,
    pub blue_cap: usize,
}

pub fn best_blocks(n: usize) -> Blocks {
    // No colouring in this family gets near this length (the long blue run ends before (k+1)*sqrt(n) + small).
    let limit = n + 4 * (n as f64).sqrt().ceil() as usize + 40;
    let mut best = Blocks { bound: 1, k: 0, blue: 0, red_cap: 0, blue_cap: 0 };
    let red_upto = limit * limit;
    let mut small_reds: Vec<usize> = vec![1];
    for k in 1.. {
        if k > 1 {
            small_reds.push(k);
        }
        // Steps from 1 (red's smallest): totals up to limit^2 - n.
        let red = fewest_steps(&small_reds, red_upto - n);
        let red_solution = |z: usize, cap: &[usize]| -> bool {
            if z * z < n {
                return false;
            }
            let total = z * z - n;
            if red[total] as usize <= n {
                return true;
            }
            if !cap.is_empty() && 2 * cap[0] * cap[0] + (n - 2) <= z * z {
                // Two capped values (or one twice) could fit: build the full table for this one question.
                let class: Vec<usize> = small_reds.iter().chain(cap).copied().collect();
                return fewest_steps(&class, total)[total] as usize <= n;
            }
            // Otherwise at most one capped value fits.
            cap.iter().any(|&x| {
                let step = x * x - 1;
                step <= total && (red[total - step] as usize) < n
            })
        };
        if (2..=k).any(|z| red_solution(z, &[])) {
            break; // 1..k already holds a solution, and so does every longer red start
        }
        let base = (k + 1) * (k + 1);
        let blue_upto = (limit * limit).saturating_sub(n * base);
        let mut blue = vec![FAR; blue_upto + 1];
        blue[0] = 0;
        for top in k + 1..limit {
            // Is `top` allowed as the next member of the blue run k+1..top-1?
            if top * top >= n * base && blue[top * top - n * base] as usize <= n {
                break;
            }
            if top > k + 1 {
                let step = top * top - base;
                for s in step..=blue_upto {
                    let via = blue[s - step] + 1;
                    if via < blue[s] {
                        blue[s] = via;
                    }
                }
            }
            let blue_solution = |z: usize, cap: &[usize]| -> bool {
                if z * z < n * base {
                    return false;
                }
                let total = z * z - n * base;
                if blue[total] as usize <= n {
                    return true;
                }
                if !cap.is_empty() && 2 * cap[0] * cap[0] + (n - 2) * base <= z * z {
                    let class: Vec<usize> = (k + 1..=top).chain(cap.iter().copied()).collect();
                    return fewest_steps(&class, total)[total] as usize <= n;
                }
                cap.iter().any(|&y| {
                    let step = y * y - base;
                    step <= total && (blue[total - step] as usize) < n
                })
            };
            // Red cap of every possible length, each followed by the longest blue cap.
            let mut red_cap: Vec<usize> = Vec::new();
            loop {
                let after_red = top + red_cap.len();
                let mut blue_cap: Vec<usize> = Vec::new();
                while after_red + blue_cap.len() + 1 < limit
                    && !blue_solution(after_red + blue_cap.len() + 1, &blue_cap)
                {
                    blue_cap.push(after_red + blue_cap.len() + 1);
                }
                let length = after_red + blue_cap.len();
                if length + 1 > best.bound {
                    best = Blocks {
                        bound: length + 1,
                        k,
                        blue: top - k,
                        red_cap: red_cap.len(),
                        blue_cap: blue_cap.len(),
                    };
                }
                let next = after_red + 1;
                if next >= limit || red_solution(next, &red_cap) {
                    break;
                }
                red_cap.push(next);
            }
        }
    }
    assert!(best.bound + 8 < limit, "the search limit was reached: raise it");
    best
}
