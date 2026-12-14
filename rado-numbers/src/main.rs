mod check;
mod problems;
mod rado;
mod rado2;
mod solver;
mod walk;

use problems::Cnf;
use solver::{Lit, Solver, Stats, is_neg, mk, var};
use std::time::{Duration, Instant};

struct Outcome {
    sat: Option<bool>,
    model: Vec<bool>,
    stats: Stats,
    solve_time: Duration,
    /// Lemmas replayed by the checker and the time that took, for an unsatisfiable answer.
    checked: Option<(usize, Duration)>,
    /// Flips used, when local search found the model.
    walk_flips: Option<u64>,
}

fn assert_model(cnf: &Cnf, m: &[bool]) {
    let unsatisfied = cnf
        .clauses
        .iter()
        .find(|c| !c.iter().any(|&l| m[var(l)] != is_neg(l)));
    assert!(
        unsatisfied.is_none(),
        "the model leaves a clause false: {unsatisfied:?}"
    );
}

/// Local search first when SATLAB_WALK gives it a budget (millions of flips); None when it found nothing.
fn try_walk(cnf: &Cnf) -> Option<Outcome> {
    let budget: u64 = std::env::var("SATLAB_WALK").ok()?.parse().ok()?;
    let cb = std::env::var("SATLAB_CB")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(2.3);
    let start = Instant::now();
    // Runs of local search have a heavy tail: several fresh starts beat one long walk.
    let round = std::env::var("SATLAB_ROUND")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(20u64);
    let mut used = 0;
    let (model, flips) = (0..budget.div_ceil(round)).find_map(|i| {
        let found = walk::walk(
            cnf.nvars,
            &cnf.clauses,
            round * 1_000_000,
            0x1234_5678_9ABC_DEF1 + 7919 * i,
            cb,
        );
        used += round * 1_000_000;
        found.map(|(m, f)| (m, used - round * 1_000_000 + f))
    })?;
    assert_model(cnf, &model);
    Some(Outcome {
        sat: Some(true),
        model,
        stats: Stats::default(),
        solve_time: start.elapsed(),
        checked: None,
        walk_flips: Some(flips),
    })
}

/// Solves, then verifies the answer: a model against every clause, a refutation with the checker.
fn run(cnf: &Cnf, limit: Option<u64>, verify: bool) -> Outcome {
    if let Some(found) = try_walk(cnf) {
        return found;
    }
    let mut s = Solver::new(cnf.nvars);
    if verify {
        s.record_proof();
    }
    let start = Instant::now();
    for c in &cnf.clauses {
        if !s.add_clause(c) {
            break;
        }
    }
    let sat = s.solve(limit);
    let solve_time = start.elapsed();
    let mut out = Outcome {
        sat,
        model: Vec::new(),
        stats: s.stats.clone(),
        solve_time,
        checked: None,
        walk_flips: None,
    };
    match sat {
        Some(true) => {
            out.model = s.model();
            assert_model(cnf, &out.model);
        }
        Some(false) if verify => {
            let lemmas = s.proof.take().unwrap_or_default();
            let start = Instant::now();
            match check::check_refutation(cnf.nvars, &cnf.clauses, &lemmas) {
                Ok(n) => out.checked = Some((n, start.elapsed())),
                Err(e) => panic!("refutation rejected: {e}"),
            }
        }
        _ => {}
    }
    out
}

fn describe(o: &Outcome) -> String {
    if let Some(flips) = o.walk_flips {
        return format!(
            "SAT   {:>9.3}s  local search, {flips} flips",
            o.solve_time.as_secs_f64()
        );
    }
    let answer = match o.sat {
        Some(true) => "SAT  ",
        Some(false) => "UNSAT",
        None => "?    ",
    };
    let mut line = format!(
        "{answer} {:>9.3}s  {:>9} conflicts  {:>10} decisions  {:>4} restarts",
        o.solve_time.as_secs_f64(),
        o.stats.conflicts,
        o.stats.decisions,
        o.stats.restarts
    );
    if let Some((n, t)) = o.checked {
        line += &format!("  proof ok ({n} lemmas, {:.3}s)", t.as_secs_f64());
    }
    line
}

/// xorshift64*: enough for test formulas.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn brute_force(cnf: &Cnf) -> bool {
    (0u64..1 << cnf.nvars).any(|bits| {
        cnf.clauses
            .iter()
            .all(|c| c.iter().any(|&l| (bits >> var(l) & 1 == 1) != is_neg(l)))
    })
}

fn random_cnf(rng: &mut Rng, nvars: usize, nclauses: usize) -> Cnf {
    let clauses = (0..nclauses)
        .map(|_| {
            // Mostly 3 literals, some shorter and longer, repeats and opposite pairs allowed.
            let len = [1, 2, 3, 3, 3, 3, 3, 4, 5][rng.below(9)];
            (0..len)
                .map(|_| mk(rng.below(nvars), rng.below(2) == 1))
                .collect::<Vec<Lit>>()
        })
        .collect();
    Cnf { nvars, clauses }
}

fn self_test() {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let (mut sat, mut unsat) = (0, 0);
    for round in 0..6000 {
        let nvars = 3 + rng.below(12);
        let ratio = 2.0 + (rng.below(50) as f64) / 10.0;
        let cnf = random_cnf(&mut rng, nvars, (nvars as f64 * ratio) as usize);
        let expect = brute_force(&cnf);
        let got = run(&cnf, None, true);
        assert_eq!(
            got.sat,
            Some(expect),
            "round {round}: wrong answer on {nvars} variables"
        );
        if expect {
            sat += 1;
            let found = walk::walk(cnf.nvars, &cnf.clauses, 200_000, round as u64 + 1, 2.3);
            let (model, _) = found.unwrap_or_else(|| {
                panic!("round {round}: local search missed a satisfiable formula")
            });
            assert_model(&cnf, &model);
        } else {
            unsat += 1;
            assert!(walk::walk(cnf.nvars, &cnf.clauses, 2_000, round as u64 + 1, 2.3).is_none());
        }
    }
    println!(
        "random small formulas vs brute force: {sat} satisfiable, {unsat} unsatisfiable, all agree, local search too"
    );

    // Larger random 3-SAT near the threshold: answers can't be brute-forced, but models and proofs are checked.
    let (mut sat, mut unsat) = (0, 0);
    let start = Instant::now();
    for _ in 0..200 {
        let nvars = 120;
        let clauses = (0..(nvars as f64 * 4.26) as usize)
            .map(|_| {
                let mut c: Vec<usize> = Vec::new();
                while c.len() < 3 {
                    let v = rng.below(nvars);
                    if !c.contains(&v) {
                        c.push(v);
                    }
                }
                c.into_iter().map(|v| mk(v, rng.below(2) == 1)).collect()
            })
            .collect();
        match run(&Cnf { nvars, clauses }, None, true).sat {
            Some(true) => sat += 1,
            _ => unsat += 1,
        }
    }
    println!(
        "random 3-SAT, 120 variables at ratio 4.26: {sat} satisfiable (models checked), {unsat} unsatisfiable \
         (proofs checked), {:.2}s",
        start.elapsed().as_secs_f64()
    );

    for holes in 4..=9 {
        let o = run(&problems::pigeonhole(holes + 1, holes), None, true);
        assert_eq!(o.sat, Some(false));
        println!("pigeonhole {} into {holes}: {}", holes + 1, describe(&o));
    }
}

fn limit_arg(args: &[String]) -> (Option<u64>, Vec<usize>, bool, bool) {
    let mut limit = None;
    let mut nums = Vec::new();
    let (mut plain, mut noverify) = (false, false);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--limit" => limit = it.next().and_then(|v| v.parse().ok()),
            "--plain" => plain = true,
            "--noverify" => noverify = true,
            _ => nums.push(a.parse().unwrap_or_else(|_| panic!("not a number: {a}"))),
        }
    }
    (limit, nums, plain, noverify)
}

fn show_colouring(col: &[usize]) -> String {
    col.iter().map(|&c| char::from(b'A' + c as u8)).collect()
}

/// Raises n until the instance is unsatisfiable; prints each step. `from` is the first n tried.
fn climb(
    name: &str,
    from: usize,
    limit: Option<u64>,
    verify: bool,
    mut instance: impl FnMut(usize) -> (Cnf, Box<dyn Fn(&[bool]) -> String>),
) {
    let total = Instant::now();
    let mut last = String::new();
    for n in from.. {
        let (cnf, show) = instance(n);
        let o = run(&cnf, limit, verify);
        println!(
            "  n={n:<4} {:>5} vars {:>7} clauses  {}",
            cnf.nvars,
            cnf.clauses.len(),
            describe(&o)
        );
        match o.sat {
            Some(true) => last = show(&o.model),
            Some(false) => {
                println!(
                    "{name} = {n}   (total {:.2}s)",
                    total.elapsed().as_secs_f64()
                );
                if !last.is_empty() {
                    println!("  a colouring of {}: {last}", n - 1);
                }
                return;
            }
            None => {
                println!("{name}: gave up at n={n} (conflict limit)");
                return;
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(cmd) = args.first() else {
        eprintln!(
            "usage: satlab test | vdw <from> <k1> <k2> .. | schur <from> <k> | ramsey <from> <s> <t> | pyth <n> .. | disc <c> <n> ..  [--limit N] [--plain] [--noverify]"
        );
        return;
    };
    let (limit, nums, plain, noverify) = limit_arg(&args[1..]);
    match cmd.as_str() {
        "test" => self_test(),
        "vdw" => {
            let ks = nums[1..].to_vec();
            let name = format!(
                "W({})",
                ks.iter()
                    .map(|k| k.to_string())
                    .collect::<Vec<_>>()
                    .join(",")
            );
            climb(&name, nums[0], limit, !noverify, |n| {
                let ks = ks.clone();
                let cnf = problems::vdw(n, &ks, !plain);
                (
                    cnf,
                    Box::new(move |m: &[bool]| {
                        let col = problems::vdw_colouring(m, n, &ks);
                        assert!(
                            problems::vdw_valid(&col, &ks),
                            "decoded colouring has a progression"
                        );
                        show_colouring(&col)
                    }),
                )
            });
        }
        "schur" => {
            let k = nums[1];
            climb(&format!("S({k}) + 1"), nums[0], limit, !noverify, |n| {
                let cnf = problems::schur(n, k, !plain);
                (
                    cnf,
                    Box::new(move |m: &[bool]| {
                        let col = problems::schur_colouring(m, n, k);
                        assert!(
                            problems::schur_valid(&col),
                            "decoded colouring has a + b = c in one colour"
                        );
                        show_colouring(&col)
                    }),
                )
            });
        }
        "ramsey" => {
            let (s, t) = (nums[1], nums[2]);
            climb(&format!("R({s},{t})"), nums[0], limit, !noverify, |n| {
                let cnf = problems::ramsey(n, s, t, !plain);
                (
                    cnf,
                    Box::new(move |m: &[bool]| {
                        assert!(
                            problems::ramsey_valid(m, n, s, t),
                            "decoded graph has a forbidden clique"
                        );
                        {
                            let edges = n * (n - 1) / 2;
                            let deg = problems::red_degrees(m, n);
                            format!(
                                "{} red edges of {edges}, {}..{} red at each point",
                                m[..edges].iter().filter(|&&b| b).count(),
                                deg.iter().min().unwrap(),
                                deg.iter().max().unwrap()
                            )
                        }
                    }),
                )
            });
        }
        "pyth" => {
            for &n in &nums {
                let (cnf, triples) = problems::pythagorean(n);
                let o = run(&cnf, limit, !noverify);
                println!("  n={n:<5} {triples:>6} triples  {}", describe(&o));
                if o.sat == Some(true) {
                    assert!(
                        problems::pythagorean_valid(&o.model),
                        "a triple in one colour"
                    );
                    if let Some(path) = std::env::var_os("SATLAB_SAVE") {
                        let text: String = o.model.iter().map(|&b| if b { 'R' } else { 'B' }).collect();
                        std::fs::write(&path, text).expect("could not save the colouring");
                    }
                }
            }
        }
        "disc" => {
            let c = nums[0];
            for &n in &nums[1..] {
                let cnf = problems::discrepancy(n, c);
                let o = run(&cnf, limit, !noverify);
                println!(
                    "  n={n:<5} {:>6} vars {:>7} clauses  {}",
                    cnf.nvars,
                    cnf.clauses.len(),
                    describe(&o)
                );
                if o.sat == Some(true) {
                    let seq = &o.model[..n];
                    assert!(problems::discrepancy_of(seq) <= c, "a sum out of range");
                    if n <= 200 {
                        println!(
                            "    {}",
                            seq.iter()
                                .map(|&b| if b { '+' } else { '-' })
                                .collect::<String>()
                        );
                    }
                }
            }
        }
        "radoblock" => {
            for n in nums[0]..=nums[1] {
                let b = rado2::best_blocks(n);
                // The colouring itself, tested exactly: the bound does not rest on the search being right.
                let mut col = vec![true; b.k];
                col.extend(std::iter::repeat_n(false, b.blue));
                col.extend(std::iter::repeat_n(true, b.red_cap));
                col.extend(std::iter::repeat_n(false, b.blue_cap));
                assert!(col.len() + 1 == b.bound);
                assert!(rado2::solutions_in_colouring(&col, n).is_empty(), "the block colouring has a solution");
                println!("L({n}) = {}   red 1..{}, blue {}, red {}, blue {}", b.bound, b.k, b.blue, b.red_cap, b.blue_cap);
            }
        }
        "rado" | "rado2" => {
            let fast = cmd == "rado2";
            let check: fn(&[bool], usize) -> Vec<rado::Solution> =
                if fast { rado2::solutions_in_colouring } else { rado::solutions_in_colouring };
            let dir = if fast { "out/rado2" } else { "out/rado" };
            std::fs::create_dir_all(dir).expect("could not make the output folder");
            for n in nums[0]..=nums[1] {
                let start = Instant::now();
                let r = rado::rado_number(n, check, |cnf| {
                    let o = run(cnf, None, true);
                    match o.sat {
                        Some(true) => Ok(o.model),
                        Some(false) => Err((o.stats.conflicts, o.checked.map_or(0, |c| c.0))),
                        None => unreachable!("no conflict limit was set"),
                    }
                });
                assert!(rado::solutions_in_colouring(&r.colouring, n).is_empty(), "the kept colouring has a solution");
                println!(
                    "a({n}) = {}   {} solutions used, {} rounds, {} conflicts, {} proof steps checked, {:.2}s",
                    r.value,
                    r.used.len(),
                    r.rounds,
                    r.conflicts,
                    r.proof_steps,
                    start.elapsed().as_secs_f64()
                );
                let mut text = format!("n {n}\nvalue {}\ncolouring ", r.value);
                text.extend(r.colouring.iter().map(|&b| if b { 'R' } else { 'B' }));
                text.push('\n');
                for s in &r.used {
                    let parts: Vec<String> = s.parts.iter().map(|&(v, c)| format!("{v}x{c}")).collect();
                    text += &format!("solution {} : {}\n", s.z, parts.join(" "));
                }
                std::fs::write(format!("{dir}/a{n}.txt"), text).expect("could not write the result file");
            }
        }
        other => eprintln!("unknown command {other}"),
    }
}
