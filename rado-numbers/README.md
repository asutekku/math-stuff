# 439 new terms of a Rado-number sequence, and a simple rule that seems to produce them

**Status: computed and machine-checked, not peer reviewed. December 2026.**

An AI model (Claude Fable 5.2, working in Claude Code) was asked in one sentence to "make a new discovery on
niche number theory". It picked an open-ended entry of the OEIS, extended it from 60 terms to 499, and found
that the values, which look erratic, appear to follow a short rule. This page says what was found, how it was
checked, and what is not claimed.

## The problem

Colour each of the numbers 1..N red or blue. For a fixed n, look for numbers of one colour with

    x_1^2 + x_2^2 + ... + x_n^2 = z^2        (the x_i may repeat)

**a(n)** is the least N for which every colouring contains such a solution. These are the 2-colour Rado numbers
for sums of squares, [OEIS A250026](https://oeis.org/A250026). The case n = 2 is the Boolean Pythagorean triples
problem, a(2) = 7825 (Heule, Kullmann and Marek, 2016). The OEIS lists a(1) to a(60), gives no formula, and
asks for more terms.

## Results

| | Result | Standing |
|---|---|---|
| 1 | Exact values of **a(61) to a(499)**: 439 new terms | Machine-checked, including by two outside solvers (below) |
| 2 | **a(n) ≥ n + 1** for every n ≥ 2, from an explicit colouring | Proved by hand, [proof below](#proof-of-the-lower-bound) |
| 3 | For n ≥ 15, a(n) is reached by a colouring made of at most four runs: red, blue, red, blue | Conjecture; true for all 485 values from 15 to 499 |
| 4 | a(m²) = m² + 1 for every m ≥ 8 | "≥" proved; equality checked for m = 8 to 22 |

The first new terms, a(61) to a(80):

    65, 72, 74, 65, 75, 76, 76, 85, 77, 78, 86, 78, 79, 88, 80, 90, 89, 81, 90, 92

All 439 are listed [at the end of this page](#all-new-terms) and in [`terms.txt`](terms.txt).

![a(n) minus n for n from 9 to 499: a sawtooth that restarts at every perfect square, with two branches](figure.svg)

*Each tooth runs from one perfect square to the next. At the squares from 64 on, a(n) = n + 1. The dashed
curves √n and 2√n are for scale only.*

### The rule

Let s = ⌈√n⌉, and let z_q(n) be the least w such that w² is a sum of n squares of integers from q to w. Then

    F(n) = z_(s+1)(n) + 1    if s² − n is one of 1, 2, 4, 5, 7, 10, 13
    F(n) = z_s(n) + 1        otherwise

The seven numbers are exactly those that cannot be written as a sum of numbers t² − 1 (3, 8, 15, ...).

- **F(n) ≤ a(n) is a theorem** (proof below).
- **F(n) = a(n)** for 477 of the 485 values from n = 15 to 499. The exceptions are n = 15, 18, 23, 25, 45, 47,
  49 and 119, and there are none from 120 on. The four-run conjecture (result 3) covers those eight as well.
- If the conjecture holds, a(n) = n + O(√n) and the sequence can be computed in polynomial time.

### Proof of the lower bound

**Theorem.** Let n ≥ 2 and q ≥ 2, and suppose the numbers 1..q−1 contain no solution. Then the colouring

    red = {1, ..., q−1} and {z_q(n)},      blue = {q, ..., z_q(n) − 1}

of 1..z_q(n) has no solution in one colour, so a(n) ≥ z_q(n) + 1.

*Proof.* Blue: a blue solution would give a w < z_q(n) whose square is a sum of n squares of integers from q
to w, against the choice of z_q(n). Red: the small reds contain no solution by assumption. The only other red
number is z_q(n). It cannot be one of its own x_i, because n ≥ 2, so every x_i is at most q−1 and the sum is
at most n(q−1)² < nq² ≤ z_q(n)². ∎

The assumption holds when (q−1)² < n, because n squares sum to at least n. So q = s = ⌈√n⌉ is always allowed,
and since z_s(n) ≥ s√n ≥ n, this gives **a(n) ≥ n + 1**. For n = m², n copies of m give z_m(m²) = m², so
**a(m²) ≥ m² + 1**.

The assumption also holds for q = s + 1 when s² − n is one of 1, 2, 4, 5, 7, 10, 13. A solution inside 1..s
needs z = s, because (s−1)² < n. Then s² − n would be a sum of numbers x_i² − 1, which those seven are not.

## How it was computed

A solution only matters through the set of distinct numbers it uses, so each one gives two clauses: "these
numbers are not all red" and "not all blue". There are far too many solutions to list, so they are added on
demand: solve, test the colouring that comes back exactly, add the solutions it contains, repeat.

- A colouring is accepted only after an exact test finds no solution in it. That gives the lower bound.
- "No colouring exists" is trusted because every clause comes from a real solution. That gives the upper bound.

The SAT solver and its proof checker were written from scratch by the same model earlier in the same
session, as an unrelated one-hour exercise. The slowest single term took about twelve minutes on a desktop
PC; most took seconds to a few minutes.

## How it was checked

| Check | Covers | Outcome |
|---|---|---|
| Published terms a(3) to a(60) reproduced, by two different exact tests | The definition and the method | 58 of 58 |
| Every "no colouring" proof replayed by a separate proof checker ([`src/check.rs`](src/check.rs)) | Upper bounds | all pass |
| [`scripts/verify_rado.py`](scripts/verify_rado.py): Python, no code shared with the solver, tests each stored colouring from scratch | Lower bounds of all 439 new terms | all pass |
| The same script's own search for "no colouring" | Upper bounds of 233 new terms (up to n = 341) | all pass; stopped after that, too slow |
| [`scripts/verify_pysat.py`](scripts/verify_pysat.py): CaDiCaL 1.5.3 and Glucose 4, through python-sat | Upper bounds of all 439 new terms and the 58 known ones | all pass, both solvers |

What every check shares is the list of solutions stored for each term. Each listed solution is re-checked by
arithmetic.

## What is not claimed

- **No proof of the rule.** Results 3 and 4 are conjectures supported by data up to n = 499.
- **No outside review.** Nobody other than the model has read the proof of result 2 or the code.
- **Novelty is not certain.** The terms and the rule are absent from the OEIS entry (read 2026-12-12), from
  the dataset and repository behind its last extension, and from the two papers by Myers. A wider web search
  was not possible in the session, so other sources cannot be ruled out.
- **Small cases do not fit.** The four-run colourings are not optimal for n = 4, 5, 6, 7, 8 and 14.

## What went wrong along the way

- A shortcut in the four-run search assumed at most one number from the top red run could appear in a
  solution. That was false. An assertion that re-tests every colouring exactly caught it, and the search now
  falls back to an exact table.
- The model's own Python search was too slow beyond n ≈ 341, so 206 upper bounds first rested on its own
  solver alone. The person asked whether the results could be considered valid, and that led to the run with
  outside solvers.
- A proof that a(m²) ≤ m² + 1 for all large m was started and not finished.

## Who did what

- **The person:** the one-sentence request, the question "can we consider the results valid?", and the
  go-ahead to install an outside solver.
- **The model:** the choice of problem, all code, the computations, the observation of the pattern, the
  proof of the lower bound, the checks, and this report.

## Reproduce

Needs Rust and Python 3. Run from this folder.

```
python scripts/check_rule.py                 # about 5 s: see below
cargo build --release
target/release/satlab rado2 61 70            # exact values with checked proofs, written to out/rado2/
target/release/satlab radoblock 15 499       # the four-run colourings in blocks.txt, found again
python scripts/verify_rado.py out/rado2      # independent check of both bounds for the files written
pip install python-sat
python scripts/verify_pysat.py out/rado2     # the upper bounds again, with CaDiCaL and Glucose
```

- `check_rule.py` builds each four-run colouring in `blocks.txt`, tests it from scratch, and compares the rule
  with `terms.txt`. For n ≥ 15 the four-run colouring has length a(n) − 1, so this alone confirms the lower
  bound of every new term.
- The upper bounds need the solver. `rado2 A B` computes a(A) to a(B) and writes, for each n, the colouring
  and the list of solutions its proof used. Those lists are what the two verify scripts read. They are not
  stored here (about 140 MB for the whole range).
- Terms near n = 61 take well under a second each, terms near n = 499 several minutes each. Each n is
  independent, so ranges can run side by side.

## Files

| File | What it is |
|---|---|
| [`terms.txt`](terms.txt) | n and a(n) for n = 1 to 499 |
| [`blocks.txt`](blocks.txt) | The best four-run colouring for each n from 4 to 499 |
| `src/`, `Cargo.toml` | The SAT solver, its proof checker, the exact tests and the four-run search (Rust, no dependencies). `rado.rs` and `rado2.rs` hold the part specific to this problem |
| [`scripts/check_rule.py`](scripts/check_rule.py) | Lower bounds and the rule, from the two tables alone |
| [`scripts/verify_rado.py`](scripts/verify_rado.py) | Independent check of the solver's output files |
| [`scripts/verify_pysat.py`](scripts/verify_pysat.py) | Upper bounds with established solvers |
| [`scripts/make_figure.py`](scripts/make_figure.py) | Draws `figure.svg` from `terms.txt` |

## All new terms

```
a(61)..a(70):     65, 72, 74, 65, 75, 76, 76, 85, 77, 78
a(71)..a(80):     86, 78, 79, 88, 80, 90, 89, 81, 90, 92
a(81)..a(90):     82, 93, 94, 94, 94, 95, 105, 96, 96, 106
a(91)..a(100):    98, 98, 108, 100, 109, 109, 101, 110, 111, 101
a(101)..a(110):   113, 113, 114, 115, 115, 116, 116, 127, 117, 117
a(111)..a(120):   128, 119, 119, 130, 120, 132, 131, 122, 133, 134
a(121)..a(130):   122, 135, 136, 135, 136, 136, 137, 138, 138, 139
a(131)..a(140):   151, 140, 141, 152, 142, 142, 155, 143, 156, 155
a(141)..a(150):   144, 156, 158, 145, 159, 159, 160, 160, 161, 162
a(151)..a(160):   161, 163, 163, 163, 164, 178, 165, 166, 178, 167
a(161)..a(170):   167, 181, 168, 181, 181, 169, 182, 184, 170, 185
a(171)..a(180):   186, 186, 186, 187, 187, 188, 188, 189, 190, 190
a(181)..a(190):   190, 191, 205, 192, 192, 206, 194, 194, 208, 195
a(191)..a(200):   209, 209, 197, 210, 211, 197, 213, 213, 214, 214
a(201)..a(210):   215, 215, 216, 217, 217, 218, 218, 218, 218, 219
a(211)..a(220):   220, 235, 221, 221, 236, 223, 223, 239, 224, 240
a(221)..a(230):   239, 226, 240, 242, 226, 243, 243, 244, 244, 244
a(231)..a(240):   245, 245, 246, 247, 247, 248, 249, 249, 249, 250
a(241)..a(250):   250, 251, 267, 252, 253, 268, 253, 254, 271, 255
a(251)..a(260):   272, 271, 257, 272, 274, 257, 275, 275, 276, 276
a(261)..a(270):   277, 277, 278, 278, 278, 280, 280, 280, 281, 281
a(271)..a(280):   282, 283, 283, 284, 284, 301, 285, 286, 302, 287
a(281)..a(290):   287, 304, 288, 305, 305, 289, 306, 308, 290, 308
a(291)..a(300):   309, 310, 310, 311, 311, 312, 312, 313, 313, 314
a(301)..a(310):   314, 315, 316, 316, 316, 317, 317, 318, 319, 319
a(311)..a(320):   337, 320, 320, 338, 322, 322, 340, 323, 341, 341
a(321)..a(330):   325, 342, 343, 325, 344, 345, 346, 346, 347, 347
a(331)..a(340):   348, 348, 349, 349, 350, 351, 351, 351, 352, 352
a(341)..a(350):   353, 354, 354, 355, 355, 355, 356, 375, 357, 358
a(351)..a(360):   376, 358, 359, 379, 360, 380, 379, 362, 380, 382
a(361)..a(370):   362, 383, 383, 384, 384, 384, 385, 386, 386, 386
a(371)..a(380):   387, 388, 388, 389, 390, 390, 391, 391, 391, 392
a(381)..a(390):   392, 393, 394, 394, 395, 395, 415, 396, 396, 416
a(391)..a(400):   397, 398, 418, 399, 419, 419, 400, 420, 422, 401
a(401)..a(410):   422, 423, 424, 424, 425, 425, 426, 426, 427, 427
a(411)..a(420):   428, 428, 429, 429, 430, 430, 431, 431, 432, 433
a(421)..a(430):   433, 433, 434, 434, 435, 436, 436, 457, 437, 437
a(431)..a(440):   458, 439, 439, 460, 440, 461, 461, 441, 462, 463
a(441)..a(450):   442, 464, 465, 466, 466, 467, 467, 468, 468, 469
a(451)..a(460):   469, 470, 470, 470, 471, 472, 472, 473, 474, 474
a(461)..a(470):   474, 475, 475, 476, 477, 477, 477, 478, 478, 479
a(471)..a(480):   501, 480, 480, 502, 482, 482, 504, 483, 505, 505
a(481)..a(490):   485, 506, 507, 485, 508, 509, 509, 510, 510, 511
a(491)..a(499):   512, 512, 513, 513, 514, 514, 515, 515, 516
```

## References

- OEIS Foundation, [A250026](https://oeis.org/A250026).
- M. J. H. Heule, O. Kullmann, V. W. Marek, *Solving and verifying the Boolean Pythagorean triples problem
  via cube-and-conquer*, SAT 2016.
- K. Myers, J. Parrish, *Some nonlinear Rado numbers*, Integers 18B (2018), #A6. Table to n = 30.
- K. Myers, arXiv:1501.05085 (2015). Table to n = 17.
- L. Y. Zhang, dataset doi:10.5281/zenodo.22883846 and repository `Leo-Y-Zhang/RadoRecords` (2026).
  Source of a(31) to a(60).
