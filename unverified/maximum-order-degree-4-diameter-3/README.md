# n(4,3) = 41: code, logs, graphs and tests

Supporting files for the draft ["The maximum order of a graph with maximum degree four and diameter three"](../The%20maximum%20order%20of%20a%20graph%20with%20maximum%20degree%20four%20and%20diameter%20three.pdf)
by Ivan Damnjanović and Jon A. Maccarello.

**Status: computer-assisted, not refereed, not checked by a human expert.** The proofs, the programs and this text were made with Claude (Anthropic).
There is no formal proof certificate for the orders 42 to 47. [What still needs checking](#what-still-needs-checking) says what a reader has to trust.

## Check it in a minute

Python 3.8 or newer, no packages:

    python check_sums.py         every file against SHA256SUMS
    python check_all.py          the 16 graphs of order 41 (degree 4, diameter 3, pairwise not isomorphic), then all the logs:
                                 every case needed for each order from 42 to 53 is there, finished, with no graph found; prints Tables 1 and 2 of the paper

These two do not repeat the search. The checksums only show that files are unchanged; the coverage of the cases is checked by `check_all.py`.

## Build

    cargo build --release

This builds all six programs into `target/release/`. They use only the Rust standard library, so `Cargo.lock` lists no dependencies. `rust-toolchain.toml` asks for Rust 1.94.0.

| Program | Source | Needs |
|---|---|---|
| Program A | `programA/w21.rs`, `programA/w25.rs` (same rules, faster) | x86-64 with AVX2 |
| Program B, first version | `programB/star_f1_portable.rs` | any 64-bit processor |
| Program B, second version | `programB/star_f2_portable.rs` | x86-64 with AVX2 |
| Early programs | `early/w1.rs`, `early/ddx.rs` | |

On another type of processor (for example an Apple M-series), build only the first version of Program B: `cargo build --release --bin star_f1`.
The two `_portable` files differ from `star_f1.rs` and `star_f2.rs`, which made the logs, in one point: processor time is not measured, because that used a Windows call.
The build of all six was tested on Windows 11 only. `star_f1_portable.rs` was also run on macOS (ARM). A build on Linux has not been tested.

## Repeat the search

On Windows the programs end in `.exe`.

    target/release/star_f1 run 48 4 threads=4 quiet=1           order 48, all cases, under a minute
    target/release/star_f1 run 47 4 threads=4 quiet=1           about half a minute
    target/release/star_f1 run 46 4 threads=4 quiet=1           about two minutes
    target/release/star_f1 run 41 4 case=p6 threads=4           finds the 6 graphs of case P_6, a few minutes
    target/release/star_f2 run 42 4 case=c3 threads=4           one case; cases of Q are q1 (one), v2 (0), d1, d2, d3
    target/release/w25 48 4 p1 4                                program A: order, degree, case, threads

The logs of Program A were made with the environment variable `LOOK=2`. With `LOOK=2` and one thread, `w25` gives exactly the numbers of classes and nodes in the logs of order 48.
With several threads the numbers change slightly from run to run.
For a case divided by types, such as `p3t`, also set `ORDER` to the order of the types in the first line of the log, for example `ORDER=3,7,0,2,1,8,9,4,10,5,11,6,12`.

## Hardware and time

The logged runs were made on one desktop PC: Intel Core i9-11900KF (8 cores, 16 threads), 32 GB of memory, Windows 11.
Some runs of Program B were repeated on an Apple M4 (`programB/logs_mac`).

* Program B, all orders 42 to 53: about 106 hours of processor time. Order 45 takes about 3, order 44 about 11, order 43 about 32 and order 42 about 60.
* Program A: the largest case, Q_one of order 42, alone took about 17 hours of processor time.

The PC was shared with other work, so elapsed times in the logs say little.

## What each program covers

| Orders | Programs |
|---|---|
| 53 to 49 | Program B (both versions), and the early programs `w1` and `ddx` |
| 48 to 46 | Program A, Program B (both versions) |
| 45, 44 | Program A, Program B (first version) |
| 43, 42 | Program A, Program B (some cases with the first version, the others with the second) |

So every order from 42 to 53 was excluded by at least two programs that share no code. All of them use the same budget argument and essentially the same case distinction.

| Paper | Program A | Program B |
|---|---|---|
| T | c3 | c3 |
| Q | c4 | c4 |
| Q_one, Q_0, Q_1, Q_2, Q_3 | c4s, m0, m1, m2, m3 | q1, v2, d1, d2, d3 |
| P_k | pk (pkt: divided by types) | pk |
| graphs stored | classes | classes |

## Tests

    python tests/run_tests.py                    all four groups below, about five to ten minutes; needs `cargo build --release` first
    python tests/run_tests.py hidden seconds=60  one group, longer

| Group | What it does |
|---|---|
| `hidden` | Hides known graphs, shows a part of their edges to the rules of Program A, and checks that no edge of the hidden graph is ever discarded |
| `recovery` | Starts the complete search from a part of a known graph and checks that it finds the graph again |
| `faults` | Puts twelve deliberate faults into `w21.rs`, one at a time, and checks that the hidden-graph test notices each one |
| `programB` | The same kinds of test for `star_f2`, and its complete lists of small graphs |

These are shorter versions of the tests in Section 7 of the paper. The full record is in `notes/TESTS.md` and `programB/tests_star_f2.txt`.
**Three of the 59 tests in that second list report a failure.** `programB/star_f2_accepted.txt` explains each of them. Some deliberate faults in earlier versions of Program A went unnoticed; `notes/TESTS.md` lists them.
`tests/splits.py`, `tests/splits5.py 21` and `tests/typed_small.py` check that the separate cases together give the graphs of one undivided search.

## What still needs checking

* **The argument** in Sections 2 to 5 and the appendices of the paper. All programs rest on the same budget and the same case distinction, so an error there would affect all of them. This most needs a human expert.
* **That the programs do what the paper describes.** They were tested, not formally verified. Reviews so far were made by AI agents.
* **Independent replication.** Nobody outside this project has repeated the search. A program written from the paper alone, by someone who has not read this code, would be the best test.
* **A formal proof for the orders 42 to 47.** The orders from 48 up have one by other people, cited in the paper.
* For Program A, that no two different graphs got the same 128-bit label. Program B does not use labels of this kind.
* The compiler and the computer.

An earlier version of Program A had an error: a demand could name one untouched vertex and not the others (see the end of Appendix B). It was found by reading the code.
It never had an effect in the runs that were tested for it. It was repaired, and all the orders from 48 down were run again. Only these new runs are given here.

The log of the first stage of case Q_one of order 42 (`programA/runs/42_c4s_stage1.log`) does not name the program that made it. `notes/TESTS.md` says how this stage was checked again.

## Files

* `graphs/` the ten graphs with a triangle (Theorem 1.2) and the six of case P_6, one line of edges for each graph, vertices 0 to 40.
* `programA/` source, and logs in `runs/`. The case Q_one of order 42 was done in two stages: `42_c4s.bin` holds the 152,739 graphs waiting after the first stage, `runs/parts/` the logs of the 96 parts.
  `runs/order41/` holds the runs for order 41. `status.py` is the original checker of these logs.
* `programB/` source, logs, and `notes_f2.txt` (every rule of the second version with its proof). In the logs, the path of the working folder was removed. Nothing else was changed.
* `early/` two simpler programs for the orders 49 to 53, with logs.
* `tests/` the tests, the known graphs they use, and in `recorded/` the original results of the twelve fault tests.
* `notes/` `PROOFS.md`, the proofs in the form in which they were first written, closer to Program A; `TESTS.md`, how Program A was tested and reviewed, and its known weak spots.
* `count_starts.py` counts the starting graphs of Lemma 3.3 again: `python count_starts.py 5`, a few seconds, needs numpy.

