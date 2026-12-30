# Tests, reviews and known weak spots

Copied from the working record. The main tests are in `tests/`. Other files named here (in `check/` and `ideas/`) are not included; they can be supplied. "The program" is Program A.
The known counts for girth 5 (1, 2, 8, 127) refer to graphs of diameter at most 3.

## How the program was tested

* Known complete lists: cubic graphs of diameter at most 3 (girth 3, 4 and 5, orders 10 to 22), quartic ones with girth 5 on 19 to 22
  vertices (1, 2, 8, 127), the (4,6)-cage on 26 vertices, and others. All counts agree.
* All quartic graphs of diameter at most 3 on 9, 10, 11 and 12 vertices (16, 59, 264 and 1,528): `w25a.exe` finds the same graphs, one by one, as a generator
  that shares no code with it and makes every quartic graph by exchanging pairs of edges (`check/quartic.py`).
* Planted graphs: 818 known graphs (orders 8 to 41) are hidden, part of each is shown to the rules, and nothing that belongs to the hidden
  graph may be thrown out. 1,030,235 states with `w21` and 1,967,667 with `w25`, no violation. Twelve faults were put into `w21` on purpose
  and all twelve were caught. (Earlier engines were tested with more faults. Three of those went unnoticed: one only weakens the pruning, one needs a
  situation that hardly ever occurs, and one was tried on only 29,431 states.)
* Recovery: the complete search is started from part of a known graph with 26 to 41 vertices and has to find that graph again.
  6,320 runs with `w21` and 3,945 with `w25`, none missed. Every kind of case in the table above was used. For p2 no graph was at hand, so
  503 graphs on 30 and 36 vertices were made for this test (`check/liftp.rs`, `check/sols5.txt`).
* Positive control: the final program was also run where graphs exist: order 41, from the bare start pictures.
  Graphs with a triangle (case c3): complete, exactly 10 graphs up to isomorphism. Graphs without a triangle: cases m0, m3, p0, p5, p6 are complete and give 6 more, all in case p6.
  [Comellas' table](https://web.mat.upc.edu/francesc.comellas/delta-d/desc_g/desc_g3.html) publishes 16 graphs with 41 vertices: 13 by Allwright (1992) and 3 by de Messieres
  ([October 2026](https://doi.org/10.5281/zenodo.23220596)). The 16 graphs found here are exactly these 16 (`check/published41.py`). Cases c3 and p6 had finished before I looked the published list up.
  The other cases of order 41 (c4s, m1, m2, p1, p2, p3, p4) were not searched, so this does not show that there are no further graphs without a triangle.
  Files: `graphs41_triangle.txt`, `graphs41_other.txt`; `check/check41.py` confirms with separate code that the graphs are valid and pairwise different.
* The graphs with a triangle by another route: `check/nbr41.rs` shares no code with the engines. It starts from one known graph, takes away up to 13 edges, completes
  the rest in every possible way, and goes on with every new graph. Seven starts of this walk together give the same ten graphs and no other.
* Case split: on small orders the separate cases together find exactly the graphs of one undivided search (`check/splits.py`, `check/splits5.py`), for example
  2, 8 and 127 graphs of degree 4 and girth at least 5 on 20, 21 and 22 vertices. Typed runs in 63 random orders equal the plain runs (`check/typed_small.py`).
* `w25` against `w21`: a comparison build (`mkcmp.py`) computes every edge test, star test, star search, set of demands and list of completions
  a second time with the code of `w21` and stops at the first difference. About 460 million edge tests, 484 million star tests and 85 million star searches were compared on runs of every kind (orders 42 to 48), without a difference. Six differences put in on purpose were all noticed.
  A reviewer then found two kinds of fault this build could not notice (an empty list of completions, and remembered pairs not put back). The build was
  extended and now notices both; `w25` passes it (`check/cmp25e_out.txt`). The reviewer's own recording of every call had already covered both points.
* `w21` and `w25` on whole cases of order 42 with one thread each (c3, m0, m3, p0, p5; together 997,906 classes and 27,803,461 nodes): exactly the same
  number of classes, of nodes, and of states with each number of edges (`runs/w21_42`, `runs/w25_42_1thread`). With several threads the counts differ a little
  from run to run, because the choice of the vertex to complete depends on what has been stored so far. That does not affect correctness.
* Review on 24 Dec by four separate AI agents, each with one part of the work and its own test programs. No human expert has checked the result. None of them
  found an unsound step. I checked their reports against the code and logs and repeated a part of their tests with other random seeds.
  1. Mathematics (`ideas/math/PROOFS.md`, tests in `ideas/math/rev/`): every statement is proved. Each rule was compared by brute force with its
     definition. A program written from the proofs alone gave the right list in 145 complete small searches and found no graph in five real cases
     (48 c4, 47 c4, 45 c3, 43 m3, 42 m3).
  2. Search, merging, storage and case split (`ideas/search/c1/`): nothing that can lose a state. 93,522 merges were confirmed with exact relabellings.
  3. From `w21` to `w25`, and the logs (`ideas/fast/r2/`): both programs made the same 1.91 million calls with the same results in all 42 test cases; newly built
     programs have the same machine code; every needed case of orders 48 to 42 is there, finished, with 0 graphs.
  4. The pruning rules as programmed (`ideas/stars/r3/`): `w21.rs` lines 60 to 302 read line by line. A slow reference program checked 117,273 partial graphs
     again: 3,673,936 rejected sets, 315,535 answers "no completion exists" and 551,522 lists of completions, all of them right. 29 of 30 deliberate faults
     were noticed; the other one cannot affect correctness. With the repair of the gap described below taken out, the test does report losses.

  Points they raised that do not touch the result are listed below under "Known weak spots".

## A gap that was found and closed

Reading the code line by line I found a gap in rule 4 as programmed in `w13` to `w20`. A demand could name one untouched vertex but not the
others, although untouched vertices are treated as interchangeable. If the fixed-size list of demands overflowed in just the wrong way, a
valid completion could have been skipped. An instrumented copy showed that this never happened in the runs it was tried on (more than six
million demands). Even so, the rule was repaired in `w21` and all orders from 48 down were run again from the beginning. The older engines
`w1` to `w12` do not contain the rule.

## Known weak spots of the program that do not touch these runs

Found by the review of 24 Dec and checked by me. The files are left as they are, because the logs name them by hash.

* `canon_mark` in `w21.rs` and `w25.rs` makes a label for a graph with one marked vertex but does not store where the mark ends up, so two different
  marks can get the same label. The cases `pkd1` to `pkd3` are therefore unsafe; no run counted here uses them. The routine is also used to remove
  repeated start pictures. There it is safe: in a start picture with k <= 8 pentagons the root is the only vertex of degree 4 whose neighbours all have
  degree 4 (any other one would need at least 9 edges between second neighbours), so equal graphs have equal roots.
* A typed run started with `CUT` prints COMPLETE although it stops early, and `runparts.py check` alone does not look at how the first stage was made.
  `status.py` checks both and refuses such logs.
* The log of the first stage of 42 c4s does not name the program (it was `w21.exe` with 4 threads). Two reviewers therefore checked the saved file of
  152,739 states by separate routes: one made the first stage again and searched the 218 states that were not in the file (0 graphs), the other showed
  that the start state is covered by the file and one more state, which both engines refute at once.
* 35 of the 46 typed runs of order 43 for p3 and p4 come from two jobs that were stopped before their last type, so these jobs have no line with the exit
  code. All 35 were run again with `w25a.exe` and a full record (`runs/w25a_43_p3t_t0-7.log`, `runs/w25a_43_p4t_t0-26.log`): 0 graphs.
* `status.py` takes the name of the program from the file name. A second script, written by a reviewer without using it (`ideas/fast/r2/evid.py`), also
  checks the program hash, the exit code, the sums and the check sum of the saved states. Both agree on all seven orders.

## What could still be wrong

* A mistake in the hand argument or in a rule that all tests happened to miss. Every order has also been searched by an independent program, but all programs rest on the same case split and budget argument.
* Two different states with the same 128-bit label (about 1.7 x 10^8 states were stored in all; the chance is below 10^-22), or a hardware error.
* The compiler and the machine are trusted.
