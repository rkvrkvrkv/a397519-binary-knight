# A divisor law for transitive matching codes

**Reproducibility package · 14 December 2026 · version 1**

Kirill Romashov initiated and directed this research. OpenAI’s ChatGPT developed the mathematical arguments, code and exposition. The manuscripts are research drafts open for independent review.

This package contains the sources of the deterministic matching papers, the witness files, the saved search records, and the programs discussed in §55 of the long manuscript. The published PDFs, the separate note on noisy channels and the small independent checks are in the [project directory](https://github.com/rkvrkvrkv/a397519-binary-knight/tree/main/orbits).

The short note gives a self-contained answer to two questions about position transitivity and how the group depends on block length. In the long manuscript, §§3–8 give the main upper bound, §50 and its subsections cover fixed groups and their generators, and §§54a–54h cover simultaneous constructions. The finite tables are separate from the asymptotic argument.

For a first pass, install SymPy and run the offline checks below. For a full enumeration, use the data and compiler instructions further down. The offline checks compare saved results and reproduce selected computations. Rebuilding the full catalogue requires separate data, time and memory.

## Offline checks

Run all commands from this directory. The regular checks use Python 3 and SymPy. The tested versions were Python 3.12 and SymPy 1.14. Leave assertions enabled in every language. Do not set PYTHONOPTIMIZE, use python -O or compile with -DNDEBUG.

~~~sh
python3 -m pip install sympy==1.14.0
python3 check.py
~~~

If SymPy is installed, check.py needs no network. Use --fast to omit the longer local tests or --no-hashes to work on an edited copy. SHA256SUMS covers the release files other than itself. To check hashes alone, run the following command.

~~~sh
sha256sum -c SHA256SUMS
~~~

The offline checks are designed to separate different kinds of evidence.

| Program | What it checks |
| --- | --- |
| certificate.py | 1,252 exact rational comparisons from an earlier proof of the small range of Lemma 2. Section 5 now gives an entirely hand-checkable proof. |
| analytic_check.py | Constants in that proof, endpoint tests on a finite grid, and the six-column table for the ordered pair (2,3). |
| local_tests.py | Relaxed count vectors, additional examples and lifted cycles. |
| values.py, examples.py | Small examples, integer comparisons for 2p, the greedy construction, and the numerical illustration in §45. |
| threep.py | Independent dynamic programming for 3p, exact comparison at the cutoff and checks of the finite constants. |
| seeds.py | For 14 sets of parameters, construction and verification of projection injectivity, shift invariance, balanced edge counts and the integer difference lattice in §28b. |
| prefix.py | Commutator support, sparse markers, period-completion counts and rational conditional moments from §§50 and 54a–54h. |
| infinite.py | 38,430 commutator checks, 27 cases of cancellation, 37,172 packing checks including four failed rounds, fixed row widths and absorption of old stages. |
| two_three.py | Direct identities for 300 even chain sizes and 363 degrees from 91 to 453. Integer difference checks for 815,822 ordered pairs at degrees 91–147. |
| primitive.py | All 43 primitive cases in Theorem Q, including the stabilizer thresholds and the exceptional 8T48 test. |
| four.py | The 47 lower witnesses avoid 00, and individual group maxima coincide for four and five letters over all 546 classes of degrees 2–14. |
| cycles.py | Exact Burnside counts of the orbits in the two direct enumerations. |
| setwise.py | All 651 partial actions of the specified form on 1–5 points, with the path and separation tests of Lemma U1. Also 157 small row automorphism counts, 67,944 single-tape rotations and 3,232 integer differences. |
| separation.py | 9,330 possible nonempty offset restrictions up to width 8 with shuffled conjugates, 2,477 successive restrictions in 253 degree pairs, 357 histogram mode checks and the circular and coset calculations. |
| witness.py | All 47 lower witnesses plus two larger-alphabet witnesses. Checks each stabilizer order, transitivity and both projections. Also enumerates the independent ternary projection bounds for 7 and 11. |
| nine.py | The nine-position local lemma used at degree 45. |
| audit.py | Compares the submitted ledgers, all class totals, table values and saved direct-enumeration records. |

For extended tests on six and seven points use the command below. Combined with the regular tests on up to five points this covers all 88,239 labeled partial swap/triple structures of those sizes. Exactly 83,439 satisfy the open-component hypothesis. The test checks paths, preservation of a missing slot and the absence of a common translate for the required pairs. It does not enumerate all possible colorings.

~~~sh
python3 -B setwise_large.py --jobs 4
~~~

A successful audit of saved records cannot by itself establish the validity of a search algorithm. Sections 47–49 describe the upper-bound proof. Reproduction of the catalogue searches is described below. Statistical tests and finite examples do not establish the asymptotic results. No general proof here has been checked by a formal theorem prover.

## Data conventions

The graph for table.csv has allowed pairs 00, 01, 02, 10, 20. Both projections must be injective. The same permutation acts on both tapes. A group must be transitive on all coordinate positions in the finite table.

- T is the optimum under that requirement. M is the unrestricted matching number. F is the best value from independent cyclic row shifts and all row permutations over all row widths b dividing n. V and p refer to the constrained-rotation construction of §29 when one is available. A zero in those last fields means no such candidate.
- id is the catalogue identifier within the degree or a label for an explicit group. x and y are **strings**. Preserve leading zeros. Large integers exceed the exact range of standard binary floating point. Read the CSV as text or with arbitrary-precision integers.
- In witnesses.json a generator is a zero-based list of images of the positions, from source index to target index. Use the generators there with the supplied words. A conjugate copy of the same group may require a corresponding change of labels.
- logs/standard and logs/relabeled contain the two upper-bound ledgers. Each has one text file per degree from 2 through 46. The headers give the exact incumbent, class counts, rules and field order. The larger degree parser expands generator lists only for classes above its preliminary cutoff. Every skipped class is included in the order-vector tally. Degree 1 is trivial. Degree 47 follows from Theorem D.
- logs/literal contains one row per direct check. Its fields are degree, catalogue ID, group order, maximum from direct enumeration, number of pair orbits, number of words visited, and the maximum obtained by the zero-threshold stabilizer search.

## Primitive actions without the external catalogue

The inputs are primitive.json and logs/binary.txt. The check of 976 nonempty subset representatives and 10,105 transporters verifies distinctness and the exceptional properties of 43 groups. The completeness claim uses the external classification count of Seress, as explained in §49b. Regenerate the subset certificate with GMP installed as follows.

~~~sh
g++ -std=c++17 -O3 binary.cpp -lgmpxx -lgmp -o binary
python3 primitive.py --rebuild ./binary
~~~

After downloading the larger catalogue one may append --data data to cross-check the identifiers below degree 32. In primitive.csv, binary_max is an orbit size. The next field counts nonempty subset orbits through half the degree. The h fields are stabilizer orders, so divide the group order by h to get an orbit size. The column ternary_h uses one three-letter projection. The five fields starting with h22 use the two leaf counts from §49c, with large implemented by taking the degree. The last field uses the subgraph with edges 01, 02, 10, 20, 33.

## The 30-position code

The encoder iterates over 226,800 arrangements of the six row types, two directions and 19,683 choices of nine shifts. The tenth shift is forced. The test compares every original tuple of parameters with the result of reading **each** tape in isolation. The checks are applied to all 8,928,208,800 messages. The 17,856,417,600 separate readings are for one full run.

~~~sh
g++ -std=c++17 -O2 triples.cpp -o triples
./triples 0 40
./triples > my-triples.log
cmp my-triples.log triples.log
~~~

The two optional arguments specify a half-open interval of layout indices from 0 to 453600. Omit both for the full check. The checksum modulo 2^64 is 8870049910070015168. Two complete runs at optimization levels O2 and O3 gave identical output. The checksum is a diagnostic. The exhaustive comparisons are made by assertions.

For the version excluding 00 use the following build. All 8,928,208,800 messages in this version were checked as well. Its checksum is 5569078290874236800.

~~~sh
g++ -std=c++17 -O2 -DNO_00 triples.cpp -o triples4
./triples4 > my-triples4.log
cmp my-triples4.log triples4.log
~~~

## Obtain the external classification data

The replay relies on the classification of transitive permutation groups up to conjugacy in the GAP TransGrp data. The files below are obtained separately. This package does not redistribute the full generator catalogue. The two data parsers read numeric records without evaluating GAP code. The scripts need no running GAP session.

~~~sh
curl -fL https://deb.debian.org/debian/pool/main/g/gap-transgrp/gap-transgrp_3.6.3-1_all.deb -o trans.deb
curl -fL https://www.math.colostate.edu/~hulpke/transgrp/trans32.tgz -o degree32.tgz
echo '8ac5342efa62e429d4781c3d2f31f8436860e5975819f3fc0676a337730ebf16  trans.deb' | sha256sum -c -
echo '02d600886d410bba5d3b8844c08ff0a0246552566b2b3726ccd39a711d1aa80b  degree32.tgz' | sha256sum -c -
dpkg-deb -x trans.deb trans
pkg=trans/usr/share/gap/pkg/TransGrp
python3 catalogue.py "$pkg" data --upper 30 --verify
python3 larger.py "$pkg" data $(seq 31 46) --degree32 . --verify > my-orders.txt
cmp my-orders.txt logs/order-vectors.txt
~~~

The degree-32 file is streamed. SymPy checks transitivity and group order for each expanded generator list. The order vector for degree 32 contains 2,801,324 entries. Across degrees 2–46 the two ledgers each account for 3,302,362 classes. Each needed 1,848 searches after the other rules. Many classes are resolved immediately by their order.

## Upper-bound replay

Use C++17 with the GMP C and C++ development libraries installed. The reference runs used GCC on 64-bit Linux. All comparison scripts use exact integers for the bounds.

~~~sh
g++ -std=c++17 -O3 solver.cpp -lgmpxx -lgmp -o solver
g++ -std=c++17 -O3 -DCHECK_ALL_ORDERS solver.cpp -lgmpxx -lgmp -o checked
g++ -std=c++17 -O3 blocks.cpp -lgmpxx -lgmp -o blocks
python3 replay.py data regular --solver ./solver --blocks ./blocks
python3 replay.py data shuffled --solver ./checked --blocks ./blocks --shuffle
for n in $(seq 2 46)
do
    cmp regular/$n.txt logs/standard/$n.txt || exit 1
    cmp shuffled/$n.txt logs/relabeled/$n.txt || exit 1
done
python3 audit.py --data data
~~~

For a shorter trial, pass only selected degrees, for instance python3 replay.py data trial 6 14 21. Never use a release ledger as the destination of a new run. The two replays share the main algorithm. The second uses a deterministic relabeling, reverses and inverts the generators and recomputes stabilizer orders as the support tables are built. They are consistency checks of the same approach. For the seven special degree-45 groups the separate local argument is in nine.py and the additional direct search ledger is logs/nine-scan.txt.

### Additional compiler check

The full relabeled replay for degrees 2–46 was also run with undefined-behavior checks enabled in both blocks.cpp and the order-checking solver. All 45 ledgers agreed byte for byte. The wide five-letter direct check was repeated with these checks enabled through degree 10. For this test replace -O3 by -O2 -fsanitize=undefined -fno-sanitize-recover=all in the commands above and below, retaining -DCHECK_ALL_ORDERS for the solver and -DWIDE for the direct enumeration. This is a diagnostic for executed code paths only.

## Direct small-degree audit

~~~sh
g++ -std=c++17 -O3 -DWIDE direct.cpp -o wide
python3 direct_check.py data checks $(seq 2 10) --direct ./wide --solver ./checked
python3 direct_check.py data full-checks $(seq 2 14) --direct ./wide --solver ./checked
~~~

The final command is intentionally slow and requires substantial free memory. For speed one may compile without -DWIDE through degree 13. Degree 14 requires the wide version. The algorithm acts on every allowed pair word in the five-symbol alphabet by breadth-first orbit closure. It uses no order cutoff within a selected group, no division by the presumed stabilizer order, and no block or split pruning. It counts both projections directly.

The complete direct check visits 158,631,675,275 group-word inputs in 495 classes. It covers every class of degrees 2–13 and the twelve classes of degree 14 with order strictly greater than T14. At degree 14 each selected class has 6,103,515,625 inputs. The reference comparison for **each** individual group is the maximum from a separate search starting at zero. The general upper-bound ledgers instead start at the submitted lower witnesses.

## Four letters and a separate count of orbits

~~~sh
g++ -std=c++17 -O3 four.cpp -o four
python3 four.py --data data --degree $(seq 2 14) --solver ./checked --four ./four
g++ -std=c++17 -O3 cycles.cpp -o cycles
python3 cycles.py --data data --binary ./cycles
~~~

The four-letter calculation removes 00, visits 22,658,472,336 group-word inputs and compares the maxima with the five-letter stabilizer search starting at zero. The format of logs/four is the same as logs/literal, with the direct fields referring to four letters. The comparison covers all classes through degree 14 starting at degree 2.

For the additional cycle-index check, cycles.cpp enumerates 119,592,269 group elements in 528 classes via transversals from SymPy. For the other 18 classes, cycles.py uses the Stirling recurrence with a parity restriction for alternating groups. In logs/cycles.txt each row gives degree, ID, order and the counts with 1 through n cycles. The orbit totals agree group by group with the separate enumerations. They are 154,270,955 for four letters in 546 groups and 815,151,231 for five letters in the 495 groups selected above. This checks orbit counts independently of the maximality tests.

## Scope of verification

These are proposed proofs and reproducible computations. The classification data and the correctness of the software remain dependencies of the finite table. The divisor law and the two-quantifier argument do not assume the computed table. The effective constructions in §§54a–54h are existence results with very large thresholds. The example code checks parts of those constructions at small sizes, without attempting to run the full universal construction at its activation thresholds.
