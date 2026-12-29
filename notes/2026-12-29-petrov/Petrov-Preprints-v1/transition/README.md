# Two exchanges, three spectra

[Working note in Russian](Petrov-Transition.pdf) · [Typst source](Petrov-Transition.typ)

Fix an integer h ≥ 0 and k = 17 + 2h. Take k disjoint groups, each with seven owners and three colours. Put the following matrix M(t) in the first group, with t = 0, 1 or 2. Each row is an owner. Columns are local colours A, B and C. The other k − 1 groups have the same neutral matrix N. There are no balls outside these diagonal blocks.

~~~text
               M(t)                   N
       A         B         C        A   B   C
  1    3k        0         0        3k  0   0
  2    3k        0         0        3k  0   0
  3    12+2h     8+h−t     31+3h+t  k   2k  0
  4    1         3k−1      0        0   3k  0
  5    1         3k−2      1        0   2k  k
  6    1         6         3k−7     0   0   3k
  7    2         6+h+t     43+5h−t  0   0   3k
~~~

Each row sums to 3k and each column to 7k. A unit increase in t exchanges a B of owner 3 for a C of owner 7. It preserves support. This operation compares two inputs, and is never part of a proposed solution to either input.

For positive integer s replace every ball by s copies. A cyclic interval schedule puts these copies in slots on a circle of any positive integral length. Each owner and each colour must use distinct consecutive slots, read cyclically. Empty slots may be discarded. The spectrum is the set of feasible s.

| t | Spectrum | Construction |
|:--|:--|:--|
| 0 | Empty | The necessary inequalities fail for every scale. |
| 1 | All positive even integers | For s = 2 use 255 + 30h slots. Repeat every slot s/2 times. |
| 2 | All positive integers | For s = 1 use 129 + 15h slots. Repeat every slot s times. |

For the first two rows, [Theorem 1](../spectra/Petrov-Spectra.pdf) applies with p and r zero, b = (1,1), q = (0,1), (x,y) = (1,6) and (X,Y) = (2,6+h+t). Its criterion is 0 ≤ t − 1/2 ≤ 1 and sk even. The strict hypothesis fails at t = 2, where the direct construction applies instead.

The neutral block works at every integer length T between 7ks and 21ks. Use consecutive positions j = 0,...,21ks−1, assign them to row floor(j/(3ks)), column floor(j/(7ks)) with zero-based indexing, and reduce modulo T. Different groups share no vertices. Any schedule of the whole graph restricts to its first block after deleting empty slots.

## Reproduce the results

From the package root run

~~~sh
python3 -B transition/check_transition.py
python3 -B transition/hall_family.py
~~~

Keep the sibling directories ten and spectra. These two scripts use only the Python standard library. Use Python 3.10+ without optimization.

**Positive schedules and actual swaps.** The first script checks the explicit runs and the signs of the twenty inequalities from Theorem 1. The runs are affine functions of h with fixed activity patterns. The program tests the identities at h = 0 and 1, nonnegative slopes and positive initial lengths. This covers all h ≥ 0. For the schedules, a word such as 146 denotes local owners 1, 4 and 6 active in columns A, B and C. A dash denotes an idle column.

All three unscaled deals admit one round of disjoint swaps. A short proof is on page 2. For h = 0 the files [moves-0.csv](moves-0.csv), [moves-1.csv](moves-1.csv) and [moves-2.csv](moves-2.csv) are complete lists of pairs. Within each triple, the owner (0–118), global colour (0–50) and copy within the corresponding cell are zero-based. Unlisted balls stay in place. The program regenerates a solution, then independently replays the supplied pairs from the initial multiplicities. It checks unique usage of every moved ball and all 6,069 final owner-colour pairs. Each list has 2,958 swaps and 153 untouched balls. These counts are for one special and sixteen neutral blocks. The example in § 18 of the spectra paper uses seventeen identical blocks and has different counts. The optional flag `--export` rewrites the three CSV files.

**A second route for the exclusions.** The second script bypasses Theorem 1 and Normaliz. It shares the arc subdivision and polygon clipping code with [the minimum-order paper](../ten/Petrov-Ten.pdf), pages 1, 2, 7 and 8. It never uses the 13-parameter certificate. Here are the details needed to audit the computation.

1. Measure lengths in units of sk/2 and put r = 1/k. Row arcs have length 6, colour arcs length 14, and the circumference is 14 + H with 0 ≤ H ≤ 28. Each mixed-cell demand is a + br. The pairs (a,b) are listed in `demands`. Relax r to the whole interval (0,1/17].
2. The seven row arcs and three missing colour arcs cover every position three times. Pairing endpoints gives closed walks of total winding three. The geometric enumeration in `ten/Proof/strict.py` splits their parameter sets into 720 one-walk segments, 2,018 two-walk segments and 972 three-walk triangles. Arc union and intersection lengths are affine on each simplex. Every placement is covered, including degeneracies.
3. Two pure A rows must consume 12 of the 14 units of A. The available length for the remaining rows is at least two at each vertex. Keep the face of equality. For every assignment of the five other rows and each subset of them, the demand of any colour cannot exceed the available length of that colour in the union of their row arcs. Only necessity is used.
4. Write the resulting inequalities as p·w ≥ b r, where w are barycentric coordinates on a segment, triangle or face. Eliminate r by comparing every lower with every upper bound, including 0 and 1/17. Clip by the resulting inequalities using integer homogeneous coordinates. A positive r exists exactly if each upper bound is positive at some surviving vertex, since the average then makes them all positive at once.
5. For t = 0 no feasible point remains. For t = 1 all remaining vertices have H = 1. Hence the original integral circumference must be 15sk/2, forcing even s since k is odd. The 200 surviving systems are candidate regions, not a count of colourings. Explicit schedules supply sufficiency.

The negative result only concerns cyclic interval schedules. It is not a counterexample to [the one-round exchange conjecture](https://arxiv.org/abs/2603.18253v2).

