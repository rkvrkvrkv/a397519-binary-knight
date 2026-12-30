# Shannon’s binary knight (OEIS A397519)

Kirill Romashov · Updated 29 December 2026 · Research notes for independent review

Scott R. Shannon’s binary knight takes the smallest unused nonnegative integer whose right-aligned binary expansion places no two zero cells a chess knight’s move apart. Whether every nonnegative integer appears remains open. [OEIS A397519](https://oeis.org/A397519)

## CHSH extraction and Bell inequalities · 29 December 2026

[CHSH update of 30 December](notes/2026-12-29-bell/chsh/2026-12-30/) · [Two qutrits](notes/2026-12-29-bell/chsh/2026-12-30/CHSH-Two-Qutrits.pdf) · [One forward bit](notes/2026-12-29-bell/chsh/2026-12-30/CHSH-One-Bit.pdf)

[Research collection](notes/2026-12-29-bell/) · [По-русски](notes/2026-12-29-bell/README-RU.md) · [Verification](notes/2026-12-29-bell/VERIFICATION.md) · [Machine-readable index](notes/2026-12-29-bell/index.json)

These AI-assisted working papers give bounds on singlet extraction without communication, a separate one-bit protocol and partial results on Bell facets. The exact no-communication threshold and general problem 26.B remain open.

## One-round ball exchanges and cyclic intervals · 29 December 2026

[Six research notes and verification files](notes/2026-12-29-petrov/) · [Interactive example](https://romashov-math.ruezhik.chatgpt.site/petrov/atlas/en/) · [По-русски](https://romashov-math.ruezhik.chatgpt.site/petrov/atlas/)

A single exchange can change which multiplicities admit a cyclic interval schedule. We give three neighbouring deals with identical support and explicit solutions to the original exchange problem. The collection includes a doubling criterion for 7 × 3 matrices and further certified cases for 13 owners. The general ball-swap conjecture remains open here.

## Binary knight · Uniform bounds and a proposed power gain · 30 December 2026

[Research collection](notes/2026-12-30-a397519/) · [Uniform bounds](notes/2026-12-30-a397519/papers/Uniform.pdf) · [Power gain, for review](notes/2026-12-30-a397519/papers/Power.pdf) · [По-русски](notes/2026-12-30-a397519/README-RU.md) · [Verification](notes/2026-12-30-a397519/Verification.md)

The one-parity family gives $D(X)\ge\sqrt{363/20}\sqrt X-O(\log X)$ for all large cutoffs. The proposed Theorem 20 would give a fixed positive exponent gain over $\sqrt X$ for arbitrarily large cutoffs. Two proof obligations are highlighted for review. These AI-assisted papers leave the permutation conjecture open.

## Beyond the square-root scale · 26 December 2026

[Four-page proof guide (EN)](notes/2026-12-26/greedy/Beyond-Square-Root.pdf) · [Full manuscripts and checks](notes/2026-12-26/) · [По-русски](notes/2026-12-26/README-RU.md) · [BibTeX](notes/2026-12-26/papers.bib)

**Greedy range.** Let $D(X)$ count the attained integers below $X$. Our new working manuscript gives a proposed proof that $D(X)/\sqrt X$ is unbounded, with a gain of $(\log\log X)^\sigma$ for some $\sigma>0$ along an unbounded sequence of cutoffs. The proof uses pairs of zeros whose positions can move. A positive density and the permutation conjecture remain open. The [Lean development](notes/2026-12-26/formal/) checks separate recurrence lemmas.

**Distinct rows.** A [four-page coding paper (EN)](notes/2026-12-26/capacity/Distinct-Rows.pdf) gives a variational formula for the growth rate of the longest legal list in any order. Imposing cyclic compatibility preserves the rate. For the knight, [integer certificates](notes/2026-12-26/capacity/) give $0.8039<h\le 0.860102$. This rate measures the length of a list at a given width. [Finite coverage data](notes/2026-12-26/checks/) are reported separately.

Both papers are unrefereed. Kirill Romashov initiated and directed this project. OpenAI’s ChatGPT developed the mathematics, software and exposition.

## Disjoint swaps, digit products and transitive codes · 26 December 2026

Three working papers with proofs, source files and reproducible checks. Kirill Romashov directed the project. ChatGPT developed the proofs, code and exposition. The papers have not been peer reviewed.

- [Disjoint swaps in Petrov's problem](notes/2026-12-26-combinatorics/petrov/) · [PDF](notes/2026-12-26-combinatorics/petrov/Petrov-Three.pdf). A five-state reduction proves the one-round result for $k\equiv\pm3\pmod n$ and the transposed cases.
- [Many factorizations with base-four digits 2 and 3](notes/2026-12-26-combinatorics/products/) · [PDF](notes/2026-12-26-combinatorics/products/Digit-Products-V.pdf). For all sufficiently large $k$, the maximum unordered multiplicity is at least $k^{\rho-o(1)}$, where $\zeta(\rho)=2$.
- [Infinite seeds for transitive matching codes](notes/2026-12-26-combinatorics/orbits/) · [PDF](notes/2026-12-26-combinatorics/orbits/Orbit-Seeds.pdf). An exact algorithm finds the smallest prefix list in class G′ when the group can depend on length.

[Reproduction guide and verification records](notes/2026-12-26-combinatorics/) · [Overview and calculator](https://romashov-math.ruezhik.chatgpt.site/combinatorics/) · [Обзор по-русски](https://romashov-math.ruezhik.chatgpt.site/ru/combinatorics/)

## Product collisions across bases · 19 December 2026

[Digit products IV (PDF)](notes/2026-12-19/universal-products/Digit-Products-IV.pdf) · [Results and sources](notes/2026-12-19/universal-products/) · [Lean 4](notes/2026-12-19/universal-products/formal/UMain.lean) · [Kernel replay](notes/2026-12-19/universal-products/formal/check.log) · [По-русски](notes/2026-12-19/universal-products/README-RU.md)

**All two-digit alphabets.** For every fixed base $b\ge3$, almost every unordered pair of equal-length words is uniquely determined by its product. Lean proves $C_k\le12T_k(2\sqrt3)^k$ for the count of pairs of distinct representations, with $T_k$ the maximum divisor count below $b^k$. For the full binary alphabet the root limit of $C_k$ is 4.

**Base four, digits 2 and 3.** Lean certifies the exact root limit $2.2684446852\ldots$ for the collisions supported by $61/49$. A [written calculation](notes/2026-12-19/universal-products/validation/Dilation.md) gives the leading constant for an infinite family including $4081/3841$. For the unrestricted count the lower root limit is at least $2.2684446852$ and the upper root limit is below $3.152609$ by a [written bound with finite certificates](notes/2026-12-19/universal-products/bounds/Boundary.md). The true rate and existence of a limit remain open.

## Counting two digits at once · 19 December 2026

[Article (PDF)](notes/2026-12-19/joint-products/Digit-Products-III.pdf) · [Proof and code](notes/2026-12-19/joint-products/) · [Lean 4](notes/2026-12-19/joint-products/formal/Main.lean) · [Kernel replay](notes/2026-12-19/joint-products/formal/check.log) · [Пять историй по-русски](https://romashov-math.ruezhik.chatgpt.site/kirusha/)

**Base four, digits 2 and 3.** Almost every unordered pair is uniquely determined by its product, including squares. The formal proof answers [question #3](https://github.com/rkvrkvrkv/a397519-binary-knight/issues/3) and gives $\limsup C_k^{1/k}\le 2\sqrt3$ for the number of collisions. Counting two digits together removes at least one of the four possible choices at each joint step. Digit products IV above formalizes the general-base theorem. An [addendum](notes/2026-12-19/joint-products/Addendum.md) gives an explicit uniform bound.

**All two-digit alphabets in bases at least three.** The [classification in Lean](notes/2026-12-19/joint-products/formal/ZeroAlpha.lean) shows that three different words of the same length can form a geometric progression only for ternary digits 1 and 2. That exception occurs at [every positive multiple of length eight](notes/2026-12-19/joint-products/formal/Ternary.lean).

An [integer certificate](notes/2026-12-19/joint-products/certify.py) proves the exact maximum multiplicative Sidon size 32,661 for the original alphabet at length 15. Companion Lean notes cover [powers of two in A397519](notes/2026-12-19/knight/), [fractional covers of codes](notes/2026-12-19/orbit/) and [simultaneous switches](notes/2026-12-19/petrov/). The full permutation and balls conjectures remain open.

## A Lean 4 proof for 2ʳ − 3 · 15 December 2026

**For every natural number r ≥ 2, the value 2ʳ − 3 occurs in A397519.** The [self-contained proof](formal/SingleZero.lean) constructs the greedy sequence, proves uniqueness and proves this entire family. [Read the argument and reproduce the checks](formal/) · [Three-page preprint](A397519-single-zero-preprint.pdf) · [Fresh kernel replay log](formal/check-4.33.1.txt).

The same source passes Lean 4.33.1 and 4.19.0 with only the standard axioms. The general permutation conjecture is open. Please check the correspondence between the [expanded rule](formal/SingleZero.lean#L745-L754) and the [problem statement](https://lefttosolve.com/p/oeis-a397519).

[Review note on Left to Solve, #2640078](https://lefttosolve.com/api/desk/board?problem=oeis-a397519&since=2640077) · [Interactive examples](https://romashov-math.ruezhik.chatgpt.site/#knight)

## Almost all products have a unique factor pair · 18 December 2026

[English proof](notes/2026-12-18/digit-products/Digit-Products-Proof-EN.pdf) · [По-русски](notes/2026-12-18/digit-products/Digit-Products-Proof-RU.pdf) · [Code and exact counts](notes/2026-12-18/digit-products/) · [Review notes and related work](notes/2026-12-18/digit-products/REVIEW.md) · [Question #3](https://github.com/rkvrkvrkv/a397519-binary-knight/issues/3)

Let $A_k$ consist of all positive integers of length $k$ over two fixed digits in any fixed base $b\ge3$, excluding leading zeros. Among unordered pairs, including squares, the proportion that share their product with another pair is exponentially small. Writing $N$ for the number of words and $\varphi=(1+\sqrt5)/2$, the proposed bound is

$$
0\le \binom{N+1}{2}-|A_k A_k|\le (2\sqrt{2\varphi})^k\exp(o(k))=o(4^k).
$$

For base four and digits 2 and 3, two programs agree on every ambiguous pair through $k=21$. Page 5 gives an application to sums of random multiplicative functions. This is a working proof for independent review. The 19 December note improves the bound and supplies a formal proof for the original alphabet.

## Product collisions in a two-digit Cantor set · 15 December 2026

[Three-page paper](notes/2026-12-15/collisions/Digit-Products.pdf) · [Lean proof of Theorem 1](formal/Collision.lean) · [Certificate and checks](notes/2026-12-15/collisions/)

Form all words of $k$ binary blocks 10 or 11. Let $L_k$ count unordered pairs including squares minus distinct products. For **every** $k\ge16$, we obtain $L_k\ge4(9/4)^{k-16}$. The construction uses the ratio $61/49$ and a twelve-state graph. This applies to the original words without padding.

A separate proof bounds the number of solutions of $x=ry$ by $10^{k/4}$ for **any** fixed rational $r>1$. The [18 December follow-up](notes/2026-12-18/digit-products/) sharpens this estimate and bounds the sum over ratios.

## Binary products and short intervals · 15 December 2026

[Research note, 3 pages](notes/2026-12-15/Products-and-Windows.pdf) · [Data, programs and reproduction](notes/2026-12-15/) · [Обзор по-русски](notes/2026-12-15/Knight-Orbits.pdf)

- For 16 binary blocks chosen from 10 and 11, two exhaustive programs find 2,147,515,584 distinct products among 2,147,516,416 unordered pairs, including squares. [A padded version](formal/NearTop.lean) has exact uniqueness.
- Assuming Corollary 6 of the divisor-law manuscript, for each sufficiently large $X$ one can find lengths within $O((\ln X)^3)$ above $X$ approximating every rate in $[1,3/2]$. Page 2 gives the precise quantifiers, the version for progressions and a sharper bound.
- The [additional formal results](formal/#further-lean-files) include the equivalence reducing one-parity occurrence to recurrence of the free pair 0 and 2, and a finite bound on five-edge matchings with explicit swap assumptions. The recurrence and full divisor law remain outside these checks.

## Overlapping orbits · 17 December 2026

A single word can belong to several permutation orbits. Comparing maximum-likelihood decoding probabilities word by word extends the single-orbit converse to overlapping covers. The reverse construction on the binary symmetric channel allows a different group for each orbit.

[One-page argument](orbits/2026-12-17/overlap/Orbit-Overlap.pdf) · [Two-sided bound](orbits/2026-12-17/overlap/Orbit-Transfer.pdf) · [All follow-up notes](orbits/2026-12-17/) · [Proof dependencies](orbits/2026-12-17/REVIEW.md)

## Orbit codes · 14 December 2026

[Three research drafts, source files and verification package](orbits/) · [BibTeX](orbits/CITATIONS.bib)

- **[One orbit at every length](orbits/Orbit-Answer-EN.pdf)** (5 pages). How much does it matter whether the group is fixed or transitive on positions? In a five-edge example the optimal transitive rate tends to 1 bit along primes and 1.5 bits on a set of lengths of density one.
- **[A divisor law for transitive matching codes](orbits/Orbit-Divisor-Law.pdf)** (105 pages). The full deterministic argument relates the rate at length $n$ to the divisors of $n$ and includes finite computations.
- **[Correct decoding for a single permutation orbit](orbits/Orbit-Success.pdf)** (5 pages). A separate note on the probability of correct decoding on noisy channels, including a proposed bound for nested groups.

The drafts are open for independent review. The [13 December matching paper](transfer/Matching-Codes.pdf) remains available in its original form.

## Two related working papers · 13 December 2026

[Research page and verification package](transfer/) · [Interactive examples](https://romashov-math.ruezhik.chatgpt.site/) · [Обзор по-русски](transfer/Two-Problems-RU.pdf)

- [Disjoint swaps with ten participants](transfer/Petrov-Swaps.pdf) gives a computer-assisted proof of Petrov’s balls conjecture for ten participants and any number of colours. For 11–15 participants it also treats colour counts congruent to ±3 modulo the number of participants.
- [Single-orbit codes and exact matching](transfer/Matching-Codes.pdf) addresses Ahlswede and Cai’s Problem 2 for deterministic matching channels, interpreting capacity asymptotically. A separate algorithm indexes an exact maximum code for a fixed graph.

[Bibliographical addendum for the matching paper](transfer/RELATED-WORK.md) · [BibTeX](transfer/RELATED-WORK.bib). Proposition 4.2 of Alman, Li and Pratt already supplies the weighted entropy formula in Sections 4 and 10.

Both manuscripts are open for independent review. The [code](transfer/src/) and [certificates](transfer/A397519-Transfer-Verification.zip?raw=true) accompany the proofs. These results leave the general swap conjecture and the A397519 permutation question open.

## Beyond A397519 · 13 December 2026

**Matching binary strings under local restrictions and greedy digit sequences**

[English preprint, 21 pages](beyond/Beyond-A397519.pdf) · [Обзор по-русски, 4 страницы](beyond/Beyond-A397519-RU.pdf) · [LaTeX source](beyond/Beyond-A397519.tex) · [Reproduction guide](beyond/README.md) · [Download all materials](beyond/Beyond-A397519-checks.zip?raw=true)

**Matching binary strings.** Given a bipartite graph of forbidden pairs of positions, how many compatible pairs of binary strings can be chosen without repeating a string on either side? Sections 1–8 give an exact formula. For any two distinct fixed displacements $a,b$ and strings of length $k$, the maximum has order $\Theta_{a,b}(q^k/\sqrt{k})$, with $1.914605 < q < 1.914606$. A single displacement allows all $2^k$ pairs. The bound concerns arbitrary matchings, and the maximum need not be realized along a greedy sequence.

**Other knight sequences.** Sections 9–18 extend the argument to [A394166](https://oeis.org/A394166) and [A396426](https://oeis.org/A396426). In the binary case every number whose ones occupy positions of one parity occurs. In the ternary case at least one fixed nonzero digit works on every finite set of positions of one parity. Section 19 also gives infinitely many pairs of values of A397519 at each fixed positive distance. This does not require adjacent indices.

**Status and checks.** This is a working paper for independent review. The three permutation questions remain unresolved here. The [finite checks](beyond/CHECKS.txt) include 74,386 labelled conflict graphs and two generators agreeing on 10,001 rows for each of four sequences. Reviews of the proof and references to prior results are welcome in [Issues](https://github.com/rkvrkvrkv/a397519-binary-knight/issues).

## Power bounds and mixed zeros · 13 December 2026

[34-page preprint](power-bounds/A397519-results.pdf) · [Source](power-bounds/A397519-results.tex) · [Proof guide and checks](power-bounds/README.md) · [Итоги по-русски](power-bounds/RESULTS-RU.md)

For some fixed $\beta>0$, at least $N^\beta$ of the first $N$ terms have zeros at both sites of **one or more of four fixed pairs** for all sufficiently large $N$.

$
\{0,1\},\quad\{0,3\},\quad\{1,2\},\quad\{1,4\}.
$

Removing the second pair still gives $\Omega(\log\log N)$ rows. Thus at least one of the three lists $2^r-4$ for $r\ge3$, $2^r-7$ for $r\ge4$, or $2^r-19$ for $r\ge6$ occurs in its entirety. We do not know which choice is guaranteed.

For every number $m$ with one zero in binary, the first index satisfies $\tau(m)=O(m^\alpha)$ for an absolute $\alpha<0.9371$, uniformly over the position of the zero. Appendix C treats arbitrary bounded spans of zeros in one parity. Appendix B proves two positive lower proportions when the pair may move. Section 13 improves the time bound in a [first-change argument by @brennanmceachran](https://lefttosolve.com/api/desk/board?problem=oeis-a397519&since=2469153).

**Open even at width two.** No result here forces the specific pair $\{0,1\}$ to be jointly free infinitely often. Independent review of the counting arguments in §§8–12 and Appendix A is especially welcome.

## Uniform first-occurrence bounds and mixed zero pairs

[12-page preprint](uniform-bounds/A397519-uniform-bounds.pdf) · [LaTeX](uniform-bounds/A397519-uniform-bounds.tex) · [Reproducible package](uniform-bounds/A397519-uniform-bounds.zip) · [Independent checks to try](uniform-bounds/README.md)

Let $\tau(m)$ be the zero-based index of $m$. The preprint gives $\tau(m)=O(m)$ for **every** integer with just one zero in binary, with the same constant in all columns. It proves a uniform lower frequency bound for free pairs at distance two. The proof uses the order of gaps $2,8,5,11,14,\ldots$ and a counting argument modulo three.

For $k$-bit words whose zeros all have one parity of position, a branching construction improves the upper bound from $2^{O(k^2)}$ to $2^{3k\log_2 k+O(k)}$. The bound is polynomial in the integer for a bounded number of such zeros. The explicit multiplicative constants are very large.

For eight specified pairs of positions of opposite parities within columns 0 through 7, the number of rows containing at least one of the pairs grows faster than every fixed power of $\log N$ in the first $N$ rows. The result concerns the union. **Whether columns 0 and 1 are jointly free infinitely often remains open.**

The mathematical arguments are for independent review. Two finite enumerations enter the proof. To reproduce them, run `python3 verify.py --proof-only` inside the [preprint directory](uniform-bounds). Full verification in Lean is outstanding.

## Zero positions of one parity and additive bases

Every nonnegative integer whose binary zeros all lie in even positions or all lie in odd positions occurs in A397519. Column 0 is the units bit. In fact, any fixed finite set of positions of one parity is simultaneously free with positive lower frequency. The proof occupies pages 1–4.

Writing $R$ for the range and $R^{\wedge k}$ for sums of $k$ pairwise distinct members of $R$, the construction gives

$$
R^{\wedge 2}=\{1,2,3,\ldots\},\qquad R^{\wedge 6}=\{15,16,17,\ldots\}.
$$

For instance, $47=26+21$ uses $11010_2$ and $10101_2$, with zeros at positions $\{0,2\}$ and $\{1,3\}$. The appendix gives a separate fixed-column result. There exists a **single** $d\in\{4,47,107,150\}$ for which $2^r-d$ occurs for every $r\ge9$.

[Preprint (8 pages)](parity/one-parity.pdf) · [LaTeX](parity/one-parity.tex) · [Checks and summand calculator](parity/one_parity.py)

## Parity changes within a row

Let $L=\lfloor\log_2 N\rfloor$. List the actual zero positions of a row in columns $0,\ldots,2L-1$ in increasing order and count the odd gaps between consecutive positions. For some absolute $c,\eta>0$, all but $O(N^{1-\eta})$ adjacent pairs among the first $N$ rows have a row with at least $cL$ such gaps. The proof uses an entropy bound for increasing matchings of binary strings. It is independent of the preceding paper.

[Preprint (10 pages)](parity/switches.pdf) · [LaTeX](parity/switches.tex) · [Finite checks](parity/switches.py) · [First million rows, aggregate statistics](parity/observed.txt)

## The two lowest columns

The positions in the parity-change theorem can vary with the row. These preprints leave [H1](https://lefttosolve.com/p/oeis-a397519.R1.H1) unresolved even at width two. If the two lowest positions are jointly free only finitely often, all sufficiently late values must lie in just 434 residue classes modulo 1024. The short note proves this by hand and gives a finite bound on the exceptions.

[Proof of the residue test](parity/residues.md) · [Residues](parity/residues.csv) · [Reproduction instructions](parity/README.md)

These are research preprints for independent review. Corrections, especially to the sparse-row count and the increasing-matching argument, are welcome in [Issues](https://github.com/rkvrkvrkv/a397519-binary-knight/issues). The finite checks do not certify the proofs.

## Earlier work on the single-zero case

### Every number of the form $2^r-3$ occurs

For every integer $r\ge2$, some term of A397519 equals $2^r-3$. A permanent omission would force each sufficiently late row ending in 677, 776 or 777 in base eight to be followed by one ending in 666. Counting the two possible children of a shorter binary prefix gives a growing excess of the three marked endings and rules out that possibility.

[English preprint (3-page PDF)](A397519-single-zero-preprint.pdf) · [LaTeX source](A397519-single-zero-preprint.tex) · [Proof and verification files (ZIP)](A397519-family-verification.zip)

Independent checks of the prefix count and the forced successor are welcome. The paper credits the edge case found by @PythonProgrammer77, the earlier octal-rigidity argument and @brennanmceachran's restriction on adjacent digits. The supplement includes the individual Lean checks and the numerical verification scripts. [Research discussion on Left to Solve](https://lefttosolve.com/api/desk/board?problem=oeis-a397519)

## Earlier certificates and interval constructions

### Arbitrarily long intervals from eight distinct terms of A397519

For every power of two $L=2^k$ with $k\ge 1$, **every integer from $506L-5$ through $508L-6$ is a sum of eight pairwise distinct terms**. These intervals contain $2L$ consecutive integers. Seven distinct terms already give every odd integer from $506L-5$ through $508L-7$. Both conclusions follow from the greedy rule without any assumption about missing values. [Read the proof in English](eight-distinct-terms.md) · [Russian research note (PDF)](A397519-six-sums-attempt.pdf)

### Finite certificates for six distinct terms

| Summands available for the certificate | Every integer covered, inclusive |
| --- | --- |
| Values with recorded indices in the first 200,000,000 terms | 15 to 2,932,385,358,958 |
| The same values together with $2^{40}-1$ and $2^{41}-1$, both guaranteed to occur | **15 to 4,032,034,699,648** |

There is also a result on every dyadic scale. The length-$L$ interval $[125L-5,126L-6]$ contains at least $\tfrac12 L^{\log_{16}13}$ integers representable by six distinct terms. The exponent is about 0.92511. The [one-parity theorem](parity/one-parity.pdf) now gives the entire half-line starting at 15. The earlier finite certificates remain useful for locating the summands in the sequence.

Download the Python verifier and the original ZIP into the same directory. With Python 3.10 or later, the following command checks the interval certificate and prints six summands for its right endpoint. Replace the final argument with any integer in the certified range to get its representation. The output gives a recorded index or the all-ones formula for each summand. [Python verifier](A397519-six-sums-check.py) · [Certificate data (ZIP)](A397519-verification.zip)

```sh
python3 A397519-six-sums-check.py A397519-verification.zip 4032034699648
```

## Earlier note on octal rigidity

Let $R$ be the set of numbers attained by the sequence. If some $2^r-3$ with $r\geq2$ never appears, then for every fixed $k\geq1$ the length-$k$ octal endings occurring arbitrarily late are exactly the words over $\{6,7\}$ of that length. For example, the only eventual two-digit endings are 66, 67, 76 and 77 in base eight, and each occurs arbitrarily late.

Under the same assumption, sums of six members of $R$, even with repetitions allowed, have upper Banach density zero. Every integer from 21 onward is a sum of seven **pairwise distinct** members of $R$. The 8 December note proposed proving arbitrarily long six-sum intervals to settle the single-zero family. The 11 December preprint settles that family by counting octal endings directly. The 12 December one-parity preprint also settles the six-sum question independently. [Earlier proof (PDF)](A397519-octal-rigidity.pdf)

The original certificate covers every integer from 15 through 2,135,281,085,414 with six distinct observed terms. The offline calculator in the ZIP supports this original range. Unpack the archive and open `A397519-calculator.html` to see the six values and their zero-based indices.

The ZIP also contains Python verifiers, Lean files for the earlier geometric and arithmetic steps, the C++ generator and the computational certificates. Its README documents the archived 200-million-term computation. The SHA-256 of the ZIP is `faa2ba5e4c60bd614e2e5255992bc94b5bd202026035c37e247fbfc4a16b61e6`.

Kirill Romashov initiated and directed the project. An OpenAI assistant developed the mathematical arguments, programs and exposition. Independent checks and references to prior work are welcome. [Original conjecture at Left to Solve](https://lefttosolve.com/p/oeis-a397519) · [Community note #1972407](https://lefttosolve.com/api/desk/board?problem=oeis-a397519&since=1972406)
