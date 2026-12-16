# Reproducing the orbit checks

Run in this directory on an unmodified checkout. No network calls are made by the checks. The recorded environment was Linux x86-64, CPython 3.12.16 with the pinned packages in [requirements.txt](requirements.txt) and GCC with OpenMP. Use an ordinary Python interpreter with assertions enabled.

## Short route

```sh
sha256sum -c SHA256SUMS
python3 -B verify.py --suite overlap
```

This part uses only the standard library. The first test enumerates the 30 subgroups of the symmetric group on four positions and 65 distinct word orbits. It checks 9,451,520 integer inequalities on all 65,535 nonempty binary codes of length four. The second test covers all 32,768 codes containing the chosen true word, 1,048,576 one-bit corrections and 262,144 probability inequalities. It checks a product with its complement at even and odd lengths and four binomial cutoffs at crossover 0.1. The test explicitly records where the eventual 0.4 probability estimate fails.

## Full run

```sh
python3 -m pip install -r requirements.txt
python3 -B verify.py --recount --threads 5
```

The runner compares all 26 program outputs byte for byte with their reference files and fails on a difference. A [record of the run](REFERENCE-RUN.txt) lists the individual checks. The optional recount compiles two independent C++17 programs. One generates a matrix and enumerates its code by two tables. The other reads the matrix and uses a Gray-code traversal. Each visits 68,719,476,736 input vectors. Both matched all 129 histogram entries. The reference histogram SHA-256 is `edc9a00e88a8819d868ab3e67ebd6a68cf40d15297ef85d7f3149af329433743`.

Omit `--recount` for Python only. Use `--suite local`, `--suite count`, `--suite boundary`, `--suite channel` or `--suite structure` for a subset. For an intentionally edited checkout, `--skip-hashes` skips the file manifest only. Floating-point diagnostics can differ in their last digits across platforms. Inspect the reported difference before accepting it.

## What is and is not certified

| Location | Mathematical content | Evidence |
| --- | --- | --- |
| [overlap](overlap/) | Per-word monotonicity, intersections, conditioning and central types | Exact integers and fractions for finite examples. The uniform length proof uses an analytic Berry–Esseen bound. |
| [local/checks](local/checks/) | Supported local actions, the two entropy inequalities, ML ties and certified exponent at 0.45 | Exact likelihood sums, directed bounds and support enumeration. |
| [count/checks](count/checks/) | Common abelian group, binary flips and erasures, products and moments | Directed bounds for both optimizer switches. Direct finite checks of pair laws and translated likelihood moments. |
| [boundary](boundary/) | One-row volume test and truncated cycle traces | Exact comparisons for 2,364 small instances. The parameter search is decimal arithmetic, not interval certification. The earlier Bridge checks use [bridge_checks.py](structure/bridge_checks.py) and the shared [certify.py](structure/certify.py). |
| [channel](channel/) | Posterior sampling, entropy interpolation, finite parity example | The histogram, average and parity bounds use integers or fractions. The entropy and dispersion diagnostics use floating point. A separate exact one-page existence argument uses no histogram. |
| [structure](structure/) | Chief kernels, regular images, Sylow shapes, changes of measure and traces | Integer bounds for the regular comparison, tilted witnesses and unrestricted numerical comparisons. Direct small examples test subgroup and cycle steps. Numerical optimization is diagnostic. |

**Regular comparison.** The list of groups through order 12 uses the classification cited by Bridge. The program checks regularity, closure, distinct element-order profiles, all 27,214 group–seed pairs and 125 noise cells. The 412 spectra retain multiplicities. Degradation bounds each score between its endpoint values. In the fixed-point logarithm, scale by $2^{80}$, normalize the input to $[1,2]$, and sum 32 odd terms of twice the inverse hyperbolic tangent at $z\le1/3$. Rounding down the odd powers costs under four scaled units per power, by induction using $4/9+2/3+1<4$. Each term division adds under one unit. The doubled sum misses by under 320 units and the remaining tail by under one. The allowance of 512 units covers both. The unrestricted calculation includes 4,624 ternary shapes at length 27 and separate pruning at length 32.

**Witnesses.** The optional [search program](structure/find_tilts.py) proposes alternatives to the saved weights. The exact [verifier](structure/check_tilts.py) reads the supplied JSON without running a search. The checker uses the mean for the count and the maximum for a single orbit. Repeated programs from earlier archives are stored once. The static checks do not prove the limit arguments in [the proof map](REVIEW.md).

## Rebuilding the papers

```sh
bash build-papers.sh
```

The script compiles 13 manuscripts twice each into a separate build directory. Use TeX Live with pdfLaTeX, XeLaTeX, Latin Modern and Noto Sans. Local Exponent and Count use XeLaTeX, unicode-math and TikZ. The other notes use pdfLaTeX, mathpazo, helvet, amsmath, amssymb, xcolor, booktabs, fancyhdr, geometry, hyperref and microtype. PDF metadata can change on rebuilding. The file manifest applies to the distributed copies.

## Historical packages

The 13 December matching tests and 14 December source package are separate from this dated directory. The old matching paper and related attribution are linked from [the overview](README.md). To reproduce the original 13 December manifest, use the [13 December revision](https://github.com/rkvrkvrkv/a397519-binary-knight/tree/090b196e90e82f02004cb0ad5952f34ac06db880/transfer). Its README subsequently gained a bibliographic addendum. The historical [14 December directory](https://github.com/rkvrkvrkv/a397519-binary-knight/tree/308cae591f3af05f6193979848f73b7d4e2cc21d/orbits) has separate instructions for the large permutation-group data and external catalogue runs. The offline checks do not rebuild that catalogue.
