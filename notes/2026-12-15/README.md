# Products of binary words and short windows for matching codes

Kirill Romashov research project · 15 December 2026 · Working notes for independent review

[Three-page English note](Products-and-Windows.pdf) · [LaTeX source](Products-and-Windows.tex) · [Complete table](products.csv) · [Обзор по-русски](Knight-Orbits.pdf) · [Lean 4 proofs and scope](../../formal/)

## Follow-up on the original words

[Product collisions in a two-digit Cantor set](collisions/) gives an exponential lower bound on the loss for every $k\ge16$, proved in Lean, and an upper bound for any fixed ratio, proved on paper. Both results apply to the unpadded words. The [18 December follow-up](../2026-12-18/digit-products/) gives a proof of the limiting proportion for independent review.

## A product question

Let $A_k$ consist of the $2^k$ binary words built from exactly $k$ blocks chosen independently from 10 and 11. For example $A_2=\{10,11,14,15\}$ in decimal. The [one-parity manuscript](../../parity/one-parity.pdf) places this family in A397519. The following conjecture can also be studied independently of that sequence.

**Conjecture.** If $N=2^k$, then $|A_k A_k|\sim N(N+1)/2$.

There are exactly $3^k$ sums, as seen by writing each word as $4^k-1$ minus a base-four word on digits 0 and 1. The divisor bound gives the near-quadratic exponent for the products of this family. The [three-set sum–product statement](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html#ErdosSzemerediProved) also handles multiplication by an arbitrary set of $N$ nonzero rationals. Controlling the leading constant in the conjecture requires more.

The first collision occurs at $k=7$. The equality $11194\cdot16058=11966\cdot15022=179753252$ involves four terms of A397519 at indices 1065, 1275, 1139 and 1189 respectively, starting at index zero.

| Blocks | Unordered pairs including squares | Different products | Difference |
| ---: | ---: | ---: | ---: |
| 6 | 2,080 | 2,080 | 0 |
| 7 | 8,256 | 8,255 | 1 |
| 12 | 8,390,656 | 8,390,598 | 58 |
| 16 | 2,147,516,416 | 2,147,515,584 | 832 |

The difference counts representations after the first. Up to 16 blocks, each repeated product has exactly two unordered representations. The table is finite evidence only. A related [theorem checked in Lean](../../formal/NearTop.lean) gives exact uniqueness for words padded on the left with as many ones as their original bit length. That argument needs the padding.

## A local consequence of the divisor law

Page 2 states the input from [Corollary 6 in Section 11](../../orbits/Orbit-Divisor-Law.tex#L414-L421). Assuming that input for the five-edge channel, for any target rate in $[1,3/2]$ and every sufficiently large $X$ there is a length in $[X,X+O((\ln X)^3)]$ approximating the rate with an error tending to zero. The same proof works in any fixed progression $v\bmod q$, with the lower endpoint adjusted to $R_{\gcd(v,q)}$ and a width constant depending on $q$.

The proof uses the prime number theorem, the Chinese remainder theorem and [Iwaniec’s Jacobsthal bound](https://arxiv.org/abs/1306.1064). A [sharper bound](https://github.com/openai/math/blob/main/lean/docs/021.md) improves the window. No Riemann hypothesis is needed here. The underlying divisor law remains a working manuscript. The statement concerns asymptotic approximation and supplies no certified finite error for a given length.

The [Russian companion](Knight-Orbits.pdf) examines different questions, including products with the integers from 1 to 1024 and triples of consecutive lengths centered on a prime. Its prime-distribution assumptions apply to that separate argument. Its product count is for two different sets.

## Reproduction

Run these commands in this directory. The small test uses Python 3.10 or later without external packages. It compares two greedy generators through index 28,304, checks the first collision, verifies the examples for exponents 2 to 20 on the [research page](https://romashov-math.ruezhik.chatgpt.site/ru/#knight), and checks the numerical examples in the Russian note.

```sh
python3 Verify-Knight-Orbits.py
```

For the full table use a C++17 compiler and, for the second count, Python with NumPy. Both programs default to 12 blocks. The full run visits over two billion pairs for the last row alone. Lower the thread count to limit memory use. Without OpenMP omit the compiler flag.

```sh
c++ -std=c++17 -O3 -fopenmp products.cpp -o products
OMP_NUM_THREADS=3 ./products 16 > check.csv
diff -u products.csv check.csv
python3 crosscheck.py 16 > check.txt
diff -u crosscheck.txt check.txt
sha256sum -c SHA256SUMS
```

The [C++ count](products.cpp) appends base-four digits and groups products modulo 1024. The last five digits of a factor depend only on its index modulo 32. The [second count](crosscheck.py) subtracts masks from an all-ones word and partitions the products into disjoint numerical intervals. Both sort full 64-bit unsigned values including squares. The largest possible product is $(2^{32}-1)^2<2^{64}$. Zero in the last CSV column means there is no repeated product. The [second run](crosscheck.txt) agrees in every column for all 16 rows.

The [bibliographic addendum](../../transfer/RELATED-WORK.md) credits Alman, Li and Pratt for the weighted entropy formula in the matching preprint. The English PDF was built with Tectonic and Latin Modern fonts. For review, please give the section, the proposed correction and any reproducible counterexample in [Issues](https://github.com/rkvrkvrkv/a397519-binary-knight/issues).

Kirill Romashov initiated and directed the project. OpenAI’s ChatGPT developed the arguments, code and text. Neither external refereeing nor priority is claimed.
