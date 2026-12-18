# Almost all products have a unique factor pair

Kirill Romashov research project · 18 December 2026 · Working paper v2

[Full proof, English](Digit-Products-Proof-EN.pdf) · [Доказательство по-русски](Digit-Products-Proof-RU.pdf) · [Counts through 21 digits](counts21.csv) · [Review notes and prior work](REVIEW.md) · [Question #3](https://github.com/rkvrkvrkv/a397519-binary-knight/issues/3)

Take all positive integers with exactly $k$ digits in a fixed base $b\ge 3$, drawn from any fixed alphabet of two different digits. Leading zeros are forbidden. Call this set $A_k$ and its size $N$. Count pairs without regard to order, including squares. If $r(z)$ counts representations of $z$ by these pairs, write

$$
L_k=\binom{N+1}{2}-|A_k A_k|,\qquad C_k=\sum_z\binom{r(z)}2.
$$

**Theorem in this draft.** For $\varphi=(1+\sqrt5)/2$,

$$
0\le L_k\le C_k\le (2\sqrt{2\varphi})^k\exp(o(k))=o(4^k).
$$

In particular, $|A_k A_k|\sim N^2/2$. The proportion of pairs admitting another factorization within $A_k$ is exponentially small. The bound also controls the number of ordered non-diagonal solutions to $xy=uv$. Page 5 applies [Soundararajan and Xu, Corollary 3.2](https://arxiv.org/abs/2212.06098v2) to obtain a complex normal limit for sums of Steinhaus random multiplicative functions on these sets.

## Why the sum over ratios works

Every collision can be recorded using a reduced ratio $p/q$ with $1<p<b^{k/2}$. After extracting any powers of the base, a split at digit $i$ forces the digit at $i+s$ on at least one branch of the tree of solutions. A Fibonacci count bounds the number of solutions for that ratio. A large delay $s$ weakens this individual bound but narrows the residue class for the denominator. The two effects compensate in the sum.

## The original question

For base four and digits 2 and 3, the [15 December note](https://github.com/rkvrkvrkv/a397519-binary-knight/tree/a1df6c01159fd6c3221b3ee85ec3b4c15e172a3b/notes/2026-12-15/collisions) gives $L_k\ge4(9/4)^{k-16}$ for $k\ge16$. Thus the absolute loss has an exponential lower bound even though the fraction tends to zero.

| Digits | Unordered pairs | Different products | Extra representations |
| ---: | ---: | ---: | ---: |
| 16 | 2,147,516,416 | 2,147,515,584 | 832 |
| 17 | 8,590,000,128 | 8,589,999,365 | 763 |
| 18 | 34,359,869,440 | 34,359,867,224 | 2,216 |
| 19 | 137,439,215,616 | 137,439,212,798 | 2,818 |
| 20 | 549,756,338,176 | 549,756,328,909 | 9,267 |
| 21 | 2,199,024,304,128 | 2,199,024,289,507 | 14,621 |

For every length checked, each repeated product has exactly two unordered representations. At length 21 this accounts for 29,242 pairs, roughly one in 75.2 million. Whether the base-four alphabet ever gives three representations remains open here, as does the exact exponential growth rate of the loss. This result leaves the A397519 permutation question open.

## Reproduce the checks

Use a Unix shell, GNU coreutils, GCC with C++17 and 128-bit integer support, and Python 3.8 or later. Run the commands inside this folder. Leave assertions enabled.

```sh
bash verify.sh 13
bash verify.sh 21
```

The first command is a short test. The second runs both base-four programs through length 21, compares their full lists of ambiguous pairs and runs the multi-base tests. Allow several minutes. Both commands verify the distribution checksums. See [REVIEW.md](REVIEW.md) for what the checks cover and where the two programs share an argument.

To typeset the notes, install XeLaTeX, Noto Serif, Noto Sans and Latin Modern Math. The sources share [style.tex](style.tex).

```sh
xelatex -halt-on-error Digit-Products-Proof-EN.tex
xelatex -halt-on-error Digit-Products-Proof-RU.tex
```

Kirill Romashov initiated and directed this project. OpenAI’s ChatGPT developed the proof, code and text. This manuscript awaits independent review. The earlier Lean proof concerns the lower bound. The upper bound and the corollary are analytic arguments without a Lean formalization. References, corrections and checks are welcome in [issue #3](https://github.com/rkvrkvrkv/a397519-binary-knight/issues/3). No priority claim is made.
