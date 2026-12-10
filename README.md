# Shannon’s binary knight (OEIS A397519)

Kirill Romashov · Updated 11 December 2026 · Research notes for independent review

Scott R. Shannon’s binary knight takes the smallest unused nonnegative integer whose right-aligned binary expansion places no two zero cells a chess knight’s move apart. Whether every nonnegative integer appears remains open. [OEIS A397519](https://oeis.org/A397519)

## Every number of the form $2^r-3$ occurs

For every integer $r\ge2$, some term of A397519 equals $2^r-3$. A permanent omission would force each sufficiently late row ending in 677, 776 or 777 in base eight to be followed by one ending in 666. Counting the two possible children of a shorter binary prefix gives a growing excess of the three marked endings and rules out that possibility.

[English preprint (3-page PDF)](A397519-single-zero-preprint.pdf) · [LaTeX source](A397519-single-zero-preprint.tex) · [Proof and verification files (ZIP)](A397519-family-verification.zip)

Independent checks of the prefix count and the forced successor are welcome. The paper credits the edge case found by @PythonProgrammer77, the earlier octal-rigidity argument and @brennanmceachran's restriction on adjacent digits. The supplement includes the individual Lean checks and the numerical verification scripts. [Research discussion on Left to Solve](https://lefttosolve.com/api/desk/board?problem=oeis-a397519)

## Arbitrarily long intervals from eight distinct terms of A397519

For every power of two $L=2^k$ with $k\ge 1$, **every integer from $506L-5$ through $508L-6$ is a sum of eight pairwise distinct terms**. These intervals contain $2L$ consecutive integers. Seven distinct terms already give every odd integer from $506L-5$ through $508L-7$. Both conclusions follow from the greedy rule without any assumption about missing values. [Read the proof in English](eight-distinct-terms.md) · [Russian research note (PDF)](A397519-six-sums-attempt.pdf)

### What six distinct terms cover

| Summands available for the certificate | Every integer covered, inclusive |
| --- | --- |
| Values with recorded indices in the first 200,000,000 terms | 15 to 2,932,385,358,958 |
| The same values together with $2^{40}-1$ and $2^{41}-1$, both guaranteed to occur | **15 to 4,032,034,699,648** |

There is also a result on every dyadic scale. The length-$L$ interval $[125L-5,126L-6]$ contains at least $\tfrac12 L^{\log_{16}13}$ integers representable by six distinct terms. The exponent is about 0.92511. **Whether six-term sums contain whole intervals of unbounded length remains open.**

Download the Python verifier and the original ZIP into the same directory. With Python 3.10 or later, the following command checks the interval certificate and prints six summands for its right endpoint. Replace the final argument with any integer in the certified range to get its representation. The output gives a recorded index or the all-ones formula for each summand. [Python verifier](A397519-six-sums-check.py) · [Certificate data (ZIP)](A397519-verification.zip)

```sh
python3 A397519-six-sums-check.py A397519-verification.zip 4032034699648
```

## Earlier note on octal rigidity

Let $R$ be the set of numbers attained by the sequence. If some $2^r-3$ with $r\geq2$ never appears, then for every fixed $k\geq1$ the length-$k$ octal endings occurring arbitrarily late are exactly the words over $\{6,7\}$ of that length. For example, the only eventual two-digit endings are 66, 67, 76 and 77 in base eight, and each occurs arbitrarily late.

Under the same assumption, sums of six members of $R$, even with repetitions allowed, have upper Banach density zero. Every integer from 21 onward is a sum of seven **pairwise distinct** members of $R$. The 8 December note proposed proving arbitrarily long six-sum intervals to settle the single-zero family. The 11 December preprint settles that family by counting octal endings directly. [Earlier proof (PDF)](A397519-octal-rigidity.pdf)

The original certificate covers every integer from 15 through 2,135,281,085,414 with six distinct observed terms. The offline calculator in the ZIP supports this original range. Unpack the archive and open `A397519-calculator.html` to see the six values and their zero-based indices.

The ZIP also contains Python verifiers, Lean files for the earlier geometric and arithmetic steps, the C++ generator and the computational certificates. Its README documents the archived 200-million-term computation. The SHA-256 of the ZIP is `faa2ba5e4c60bd614e2e5255992bc94b5bd202026035c37e247fbfc4a16b61e6`.

Kirill Romashov initiated and directed the project. An OpenAI assistant developed the mathematical arguments, programs and exposition. Independent checks and references to prior work are welcome. [Original conjecture at Left to Solve](https://lefttosolve.com/p/oeis-a397519) · [Community note #1972407](https://lefttosolve.com/api/desk/board?problem=oeis-a397519&since=1972406)
