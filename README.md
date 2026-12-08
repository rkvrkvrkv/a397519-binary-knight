# Octal rigidity in Shannon’s binary knight

Kirill Romashov · 8 December 2026 · Research note for independent review

[Read the three-page proof (PDF)](A397519-octal-rigidity.pdf) · [Download the verification package (ZIP)](A397519-verification.zip)

Scott R. Shannon’s [OEIS sequence A397519](https://oeis.org/A397519) places the smallest unused nonnegative integer on each row of a right-aligned binary array, subject to the rule that no two zero cells lie a chess knight’s move apart. Whether every nonnegative integer appears remains open.

## A consequence of one permanent omission

Let $R$ be the set of numbers attained by the sequence. If some $2^r-3$ with $r\geq2$ never appears, then for every fixed $k\geq1$ the length-$k$ octal endings occurring arbitrarily late are exactly the words over $\{6,7\}$ of that length. For example, the only eventual two-digit endings are 66, 67, 76 and 77 in base eight, and each occurs arbitrarily late.

Under the same assumption, sums of six members of $R$, even with repetitions allowed, have upper Banach density zero. Every integer from 21 onward is a sum of seven **pairwise distinct** members of $R$.

## A finite check without the omission assumption

Every integer from **15 to 2,135,281,085,414**, inclusive, is a sum of six distinct terms observed in the first 200,000,000 rows. Download and unpack the ZIP, then open `A397519-calculator.html` in a browser to get the six values and their zero-based indices for any target in that interval.

The ZIP also contains Python verifiers, Lean files for the geometric and arithmetic steps, the C++ generator and the computational certificates. Its README lists the commands and distinguishes the checks rerun on 8 December from the archived 200-million-term computation. The SHA-256 of the ZIP is `faa2ba5e4c60bd614e2e5255992bc94b5bd202026035c37e247fbfc4a16b61e6`.

## Open question

Do six-term sums of attained values contain intervals of arbitrarily large length? A positive answer would rule out every permanent omission in the family $2^r-3$. [Current work on the original conjecture at Left to Solve](https://lefttosolve.com/p/oeis-a397519) · [Community note #1972407](https://lefttosolve.com/api/desk/board?problem=oeis-a397519&since=1972406)

Kirill Romashov initiated and directed the project. An OpenAI assistant developed the mathematical arguments, programs and exposition. Independent checks and references to prior work are welcome.
