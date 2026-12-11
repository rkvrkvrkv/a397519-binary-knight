# A ten-bit test for the two lowest free positions in A397519

Kirill Romashov research project · 12 December 2026 · Research note for independent review

Let $a_t$ be [Scott R. Shannon’s binary knight sequence](https://oeis.org/A397519). Rows and columns start at zero. Write $X_t$ for the positions of the zero bits in the usual binary expansion of $a_t$ without leading zeros. Use one zero cell for $a_0=0$ and empty sets for negative times. Write $N_d(S)$ for the nonnegative columns at distance $d$ from a member of $S$. The greedy rule selects the least unused nonnegative integer whose zero set lies in

$$
F_t=\mathbb N_0\setminus\big(N_1(X_{t-2})\cup N_2(X_{t-1})\big).
$$

In this note a string such as **023** denotes a *set of column indices*, here $\{0,2,3\}$. Define $f_N(S)$ as the number of turns $0\le t<N$ on which $S\subseteq F_t$. Put $m=f_N(01)$. The question [H1 at width two](https://lefttosolve.com/p/oeis-a397519.R1.H1) is whether $m$ tends to infinity.

## Statement

Let $D$ consist of the residues modulo 1024 whose ten-bit expansion, **including** any initial padding zeros, contains none of the following sets of zero positions as a subset.

| Size | Forbidden subsets under eventual failure |
| --- | --- |
| 2 | 01, 45 |
| 3 | 023, 124, 234 |
| 4 | 1467, 2358, 1278, 2378 |
| 5 | 02568, 13479 |

**Proposition.** We have $|D|=434$ and for every $N\ge1$,

$$
\#\{0\le t<N : (a_t\bmod 1024)\notin D\}\le146m+1110.
$$

Consequently, if the two lowest columns are jointly free only finitely often, all sufficiently late values lie in $D$ modulo 1024. The upper Banach density of the **range** is then at most $434/1024=217/512$, since any interval of length $L$ contains at most $434L/1024+O(1)$ allowed integers. Infinitely many hits of even one excluded residue would prove H1 at width two. Membership in $D$ does not imply occurrence.

## Proof by local implications

Let $V,U,X,Y,Z,W$ be successive rows of zero positions with $X$ at turn $t$. If $M\subseteq X$, then $V,Z$ avoid $N_1(M)$ and $U,Y$ avoid $N_2(M)$. Thus a set $S$ is free

- at $X$ if $N_1(S)\subseteq N_1(M)$ and $N_2(S)\subseteq N_2(M)$,
- at $W$ if $N_1(S)\subseteq N_2(M)$ and $N_2(S)\subseteq N_1(M)$.

The following table follows by these inclusions. For example $N_1(01)=012$, $N_2(01)=23$, $N_1(45)=3456$ and $N_2(45)=2367$.

| Subset $M$ of the actual zeros of $X$ | Free set $S$ | Turn |
| --- | --- | --- |
| 01 or 124 | 01 | $X$ |
| 023 or 234 | 01 | $W$ |
| 45, 02568 or 13479 | 45 | $X$ |
| 1467, 2358 or 1278 | 45 | $W$ |

The eleventh case is $2378\subseteq X$. If 023 is not free at $X$, column 0 is blocked. Its source 1 in $V$ is excluded by $2\in X$, so $2\in U$. If 45 is not free at $W$, all its sources in $Z$ are excluded, and the only possible source in $Y$ is 3. But $2\in U$ and $3\in Y$ would be a knight move apart. Thus either 023 is free at $X$ or 45 is free at $W$.

## Counting the exceptional turns

If 45 is free at $X$ and the word has length at least eight, delete the bit immediately below the leading one, keeping all lower coordinates in place. Set bits 4 and 5 to zero and bits 0, 1 and 2 to one. Keep bit 3 unchanged. This gives a smaller legal word already used at a turn $s<t$. Its zeros at 4 and 5 exclude zeros at 2 and 3 one turn later. Its ones at 0, 1 and 2 then ensure that 01 is free at $s+2$. The deleted bit and the five overwritten bits give at most 64 original values per image. All sequence values are distinct. There are at most 128 shorter values, so

$$
f_N(45)\le64(m+2)+128 .
$$

If 023 is free, shorten a word of length at least six in the same way, setting bits 0, 2 and 3 to zero and leaving bit 1 unchanged. This gives an earlier row containing 023. The table now gives 01 free three turns after that earlier row. The multiplicity is at most 16 and there are at most 32 shorter values, so

$$
f_N(023)\le16(m+3)+32 .
$$

For the 512 values shorter than ten bits, padding may produce spurious zero positions. Charge them separately. For the other values the table and the eleventh case bound the number of excluded residues, counted with multiplicity along the sequence, by

$$
512+(2m+3)+(2f_N(45)+3)+f_N(023)\le146m+1110 .
$$

Here each shift by three can use at most three turns past the end of the prefix. This proves the claimed finite bound.

## Counting the allowed residues by hand

On columns 0 through 5, avoiding 01 and 45 leaves $3\cdot3\cdot4=36$ masks. The forbidden subsets 023, 124 and 234 remove respectively 3, 2 and 3 masks. Add back their two overlaps 0234 and 1234. This leaves 30 low masks. The other six constraints affect only nine of these. In the table the first column specifies **exactly** the low zeros. High zero sets may be any subset of $\{6,7,8,9\}$ avoiding the listed conditions.

| Exact low masks | Forbidden high subsets | Completions per mask |
| --- | --- | ---: |
| 12, 23, 123, 125 | 78 | 12 |
| 14 | 67 | 12 |
| 025 | 68 | 12 |
| 134 | 67 or 79 | 10 |
| 235, 1235 | 8 | 8 |
| Other 21 allowed masks | None | 16 |

Consequently $|D|=21\cdot16+6\cdot12+10+2\cdot8=434$. Complementing each mask in ten bits gives the actual residue.

[Short checker](residues.py) · [All 1,024 residues](residues.csv) · [Other results and scope](README.md)

Kirill Romashov initiated and directed the project. OpenAI’s ChatGPT developed the arguments, code and exposition. The finite check is optional. This note has not been externally refereed.
