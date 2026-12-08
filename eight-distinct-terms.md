# Arbitrarily long intervals from eight distinct terms of A397519

Kirill Romashov · 8 December 2026 · Research note for independent review

Let $R$ be the range of Shannon’s greedy binary knight. Write $S_h$ for the sums of exactly $h$ pairwise distinct elements of $R$. For every $k\ge 1$ set $L=2^k$. We prove

$$
\{506L-5,506L-3,\ldots,508L-7\}\subseteq S_7,\qquad
[506L-5,508L-6]\cap\mathbb Z\subseteq S_8.
$$

The second interval contains $2L$ consecutive integers. For six terms we give a lower bound for the number of representable integers on each dyadic scale and a finite certificate covering every integer from 15 through 4,032,034,699,648. Arbitrarily long consecutive intervals in $S_6$ remain an open question. [Russian version (PDF)](A397519-six-sums-attempt.pdf)

## Extracting attained words from two rows

The sequence starts with 0. Each new row is the shortest binary expansion of the least unused nonnegative integer for which no two zero cells lie a knight’s move apart. Rows are aligned at the units bit, which is column 0. Leading padding has no cells. Across one row the knight moves two columns, and across two rows it moves one column. [Shannon’s sequence](https://oeis.org/A397519)

Write $M_w=2^w-1$ for $w\ge 1$. Every $M_w$ occurs. Its binary word has no zeros, so it is always admissible. As long as it remains unused, the greedy rule must choose it or one of finitely many smaller integers. The values in different rows are distinct.

Fix a threshold $T$. Choose a late time $t$ with $a(t)=M_m$ and $a(t-1),a(t+1)>T$. Such a time exists since infinitely many all-ones words occur and there are only finitely many rows of value at most $T$. Let $P$ be the actual zero positions of $a(t-1)$. The free positions for a zero at time $t+1$ are exactly

$$
F=\{j\ge0 : j-1\notin P\ \text{and}\ j+1\notin P\}.
$$

Indeed, row $t$ contains no zeros, and row $t-1$ can attack a column precisely from an adjacent column. Negative column numbers are outside the board.

If $M_w\le T$ and $0\le d<2^{w-1}$, the word $M_w-d$ has length $w$ and its actual zeros are the set bits of $d$. If these bits all belong to $P$, the word was admissible at time $t-1$. If they all belong to $F$, it was admissible at time $t+1$. In either case the word is smaller than the value chosen at that time, so it must have already appeared. Assigning different lengths $w$ to different summands makes their values distinct even when their deficits $d$ are equal.

## Seven terms cover a progression and eight fill the gaps

Take $T=M_{k+8}$ in the preceding construction. For each integer $0\le z<L$, assign each set bit $j$ of $z$ to one of three initially zero masks $u,v,w$.

| Condition, tested in order | Bit to set | Contribution to $2z$ |
| --- | --- | --- |
| $j\in F$ | Bit $j$ of $u$ | $2\cdot 2^j$ |
| $j\notin F$ and $j-1\in P$ | Bit $j-1$ of $v$ | $4\cdot 2^{j-1}$ |
| All other cases | Bit $j+1$ of $w$ | $2^{j+1}$ |

The last case has $j+1\in P$ by the definition of $F$. Thus $2z=2u+4v+w$, with the set bits of $u$ in $F$ and those of $v,w$ in $P$. The highest possible set bit in any mask is $k$. Use the seven deficits $u,u,v,v,v,v,w$ at the seven different word lengths $k+2,\ldots,k+8$. Each resulting word belongs to $R$ by the two-row argument. Their sum is

$$
\sum_{i=k+2}^{k+8} M_i-2z=508L-7-2z.
$$

As $z$ runs from 0 to $L-1$ this gives every odd integer from $506L-5$ through $508L-7$. Each of the seven words exceeds 1. Both 0 and 1 belong to $R$, so appending 0 or 1 as an eighth distinct summand gives every integer from $506L-5$ through $508L-6$.

## How much six terms cover on each scale

Let $I_k=[125L-5,126L-6]$ and $\alpha=\log_{16}13$. We claim

$$
\lvert S_6\cap I_k\rvert\ \ge\ \tfrac12\,13^{k/4}=\tfrac12 L^\alpha.
$$

Take $T=M_{k+6}$. Assign four deficits to $P$ and two to $F$, allowing only bits $0,\ldots,k-1$. Use word lengths $k+1,\ldots,k+6$. The six all-ones words sum to $126L-6$. At bit $j$ each deficit may include or omit the weight $2^j$ independently, giving $4\,\mathbf{1}_P(j)+2\,\mathbf{1}_F(j)$ copies of that weight. It suffices to count distinct total deficits in $[0,L-1]$.

Read the indicator of $P$ from the least significant bit upward. For a lower bound set its boundary bit at position $k$ to 1. This can only remove an available position from $F$ in the window. After any initial run of zeros, partition the remaining bits into blocks of $u\ge 1$ ones followed by $v$ zeros. Only the last block may have $v=0$. In a block with radix $B=2^{u+v}$, measured in units of its lowest weight, all digits $0,\ldots,D-1$ can be formed with the following $D$.

| Block | $D$ |
| --- | --- |
| $v=0$ or $v=1$ | $B$ |
| $u=1$ and $v\ge 2$ | $B-1$ |
| $u\ge 2$ and $v\ge 2$ | $B-3$ |

To see this, four copies of each of the $u$ lowest weights cover $[0,4(2^u-1)]$. This already supplies the entire digit range when $v\le 1$. For $v\ge 2$, the first and last zeros of the block have no available copies. Each internal zero supplies two copies of its weight, starting at $2^{u+1}$ if there is an internal zero. If $u=1$, the isolated one also lies in $F$, giving six copies of the unit weight. Starting from the interval produced by the ones, each successive internal weight is at most the current upper endpoint plus one. Its copies therefore extend the interval without a gap. Summing the weights gives endpoint $B-2$ for $u=1$ and $B-4$ for $u\ge 2$.

Each complete block satisfies $D\ge B^\alpha$. For $B-1$ the smallest radix to check is 8, where $7^4\ge13^3$. For $B-3$ the smallest is 16, where $13=16^\alpha$. Under doubling the radix, $2B-c\ge 2(B-c)$ and $\alpha<1$. An initial run of $v\ge 1$ zeros gives two copies of each weight except the last, hence $2^v-1\ge \tfrac12(2^v)^\alpha$ digit choices. If there is no initial zero run, the factor is 1. Choosing ordinary digits independently in each block produces distinct deficits below $L$, by uniqueness of the mixed-radix expansion. Multiplying the lower bounds and subtracting the deficits from $126L-6$ proves the claim.

A local obstruction explains the gap in the six-term argument. If the preceding zero positions have pattern $0,3,6,\ldots$ through the window and its boundary, then the free positions in the window have the same pattern. Each available deficit has only octal digits 0 and 1. Adding six deficits gives digits 0 through 6 with no carry, so an octal digit 7 is unavailable. This example concerns the local construction. It leaves open which windows the full greedy trajectory must visit.

## A certificate for a consecutive interval of six-term sums

The original archive records indices for 97,137 distinct values when the base interval, the value table and all shift lists are combined. These values include $[0,b]$ for $b=74{,}799$. For $1\le h\le6$, distinct $h$-term sums from this base fill $[\ell_h,U_h]$ where

$$
\ell_h=h(h-1)/2,\qquad U_h=hb-\ell_h.
$$

Indeed, for $n-\ell_h=hq+r$ with $0\le r<h$, take $q,q+1,\ldots,q+h-1$ and increase the last $r$ entries by one. Take $\ell_0=U_0=0$.

Process each further value $x>b$ in increasing order. For $h=6,5,\ldots,1$, adjoining $x$ to the previous $(h-1)$-term representations gives $[x+\ell_{h-1},x+U_{h-1}]$. If this interval starts at most one past $U_h$, extend $U_h$ to the larger right endpoint. Descending order ensures the preceding representation has not used $x$. Storing which value caused each extension reconstructs a representation for any target in the certified interval.

| Data used | Right endpoint of the interval beginning at 15 |
| --- | ---: |
| Original certificate for six distinct observed terms | 2,135,281,085,414 |
| All recorded values combined by the interval update | 2,932,385,358,958 |
| Recorded values and the guaranteed $2^{40}-1,\ 2^{41}-1$ | 4,032,034,699,648 |

The last two all-ones words belong to $R$ by greedy minimality. The extended certificate uses that proof of occurrence. Their sequence indices are not needed. The lower endpoint is sharp since $0+1+2+3+4+5=15$.

## A sufficient condition for the six-term question

It suffices to find, for unbounded $k$, an attained $x\ge 2^{k+6}$ satisfying

$$
6\big[(2^j-1)-(x\bmod 2^j)\big]\ge 2^j-1 \quad (1\le j\le k).
$$

At the step where $x$ was chosen, every word of the six lengths $k+1,\ldots,k+6$ obtained by placing zeros on a subset of its low zero positions was admissible and smaller. Each therefore belongs to $R$. Across six such words every zero bit of $x$ at position $i<k$ supplies six copies of $2^i$. For each $j$ the left-hand side is the total weight below bit $j$. For any available weight $2^i$ with $i>0$, the smaller weights have total at least $2^i-1$, so adding copies of this weight extends their covered initial interval without a gap. The inequality for $j=k$ gives total at least $2^k-1$. Subtracting these deficits from $126L-6$ fills $I_k$.

For $k=28$, the independently generated prefix gives $a(20{,}135{,}602)=21{,}385{,}357{,}994$ with zero-based indexing. This row meets all 28 inequalities and certifies the 268,435,456 consecutive targets from 33,554,431,995 through 33,822,867,450. Existence of suitable rows for unbounded $k$ is unproved.

## Verification

Place the Python verifier and the original ZIP side by side. Run with Python 3.10 or later using the standard library. The optional target requests an explicit representation. [Verifier](A397519-six-sums-check.py) · [Data archive](A397519-verification.zip)

    python3 A397519-six-sums-check.py A397519-verification.zip 4032034699648

The verifier checks the archive hash, both new endpoints, finite tests of the interval update, and the six- and seven-mask claims on 2,044 boundary patterns for $1\le k\le9$. It checks the single-row criterion by exhaustive enumeration through eight bits. The arguments above supply the proofs for arbitrary $k$.

To verify a recorded index directly, the C++ generator in the archive can produce a raw prefix. To reach the example on this page, generate at least 20,135,603 terms. Supply one file or consecutive segments beginning at index zero, for example

    python3 A397519-six-sums-check.py A397519-verification.zip --witness-segments prefix.bin

A separate prefix of 21,883,571 terms reproduced the example and all 77,472 archived value/index pairs within that prefix. Remaining indices come from the earlier 200-million-term computation. The archive documents how to reproduce that run.

Kirill Romashov initiated and directed the project. An OpenAI assistant developed the arguments, code and exposition. [Earlier note on octal rigidity](A397519-octal-rigidity.pdf)
