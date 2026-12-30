---
title: "Uniform bounds for the binary knight"
subtitle: "A sharp count for one parity and a law for bounded weights"
author: "Kirill Romashov project · Developed with OpenAI’s ChatGPT"
date: "30 December 2026 · Research note"
---

**Abstract.** We count the part of the range of OEIS A397519 guaranteed by the earlier one-parity theorem. The exact lower limit after normalization by $\sqrt X$ for that subfamily is $\sqrt{363/20}$. Independently, the number of attained words per layer with bounded binary weight is eventually a polynomial. Both statements are independent of the proposed power gain. The permutation problem remains open.

# The rule and earlier reductions

Write $X_t$ for the positions of zero bits in the shortest binary expansion of $a_t$, counting from the right, with $X_0=\{0\}$ for zero. Let $N_s(S)$ consist of nonnegative positions at distance exactly $s$ from a member of $S$. With the two missing initial rows empty, put
$$
 F_t=\mathbb N_0\setminus (N_1(X_{t-2})\cup N_2(X_{t-1})).
$$
The rule takes the least unused nonnegative integer whose zero set is contained in $F_t$. All-ones words guarantee continuation. Write $R$ for the range and $D(X)=|R\cap[0,X)|$. The initial segment $0,1,2,3,6,4,7,15,5$ illustrates why a skipped number need not be omitted forever.

**Projection.** If $v$ occurs and $2^{k+1}\le v$, then $2^k+(v\bmod 2^k)$ occurs earlier. Its displayed zeroes are a subset of those of $v$, and it is smaller.

For completeness let $S_k$ consist of residues $h$ with $2^k+h\in R$, $0\le h<2^k$, and let $d_k=2^{-k}|S_k|$. Projection gives $d_{k+1}\le d_k$. For $2^{l-1}\le X<2^l$, $l>k$, compare the range on $[2^k,X)$ with all integers periodic modulo $2^k$ with residues in $S_k$. The latter set contains the former. It differs there by at most $2^l(d_k-d_l)$, since the low $l$-bit words in $S_l$ project into every intervening layer. Hence
$$
 |D(X)-Xd_k|\le 2^{k+1}+2^l(d_k-d_l).
$$
Take $l$ to infinity first, then $k$. The density $d=\lim D(X)/X$ exists and equals $\lim d_k$. It equals one precisely for a permutation. This reduction and the criterion via powers of two below have antecedents in the Lean4Human discussion cited at the end.

# Counting one-parity words

**Input.** The [one-parity theorem](https://github.com/rkvrkvrkv/a397519-binary-knight/blob/main/parity/one-parity.pdf) of the project gives $P\subset R$, where $P$ consists of words whose displayed zeroes all have the same parity of position. Include the empty zero set and the number zero.

**Proposition.** With $P(X)=|P\cap[0,X)|$,
$$
 D(X)\ge P(X)\ge\sqrt{363/20}\sqrt X-O(\log X),\qquad
 \liminf_{X\to\infty} P(X)/\sqrt X=\sqrt{363/20}.
$$
The equality concerns $P$ alone.

**Proof.** Each layer $[2^j,2^{j+1})$ contributes $2^{\lfloor j/2\rfloor}+2^{\lceil j/2\rceil}-1$, subtracting the all-ones word once. Summing gives $P(2^{2m+e})=(5+2e)2^m-2m-4-e$ for $e=0,1$.

Write $X=2^{2m+e}(1+t)$, $0\le t\le1$. In the top layer the two groups, in units of $2^m$, have sizes $1+e$ and $1$. The first group has free fractional weights $1/2,1/8,\ldots$, the second $1/4,1/16,\ldots$. The remaining bits equal one. Extend the digits infinitely with fair independent choices at free sites. Truncation decreases the value, so the resulting probabilities give lower bounds for the fractions already counted. The limiting fractional parts have laws
$$
 1/3+Z,\qquad 2/3+Z/2,\qquad Z=\sum_{i\ge1}2b_i4^{-i}
$$
for fair bits $b_i$. Coupling with $U=\sum b_i2^{-i}$ gives $Z\le U$ and $U$ is uniform. Thus $F(z)=\Pr(Z<z)\ge z$ on $[0,1]$. Conditioning on $b_1=0$ gives $F(z)\ge\min(4z,1)/2\ge 3z/2$ for $0\le z\le1/3$ and $F(z)\ge1/2$ for $z\ge1/3$.

Up to $O((m+1)2^{-m})$, a lower bound for $2^{-m}P(X)$ is $5+2e$ plus
$$
 \begin{cases}
 0&0\le t\le1/3,\\
 (1+e)3(t-1/3)/2&1/3\le t\le2/3,\\
 (1+e)/2+2(t-2/3)&2/3\le t\le1.
 \end{cases}
$$
Square the bound and divide by $(1+e)(1+t)$. Differentiation gives respective minima $75/4,363/20,363/20$ for even layers and $147/8,147/8,169/9$ for odd layers. With $e=0,t=2/3$ the first group tends to a half and the second to zero by the first-digit split and absence of atoms. Rounding $X$ to an integer changes the count by at most one. This proves sharpness. $\square$

# First release and eventual polynomiality

Let $I_k=[0,k)\cap\mathbb Z$, $b_k=\liminf_t|I_k\setminus F_t|$ and $r=\sup_k b_k$. Write $\omega$ for popcount and $T$ for first occurrence time, with missing times infinite. Fix integers $B\ge0,k\ge1$.

**First release (R3, Proposition 6).** The first time $t$ with $a_t\ge2^k$ and $|I_k\setminus F_t|\le B$ is
$$
 \min_{\substack{0\le h<2^k\\\omega(h)\le B}} T(2^k+h).
$$
Each finite time on the right qualifies. At any qualifying time make a layer-$k$ word with low ones exactly at the blocked sites. It is legal and at most $a_t$. A strict inequality at the first qualifying time would give an earlier qualifying time. The height constraint is essential even for $k=1$.

**Bounded weights (R3, Proposition 7).** We have
$$
 r+1=\liminf_{t\to\infty}\omega(a_t).
$$
If $B<r$, then eventually no layer-$k$ word of weight at most $B+1$ occurs. Otherwise their number eventually equals a polynomial in $k$ of degree $B-r$.

**Proof.** A recurrent set is one each of whose finite subsets is contained in $F_t$ arbitrarily late. All words with zeroes in such a set occur, since the terms tend to infinity and a smaller legal word must already have occurred. If $r$ is finite, choose increasing times witnessing at most $r$ holes on increasing widths and pass to a diagonal limit. The limit is a recurrent set with at most $r$ missing sites. Conversely a cofinite recurrent set with $h$ missing sites implies $r\le h$. This proves minimality. Putting ones precisely at those $r$ sites and at a high leading bit gives the upper bound on the lower limit. Infinitely many words of weight at most $B+1$ imply $b_k\le B$ for every $k$, giving the other direction. In particular $r=0$ is equivalent both to unbounded powers of two occurring and to completeness.

Consider all zero sets of omitted words. A finite set $H$ meets them all exactly when its complement is recurrent. Indeed, if it hits every omitted mask, all words with zeroes outside $H$ occur, including arbitrarily long left paddings by ones of any fixed finite configuration. The reverse implication follows from recurrence.

Start at $H=\varnothing$. Stop with success at a hitting set. Otherwise choose one omitted mask disjoint from $H$ and branch by adjoining each of its sites separately. Stop unsuccessful branches at size $B$, recording a disjoint witness there too. The tree is finite. Above all the recorded witness lengths a visited word must have a one in each witness mask, by minimality. A low support of size at most $B$ therefore follows some path to success. Conversely every support containing a successful leaf suffices. Remove redundant leaves. A required set $A$ contributes $\sum_{j=0}^{B-|A|}\binom{k-|A|}{j}$ words. Intersections use unions of the required sets. Only individual minimum-size leaves contribute to the leading term. The minimum size is $r$ when $r\le B$. This proves the claim without providing an effective stabilization threshold. $\square$

# Sources and scope

Scott R. Shannon, [OEIS A397519](https://oeis.org/A397519), 29 June 2026. See also the [Lean4Human discussion](https://github.com/lean4human/L4H-20261223-200449-516C-ShannonGreedyBinaryRowsAvoidingKnightMovesBetweenZeros/issues/2), especially @AlyciaBHZ on 23 December and @chronoai-shining on 24 December, and [Mo Hui's public preprint](https://github.com/mohui666/math/blob/main/preprints/en/A397519Knight.tex). The project’s earlier one-parity paper is dated 12 December. The new uniform coefficient is a count within its guaranteed family. The finite check in all_x.py verifies the rational minima and sample counts.

Kirill Romashov initiated and directed the project. OpenAI’s ChatGPT developed the arguments, code, text and internal review. This work has not been independently refereed. The statements above do not establish $r<\infty$ or $d>0$.

