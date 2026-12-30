---
title: "A proposed power gain for the binary knight"
subtitle: "Good layers, logarithmic density and the cost of two edits"
author: "Kirill Romashov project · Developed with OpenAI’s ChatGPT"
date: "30 December 2026 · Proof proposal for independent review"
---

**Status.** The claim below has no recurrence assumption. Its proof is under review. We give the implications in full, record the key estimates in the proposed argument, and identify two outstanding verification tasks. This note accompanies the detailed technical paper, whose formula numbers are used throughout. The result is neither a proof of the permutation conjecture nor a formal proof in Lean.

# The proposed gain

In [Shannon's A397519](https://oeis.org/A397519) each row is the least unused nonnegative integer for which no displayed zero attacks an earlier zero by a knight move. Digits are right aligned. Use the single digit for zero. Let $R_N$ be the set of the first $N$ rows, $R$ their union, $D(X)=|R\cap[0,X)|$, and $L=\log_2N$. Write
$$
 C_{N,j}=2^{-\lfloor j/2\rfloor}|R_N\cap[2^j,2^{j+1})|.
$$
The [26 December paper](https://github.com/rkvrkvrkv/a397519-binary-knight/tree/main/notes/2026-12-26/greedy) proposed an unbounded gain of order $(\log\log X)^\sigma$ along a sequence. The later R2 analysis proposed the exponent $1/2$ on the iterated logarithm. R3 passes through factors $\log\log X$, $(\log X)^\gamma$, $\sqrt{\log X}/(\log\log X)^6$, $\sqrt{\log X}$ and $\log X$. A single exceptional site can encode a choice among $O(L)$ possibilities. The power claim needs exponentially many choices.

**Block claim (65), proposed Theorem 20.** There exist absolute $c,\delta,\zeta>0$ such that for every sufficiently large $N$ some $\lfloor\zeta L\rfloor$ consecutive integers in $[cL,(2-\delta)L]$ all satisfy $C_{N,j}\ge 2^{\zeta L}$. The location may depend on $N$.

**Consequence of (65).** For each fixed $0<\epsilon<\zeta/(2-\delta)$, the set $E_\epsilon=\{X\ge1:D(X)\ge X^{1/2+\epsilon}\}$ satisfies
$$
 \liminf_{T\to\infty}\frac{1}{\ln T}\int_1^T
 {\bf1}_{E_\epsilon}(X)\frac{dX}{X}\ \ge\ \frac{\zeta}{2-\delta}.
$$
In particular (66) holds at arbitrarily large $X$ with the same $\epsilon$. No explicit numerical $\epsilon$ has been certified.

**Proof.** Throughout $[2^{j+1},2^{j+2}]$ a good layer gives
$\log_2 D(X)-\tfrac12\log_2 X\ge \zeta L-3/2$.
This exceeds $\epsilon\log_2 X$ eventually. Given large $T$, take $N=\lfloor 2^{(\log_2 T-2)/(2-\delta)}\rfloor$. The corresponding intervals lie below $T$ and are disjoint up to endpoints. Each has binary logarithmic length one. Divide their total length by $\log_2 T$ and take a lower limit. $\square$

The logarithmic-density deduction is new in this audit. It depends on all of (65). Neither a bound at every large $X$ nor positive natural density of $R$ follows by this argument.

# Proof strategy and entry assumptions

**A common cap.** Fix $c,\delta$ first. Failure of (65) gives increasing bad horizons with $\zeta_m=1/m$ and $\zeta_m L_m\to\infty$. Each $i$ in $[2cL,(2-3\delta/2)L]$ ends a short block containing a smaller or equal layer $i'$ below threshold. Put $h=i-i'$. If $h>0$, project $v$ to $2^{i'}+(v\bmod2^{i'})$. The zero set can only shrink. The value is smaller and must have been chosen earlier. The quotient has $2^h$ possibilities, giving
$$
 C_{N,i}\le 2^{\lceil h/2\rceil} C_{N,i'}.
$$
For $h=0$ use identity. This proves $\log^+ C_{N,i}=o(L)$ uniformly, the cap (67). The $O(L)$ layers up to $j+105$ thus contribute at most $2^{j/2+o(L)}$ when $4cL<j\le J=\lfloor(2-2\delta)L\rfloor$, using trivial counts below $2cL$.

**Proposed entrance to (74).** A marker is a free pair at positions $x,x+2$. Type I uses a bounded-radius mixed cover with a linear number of parity switches. Type II uses a fixed parity on each of $o(L)$ pieces, bounded gaps apart from negligible losses, and linearly many free sites of the other parity. A positive fraction means an absolute lower bound along the chosen sequence, possibly very small. A physical row is counted once even when many lists work.

The mixed preparation of 19 without landmarks should leave at least $N^{1-\eta/2}$ inputs at $J$. The history estimate ThreePower supplies linearly many disjoint exact 0110 patterns outside $O(N^{1-\eta_2})$ exceptions. Preparation losses must be chosen strictly smaller than both power margins before subtraction. If switches are sublinear, cut there. Every surviving 0110 then provides a site of the other parity. Otherwise use I.

Choose $1/2<r<1/(2-2\delta)$ and $\eta=(1-r(2-2\delta))/2$. Maximizing the upper rate minus $ri/L$ gives $\Lambda\ge3\eta/2$. For a near-maximizer with width $j$ and size $Q$, the competing exponent at $2cL\le i\le j$ is at most the upper limit of
$$
 (\log_2 Q-r(j-i))/L+\kappa. \qquad (75)
$$
This exclusion applies only to actual inputs with the required lower lists. The chain that establishes admission to the initial class is the first major point for review.

# From relative tests to rates

**Two real successors.** Edit and shorten a legal row to an earlier one, keeping prescribed free sites. Use the actual rows after that earlier occurrence. Denote the two new free sets by $G,Z$. In II, sparse isolated wrong sites $A$ survive in $Z$. If $V$ records the new competing sites, at most $2|A|+2|V|+o(L)$ proper sites are lost in the relevant count. When the ratio is small but $V$ is linear, repeat an erasure on the actual next row with $s=\lfloor m_1/2^{100}\rfloor$ choices from $m_1$ separated candidates. If every attempt fails the ratio test, disjoint outputs with prescribed wrong part yield
$$
 C_{N,j}\ge {m_1\choose s}2^{-66s-o(L)}
 \ge 2^{34s-o(L)},
$$
contradicting (67). Take the union of stopped attempts and pay their inverse codes **before** choosing a successful edit. Median selection separately for each attempted subset would lose too much.

**Correction to (47).** In an empty poor block the nearest exterior start on either side need only be kept when its radius ball intersects the block. Indeed starts $-300,11$ around $[0,10)$ can have covering radius 160 while the first is too far for a claimed local bound. Dropping it leaves the block covered. In one colour first add usable clean starts compatible with mandatory sites. Keep extreme starts in poor and special blocks and their neighbours, protecting the original compatible choices near obligations. This makes the gap comparison apply to the augmented list. Clear the opposite colour throughout $[x-3,x+5]$ at edited markers.

**A finite selection rule.** Fix the scale $g$ and tree of depth $T+1200$, $T=\lfloor g^{1/4}\rfloor$. Process nodes in causal order with deterministic ties. For each root record the normalized size $|V|/L$ at this node, zero for an absent node. Along a subsequence a median converges. If the limit is zero keep the lower half, otherwise keep the upper half. This costs at most one bit per node. The total is $O_g(1)=o(L)$ and all positive lower bounds have a positive minimum on the finite tree. This alternative uses a strict rate gap, without requiring the specific retained fraction in the original selection. A slowly decreasing threshold $1/m(L)$ can be chosen by diagonalization over fixed $m$ when there is such a gap. A fixed small multiple of $L$ must still be paid for.

**Why (50) can be used.** The erasure test compares with the full auxiliary family at fixed outside data. Closing under deletion of tested zeroes makes every conditional probability of a zero at most $1/2$ by injection. A selected subfamily alone need not obey that bound. The insertion test chooses disjoint windows and recovers the original bits at the changed copies. For $M\asymp l/g$ blocks in width $l$ and $b=\lceil Mg^{-1/4}\rceil$ failures, the saving is at least $c_7 Mg^{1/2}$ bits, from $bg^{3/4}$. Against this pay
$$
 O(T(M\log g+P+\log^2 L))+O_{G_0}(h(32\alpha)L)+o(L),
$$
where $P$ counts known lower pins and $h(u)=O(u\log(2/u))$. The grid is sparse enough that $TP$ fits. First fix $g$ large. Take roots of rate $s_g-\xi$ close enough to the full supremum, then $\alpha$ small. Auxiliary outputs that still carry the positive witness have rate at most $s_g+\tau$ eventually. Choose $\xi+\tau$ below the net saving divided by $L$. This is the necessary comparison between cardinalities and upper rates. Uniform retention through all auxiliary operations is the second point for review.

Let $E$ bound the stopping rate. If the coarse stopping term already suffices, use it. Otherwise discard the exponentially smaller bad set. The emergence argument and successive preferred steps of the technical paper give an aggregate $O(MTg^{-\delta_1})$ poor blocks on one path. Concavity applied to $\log {M\choose b}+O(b\log g)$ at each step gives, with $g_-=g-2\lfloor T/100\rfloor$,
$$
 s_g\le\max\left\{s_{g_-}+O((MTg^{-\delta_1/2}+TP)/L),
                  E+O(T(M\log g+P)/L)\right\}. \quad(72)
$$
Ratios denote upper limits. Only now let the rate tolerance vanish. The sum of $T$ over a dyadic range of scales $[G,2G)$ is $O(G)$, while stopping occurs at most once. This yields the summable main loss in (73).

# Two shortenings and the remaining questions

Choose a terminal scale and a bound on the number of terminal moves first. Bound their cost by $C_*D$, then choose the upper width $D=\lceil\sigma j\rceil$ with $C_*D<\min(j/4,\eta L/10)$. Next take $g_1$ large and $g_0$ much larger than $g_1/\sigma$. Choose $c$ small using the whole-width cap last. Apply (73) on the full width and again on the upper band with a lower grid of cost $O(g_1j/g_0)$. Orientations and negligible exceptional sets cost $o(L)$ bits. A linear lower wrong set or a linear number of lower switches would contradict (75) while the lower list is present.

Let $b$ be the accumulated loss, $n=j-D$, $d'=\lceil A_1(b+D+j/g_0+\kappa L)\rceil$ and $i=j-d'$. For each distinct old wrong mask below $n$, at least $2^{n/2-o(L)}$ words with exactly that mask are available by varying proper bits. The families are disjoint after fixing orientations. By (67) there are at most $2^{D/2+o(L)}$ masks. Recording the whole wrong part literally would lose this saving.

On $[i,n)$ prohibit two omissions at **physical distance four**, using paths modulo four. With $\varphi=(1+\sqrt5)/2$, the independent-set count on a path of $a$ sites is at least $\varphi^a$. Keep at least four columns of margin at exposed ends. The fillings save $(d'-D)\log_2\varphi/2-o(L)$ bits against the old proper-bit cost $(d'-D)/2+o(L)$. Divide the number of input-filling pairs by the maximum inverse multiplicity. For a fixed input the edited row identifies the filling.

Use (75) on the first successor. The second successor gives the lower freedom needed in (69). Separately shorten the **actual first successor**, retaining the shifted grid, and apply (75) again. The old wrong sites of this intermediate row now cost $o(L)$. Writing $\theta=(1-\log_2\varphi)/2$, the required inequality in (76) is
$$
 b+2\theta d'+O(D+j/g_0)+\kappa L+o(L)<rd'.
$$
It has a strict margin for sufficiently large fixed $A_1$, since $\varphi^3>4$ gives $2\theta<1/3<r$. The bounded number of moves keeps $i$ in range. The terminal tests then contradict (67) on the proposed argument.

**Review requested.** Check the hypotheses of Islands, FairEdge, affinity and ThreePower at the selected past shifts, particularly $-2$, before (74). Check also that every auxiliary family needed by (50) and every stopped attempt in (70) has the claimed recoverable data. The local corrections and cost arithmetic survive internal review. A complete independent verification of the full chain is outstanding. See the accompanying dependency map, test sources and references. No release of those checks constitutes a kernel proof of (65).

Kirill Romashov initiated and directed the project. OpenAI’s ChatGPT developed the mathematics, software, text and internal review. This is an unrefereed working paper.

