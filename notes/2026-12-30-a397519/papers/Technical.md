---
title: "The binary knight"
subtitle: "Transport, recurrence and the cost of short neighbours"
author: "Kirill Romashov project · Mathematics and software developed with ChatGPT"
date: "30 December 2026 · R3 · Technical working paper"
toc: true
---

# Reader's guide

**Status.** This is an unrefereed proof proposal. The permutation problem, positive natural density and a uniform bound on the number of recurrently blocked sites are open. In particular (65) requires further review of the history estimates used to start (74) and of the uniform encoding of auxiliary outputs. Read the separate paper *A proposed power gain for the binary knight* for the audit, including the corrected interpretation of (50), (72) and (76). Assertions made in the course of the proposed proof are subject to these qualifications. The Lean modules check particular statements only.

The project was initiated and directed by Kirill Romashov. OpenAI's ChatGPT developed the arguments, code, exposition and internal review. The sequence is due to Scott R. Shannon. See the accompanying bibliography for related work and the public discussion of earlier reductions. No claim of priority is intended.

The numbering follows the research edition. This edition contains arguments 1, 3, 6–10 and 15–27, with 28 in a companion paper. Sections on the sizes of equivalence classes are outside this edition. The versions of 3 and 16 below concern blocked sites. The extra assumption in the last part of 27 is stated directly as a cofinite recurrence hypothesis. The sources referred to by H are earlier project notes, with paths specified in the dependency guide. Logarithms are binary throughout the counting arguments.

All logarithms in counts are to base two. Write $X_t$ for the positions of displayed zeroes in the shortest binary expansion of $a_t$, numbered from the right starting at zero. The number zero has one displayed zero. For $d=1,2$ let $N_d$ denote exact distance $d$ on the nonnegative half-line. Put $X_{-1}=X_{-2}=\varnothing$ and
$$
 F_t=\mathbb N_0\setminus (N_1(X_{t-2})\cup N_2(X_{t-1})).
$$
The rule of A397519 takes the least unused nonnegative integer with all its displayed zeroes in $F_t$. Let $\ell_t$ be its length, $I_k=[0,k)\cap\mathbb Z$, $R_N=\{a_t:t<N\}$, $R=\bigcup R_N$, and
$$
 D(X)=|R\cap[0,X)|,\qquad
 C_{N,j}=2^{-\lfloor j/2\rfloor}|R_N\cap[2^j,2^{j+1})|.
$$
A word of layer $j$ has a leading one at $j$ and an arbitrary zero mask in $I_j$.

The hereditary family $\mathcal K$ consists of sets every finite part of which lies in $F_t$ at arbitrarily late times. For the greedy sequence every such finite part is the exact mask of arbitrarily late words. Indeed pad on the left by ones, then use an even later free occasion with a larger value. Injectivity sends the values to infinity. Conversely every recurrent finite part is free arbitrarily late. For clarity write
$$
 b_k=\liminf_{t\to\infty}|I_k\setminus F_t|.
$$

Write $r=\sup_k b_k$. Bounded recurrent obstruction means $r<\infty$, equivalently the condition
$$
 \exists B\ \forall K\ \exists k\ge K\ \forall T\ \exists t\ge T:
       |I_k\setminus F_t|\le B. \tag{1}
$$
Write $D_H=\mathbb N_0\setminus H$. For fixed $B$ one can equivalently require every $k$, by restriction. Assume (1), choose increasing widths and times and pass to a coordinatewise convergent subsequence of the free sets. At most $B$ coordinates are absent in the limit. Conversely the presence of a cofinite mask with at most $B$ omissions in $\mathcal K$ gives (1). This proves equivalence to $r<\infty$ when $B$ may vary. Every sufficiently long word having ones on the omissions occurs, giving $d=\lim D(X)/X\ge 2^{-B}$ (see the companion paper on uniform bounds for the limit). For $B=0$ every word occurs. Full coverage also implies $B=0$ by padding. Negating (1) gives $b_k\to\infty$, a statement about **all** sufficiently late times at each selected width.

If a fixed value $w$ is omitted, its zero mask must be hit at every time after the last choice below $w$. In particular no larger word containing this mask occurs. Conversely, if a finite set is eventually always hit then some padding of that set is omitted. This weaker obstruction need only involve a single fixed finite set. The one-parity theorem forces the obstruction to involve both parities.

# The growth estimate

**Theorem 1 (textual proof, using the earlier lemmas identified below).** There exist absolute $c,\delta,\alpha>0$ such that, for every sufficiently large $N$,
$$
 \max_{c\log N\le j\le(2-\delta)\log N} C_{N,j}
       \ge \alpha\log\log N . \tag{2}
$$
Consequently for arbitrarily large $X$,
$$
 D(X)\gg \sqrt X\,\log\log X . \tag{3}
$$
Indeed take $X=2^{j+1}$ at a maximizing layer. Then $\log\log X=\log\log N+O(1)$ and the rounding of $j/2$ costs at most a factor two. No interpolation to all $X$ is asserted.

## Earlier inputs and uniformity

We cite the following arguments as lemmas. The accompanying R2 directory gives the post-December 26 additions. H refers to the December 26 sources. The precise sources matter here because a fixed-constant estimate applied with a growing parameter would not suffice.

1. H/h26/Profile §§1–2 and H/h26/Rate §2 give the width counters and absolute exponential cap. H/h26/Third §1, especially (31), gives the quantified approximate version, using the earlier all_three, Visible, WrongPoint and FrequentLevels estimates.
2. H/h26/Third §§2 and 6, together with work/counting/Restart §§2–4, give relative insertion and erasure tests and finite-depth emergence. We specify the extension of the admissible lists below.
3. For the initial protection of exceptional centres we use work/counting/Half §§3–5, H/h26/Third §3, and the large transfer (11) in H/h26/Profile §4 with its cost in Third. In particular use the activation argument audited in R2, round2/audit/Activation. We do not apply the terminal iteration of Half.
4. The entropy count of Profile §7 is rederived for our version. The other estimates of R2, including its final exponent, are not hypotheses of the argument.

Assume to the contrary that $C_{N,k}\le C=\alpha\log\log N$ throughout the range of (2) along an unbounded sequence of $N$. Choose $\alpha$ last. Let $P_p$ be parity $p$, called proper on the current input. The opposite parity is called wrong. An index with a free pair $M_x=\{x,x+2\}$ has a marker at $x$. A guard at $s$ requires all proper positions at distance at most 12 from $s$ to be free. For a width $i$ let $E_m(i)$ consist of sites $a<i$ free at some $t<N$ with $\ell_t\ge i+2$ at which all but at most $m$ sites of the other parity in $I_i$ are free. Let
$$
 S_i=\{0,i\}\cup E_{40}(i),\qquad K=2+\lceil 2^{41} C\rceil .
$$
Each such $a$ gives at least $2^{\lfloor i/2\rfloor-m}$ smaller words with exactly that one zero of its parity. They are disjoint for fixed orientation. Thus $|E_m(i)|\le 2^{m+1} C$, and $|S_i|\le K$.

Count once in $Q_i$ every $t<N$ of length at least $i+80$ satisfying either of these positive requirements.

* I. Two free markers have opposite parities, starts in $[0,i]$ and start separation at least seven.
* II. For some $p$ all centres of $S_i$ are guarded and there is a free wrong site $a<i$ at distance at least 15 from $S_i$.

Here and below intervals of columns are clipped at zero. Set $J=\lfloor(2-2\delta)\log N\rfloor$. The earlier input gives $Q_i\le 2^{Ai}$ for $2c\log N\le i\le J$ and $Q_J\ge N^{1-o(1)}$. To track uniformity, the auxiliary count of long indices having a proper marker within $R_0$ of every $S_i$ centre and at least $M$ wrong free sites in $I_i$ is at most
$$
 (i+2)^B(Q_i+2^{i/2}),\quad M,B\le 2^{O(R_0+\log(C+2))}.
$$
This is (31) of Third, for $10\le R_0=O(C)$ with starts allowed up to $i+R_0$. At $J$ take $R_0$ a sufficiently large multiple of $\log(C+2)$. The visible-window estimate supplies markers near all centres except on fewer than $N/4$ indices. Mixed orientations supply I using the endpoint markers. Otherwise the linear number of both parities of actual zeroes on at least $N/2$ indices supplied by all_three exceeds $M$. The loss $(J+2)^B$ is $N^{o(1)}$. The cap uses only $C\le\log i$, which holds for small enough $\alpha$. None of these uses the later smallness condition (30) of Third.

Fix $1/2<r<1/(2-2\delta)$ and $\eta=(1-r(2-2\delta))/2$. Maximize $Q_i2^{-ri}$ in this interval. At the maximizer $j$ we have, for sufficiently small absolute $c$ with $4Ac<\eta$,
$$
 j>4c\log N,\quad Q=Q_j\ge N^\eta 2^{rj},\quad
 Q_i\le Q\,2^{-r(j-i)}\quad (2c\log N\le i\le j). \tag{4}
$$
The number of indices of length at most $j+h$ for fixed $h$ is $O_h((1+C)2^{j/2})$ by summing the layer bound and using the trivial bound below $c\log N$. Such errors, even multiplied by $2^{o(j)}$, are negligible against $Q2^{-o(j)}$. Hence we can always keep lengths at least $j+102$ and discard indices crossing the ends of the time interval. No stationarity of the trajectory is used.

## The edit and the two outputs

Delete the bit immediately below the leading one, keeping lower coordinates fixed. Set zeroes only at free positions, or erase zeroes. The word is shorter, hence its actual time $u$ exists and is earlier by minimality. Write
$$
 U=X_{u-1},\quad X=X_u,\quad Y=X_{u+1},\quad
 G=F_{u+1},\quad Z=F_{u+2},\quad V=Y\cap P_p\cap I_j.
$$
This is the actual successor of the edited word. We never choose $Y$. We may later edit $Y$ by another application of minimality. Given an output time and the kind of output, $u$ is known. Unchanged bits of the original are recovered, with one extra bit to undo shortening.

Every isolated zero of $X$ survives in $Z$, since it excludes its distance-two neighbours from $Y$. If $M_x\subset X$, the three nonnegative children in $\{x-1,x+1,x+3\}$ belong to $G$ except for attacks by $N_2(X)$. Each potential distance-one attacker in $U$ is at distance two from at least one member of $M_x$. This proves both simultaneous assertions for the same $u$. In a proper run of two or more sites spaced by two, all its sites and the next proper site at either end are in $N_2(X)$. Hence the run excludes $V$ there. A guard excludes candidates within radius 14 and transmits a guard of the new parity if its children are clear. A single wrong zero $a$ at distance at least 15 from the centre cannot spoil the required children.

Throughout the proof a loss of $B'$ bits means a retained family of at least $Q2^{-B'}$ distinct indices. The sizes are counted after inversion of edits, never by counting formal paths as different actual indices.

## Preparing more than the endpoint guards

Set
$$
 v=\lceil A_3 C\rceil,\quad
 D_1=\lceil 2^{A_* C}\log(j+2)\rceil,\quad i_1=j-D_1,\quad
 D_2=\lceil A_6 C^2\rceil,\quad n=j-D_2.
$$
We arrange $D_2=o(D_1)$ and $D_1\le j^{1/4}$. The constants are chosen in the following order. Allow $\lfloor C\rfloor$ additional marker assignments in the estimates of the preparation. Choose $A_3$ for the relative tests, then $A_*$ for the large transfer, then $A_6$ to absorb all losses through protection. Only then choose a spacing constant $B_0$ much larger than $A_6$, $A_3$ and the drift constants. Choose $\alpha$ last. Thus the large spacing constant never enters the estimates used to choose $A_6$.

**Preparation claim.** At loss $O(C^2)$ we can get one of the following fixed configurations of free sites. In both of them all proper sites through $n+12$ are free.

* In I there is a wrong marker at $b\le j$ with $b-n\ge 2^{16}C$. There are proper markers below it, separated from it by at least 11 columns. The gaps from the full initial interval through these markers up to $b$ are all $O(C)$.
* In II we have guards at $S_n$ and $S_j$, a wrong site $n+14<a<j$ at distance at least 15 from both sets of centres, and proper markers across the band with gaps $O(C)$ up to the guard at $j$. The site $a$ is at distance at least three from all prescribed proper sites.

The gap requirement concerns prescribed sites. Additional free sites impose no constraints. Here is the proof, with the places where the argument changes from R2 spelled out.

### Relative tests and choice of orientation

First separate I and II at the threshold $Q2^{-C^{3/2}}$ for the total number of I indices. Use I if its count reaches the threshold, otherwise use II, retaining a fixed orientation in II. Losses up to the end of marker selection in II are $O(C\log C)$, so in that case we may discard *all* I outputs during selection. This asymmetry avoids paying for a late change of orientation. In I we may fix an arbitrary suitable pair at cost $O(\log j)$ bits. Its upper start can be assumed at least $j-\lceil C^{7/4}\rceil$, since smaller pairs are counted in $Q_{j-\lceil C^{7/4}\rceil}$. The rounding is immaterial. For fixed $\alpha$ the initial loss $O(\log j)$ is $o(C^{3/2})$.

We recall the relative test mechanism of Restart. A list $L$ specifies free markers, and in II the guards and existence of a compatible $a$ as above for $S_j$. Write $M(L)$ for the number of all long inputs realizing these **positive** requirements, without any requirement on their past. In I two distinguished opposite markers always qualify for $Q_j$. In II the guard and $a$ qualify. Thus $M(L)\le Q$. During a test batch, shorten, set all pins, and erase opposite zeroes at distances one and three from the pins, sparing the selected $a$. Clear neighbours of $a$. Take the first actual compatible $a$ if possible, otherwise the first free one. It is the first actual compatible one after this edit. In I both $G$ and $Z$ retain the distinguished pair, allowing a unit shift in $G$. In II use $Z$ and also $G$ if $V$ is nonempty. Each marker yields at least one pair in $G$, since $a$ can suppress only an outer child when the marker is compatible. A marker at zero is protected by the guard at zero in II. Any new candidate in $V$ is compatible with every retained pair by the distance-two exclusions. A $Z$ step keeps each pair unchanged. Each update and its inversion cost $O(C)$ bits, including the choices of shifts.

For one fixed window of length $v$ and a fixed list, the bound for failure of the local tests is
$$
 (M(L)+2^{j/2})2^{b_1(C+\log v)-c_0v}+2^{j/2+b_1(C+\log v)},\qquad c_0>0. \tag{5}
$$
This is (R) of Restart §2 with the same test family of bounded widths at most 3610. The insertion and erasure tests use disjoint copies of a pattern, omitting trials meeting the pins. They set the pins on the shortened word, so the resulting long word itself belongs to $L$. This is why $M(L)$ occurs in (5). The fraction of trials omitted is $O(C/v)$. The proof in Third §6 and Restart §2 first fixes small positive thresholds and an allowed error fraction for emergence and persistence through depth $K_0=1200$, then makes $A_3$ large. This accommodates the extra $\lfloor C\rfloor$ assignments without any smallness assumption on their spacing. Overlap between **different** test windows is permitted, since each application of the estimate uses one window. For II the site near a trial window can be recorded in $O(\log v)$ bits, and outside it the usual recovery of the first compatible site applies. In I the same proof initially allows the two fixed pins at arbitrary positions, since there is no mobile site to recover and all exclusions depend only on the count of pins.

For each batch consider all geometrically allowed displacements within $K_0$ steps, without adding assignments, including every list arising in its test tree. There are $2^{O(C)}$ possibilities. If any list has more than $2^C M(L)$ inputs, restart with the full class of that list. Otherwise a union bound after inversion of every path costs $2^{O(C)}$ in (5). The number of windows is $O(C)$, so fewer than half the roots are lost, for large $A_3$, by (4). On a good tree the local emergence and persistence lemma of Third §§2,6 gives a path serving a fraction at least $2^{-K_0}$ of outstanding windows, each with a positive constant times $v$ actual markers at its end. Indeed for each window such a path has probability at least $2^{-K_0}$ under equal choices of available branches. Average the number served. Record the served windows and one marker in each at cost $O(C+k'\log v)$ including inversion, where $k'$ is the current number outstanding. Pass to the full class of the resulting list.

There are $O(\log C)$ successful batches and $\sum k'=O(C)$, because the number outstanding falls geometrically. Restart gains more than $C$ bits and cannot lift mass above $Q$. Including the initial loss, the number of restarts is $O(\sqrt C+\log C)$ in I and $O(\log C)$ in II. This estimate holds at every partial stage, so the short errors in (5) remain negligible. Total drift during selection is $o(C)$. The loss is at most $C^{3/2}+o(C^{3/2})$ in I and $O(C\log C)$ in II.

In I first apply this procedure with the sole window $[0,v)$, moving both distinguished markers left in $G$, reflecting the lower one at zero. Reflection occurs only when the upper one is very far away. Use these same displacements for restarts. At the end choose a low marker in that window far from the two fixed markers. It has opposite parity to exactly one of them. The opposite one must be high, again discarding $Q_{j-\lceil C^{7/4}\rceil}$, which is negligible even after the initial loss. Fix the new pair, taking the low parity to be proper. Keep the low start near zero and the high one near $j$ in subsequent batches, moving toward the respective endpoints and reflecting there. This preliminary use of the relative bound avoids requiring $v=o(\log j)$ or $v\gg\log j$.

### Retaining the extra pairs

Use the usual windows for $S_n$, and in II also $S_{i_1}$. A centre below $3v+100$ can use the low pair or the guard at zero. For others take $[s-v-22,s-22)$. An opposite marker there together with a low marker would count in $Q_n$. Discard these outputs by (4). In II choose the marker away from a compatible $a$, which excludes only boundedly many starts.

Add windows of length $v$ in $(n,j)$ spaced by $w=\lceil B_0 C\rceil$, starting at $n+3w$ and stopping at least $3w$ short of $j$, or of the fixed high start in I. A final unused interval of length below $w$ causes no problem. There are at most $\lfloor C\rfloor$ such windows. In II an opposite marker in any one of these windows would give I at width $j$ and is discarded as above. In I, at the end of selection use the **first** opposite marker in this ordered list, or the original high marker if there is none. Forget everything above it and keep the earlier proper markers. During selection opposite assignments can be carried as well, since opposite new windows are separated from all lower assignments, each other and the old high marker by much more than the total drift. This detail does not require the test lemma for overlapping opposite pins. The two original distinguished markers are kept until this selection ends. The distance from the newly selected high marker to $n$ has the required reserve. It need no longer be within $O(C)$ of $j$.

### Protection and the full initial interval

We detail the transfer of Half §§3–5 to these lists. In I move the markers for $S_n$ toward their centres simultaneously, then expand to guards. One step costs $O(C)$ bits by the ordinary edit. In $G$ the proper orientation flips, and the high marker can move left. In II keep guarding $S_j$ and carry the approximate markers for $S_{i_1}$. The extra pairs are carried one surviving child at a time in $G$, unchanged in $Z$. Use at most a unit drift per step. Their positions need never be searched for again.

In II clear all wrong zeroes within radius 500 of $S_n$ except $a$ as part of the ordinary edit. At each split retain the larger input family, losing at most one bit in addition to inversion. If $|V|\ge19$, pass to $G$. For the next step choose the candidate for $a$ among at least 19 allowed sites. Each desired unit shift to a centre has at most one obstructing candidate. Weight it by $2^{|x_s-s|}$ for current start $x_s$. There is a candidate spoiling at most $1/19$ of the total weight. Unspoiled distances decrease by one, spoiled distances increase by at most one. For unreached targets the factor is at most $11/19$. A first unconstrained step is harmless. Already reached pairs can oscillate back, because the previous actual marker excluded the two sites which could obstruct a return (Third §3). As in Half the next candidate requirements are geometric, fixed before the edit that uses them. In $O(v+\log K)$ steps all centres are reached. Expand one centre at a time, avoiding at most two obstructing candidates at the ends. In 16 steps the guard is established and all new candidates are clear of radius 14. This takes $O(v+K)=O(C)$ ordinary steps.

At the first smaller output take $Z$, retaining all markers and $a$. In radius 490 of every $s\in S_n$ all missing proper sites belong to the same set
$$
 H_0=(N_1(\{a\})\cup N_2(V))\cap I_j,\qquad |H_0|\le38.
$$
Indeed the clearing removed every other wrong source there. At most $29\cdot39$ centres lie within 14 of $H_0\cup\{a\}$. Fix their identities, avoiding a charge for the actual coordinates of $H_0$. Each exceptional centre has a proper free pair in $[s,s+490]$ away from $a$, since removal of at most 40 sites from 245 consecutive sites of a parity cannot leave an independent set. All other centres are guarded. Use the large-output transfer (11) of Profile §4, first without a return requirement and then moving and expanding the exceptional markers successively. There are always at least 19 candidates. Waiting pairs may drift by one per step, so if $h$ steps have elapsed a further $490+h+32$ suffice for the next centre. Iteration a bounded number of times takes an absolute, possibly enormous, number of steps.

For precision about this use of (11), the assigned sets consist of guards, unions of pairs, and the compatible site from II. The extra pairs add $O(C)$ pins, satisfy the same separation from $a$, and are included when defining compatibility. We keep the $S_{i_1}$ assignments within $R_0=O(C)$ of their centres. With $L=D_1+M+10$, an input with more than $L$ wrong zeroes below $j$ has at least $M$ below $i_1$. The auxiliary count stated just before (4), applied at $i_1$, bounds their number by $Q2^{-rD_1/2}$ after choosing $A_*$ sufficiently large, by (4). Here $(i_1+2)^B$ costs at most $2^{rD_1/4}$, and the short error is absorbed by $N^\eta$. The additional factor $O(j)$ of (11) is harmless. The loss of each such transfer is $O(C^2+C\log(L+2))=O(C^2)$ by Third (37). Only boundedly many are needed. We have used $\log\log j=O(\log C)$, and $D_1\le j^{1/4}$ follows for small $\alpha$. Neither the number nor the cost of the transfers depends on $B_0$.

Thus protection costs at most $A_5 C^2$ bits with an absolute constant absorbing selection and the last edit below. Take $rA_6>10(A_5+1)$. Choose $B_0$ large enough for all the previously stated separations and drift. Now remove $Q_n$. The guards imply that every actual wrong site below $n$ lies within 14 of $S_n$. In II the compatible site, now clear of $S_n$, is therefore above $n+14$. Fix it at cost $O(\log(D_2+2))$.

Shorten and install the prescribed guards and markers, including the extra pairs, and the wrong site or high pair. Erase all other wrong zeroes within 14 of $S_n$, and clear interfering sites within one and three of assigned sites while preserving the assignments. This costs $O(C)$ bits of inversion. There are no wrong zeroes below $n$ in $X$. The transmitted guards in $G$ imply, after discarding $u+1$ counted in $Q_n$, that $V$ has no site below $n$. In $Z$ all proper sites through $n-3$ are therefore free, the edge guard fills through $n+12$, and all prescribed isolated sites survive. This proves the preparation claim.


## Simultaneous transport with a fixed lower endpoint

Unlike the final iteration of R2, keep $n$ fixed. Let $P$ denote the prescribed proper sites. Below and through $n+12$ it is the full proper parity. Above this level it consists of a union of runs of step two, each maximal run having at least two members. Include all the guards of $S_j,S_n$ in II. In I write $W$ for the wrong run from $b$ through $f$ with step two, $b+2\le f\le j+2$, and cap the proper sites at $b-11$. In II put $W=\{a\}$. Throughout transport $b$ is far enough above $n$ for both caps of the next step to exceed $n+12$.

**Transport lemma.** Suppose a family of loss $B'\ge1$ has fixed data as above. If $B'+D_2+K+1=o(j)$, one step costs at most
$$
 B''\le A_0(B'+D_2+K+1) \tag{6}
$$
in total loss from $Q$. The new proper parity is $1-p$. In I we may take $b'=b\pm1$ with $b'\le j$, and keep the wrong run through the last point of its new parity at or below $\min(f+1,j+2)$, provided at least two points remain. The proper prescription is $N_1(P)$ capped at $b'-11$. In II it is
$$
 P'=(N_1(P)\setminus\{a-2,a+2\})\cap[0,j+12]. \tag{7}
$$
There are at least 19 distinct candidates for the next wrong point on each surviving first output. Any geometric rule depending on $P'$ and those candidates may select one, after which we can fix it on a subfamily within (6).

**Proof.** Set $D=\lceil A_1(B'+D_2+K+1)\rceil$, $i=j-D$. Choose $A_1$ sufficiently large. All widths used in (4) are legal. In the first shortening set guards of $S_i$ and fill all proper sites in $[i-30,i+30]$ and $[n-30,n+12]$. In II also guard $S_n,S_j$ wherever not already prescribed. On the intervening strip allow choices on the proper sites with no two omissions at distance four. The two tracks modulo four independently admit $F_{l+2}\ge\varphi^l$ assignments on $l$ sites, where $\varphi=(1+\sqrt5)/2$. Forcing $O(K)$ additional ones of the zero mask costs at most that many bits by filling. Above $n+12$ through $j+25$ prescribe exactly the proper pattern. In $[0,j+25]$ set the wrong pattern to exactly $W$. Leave all other proper bits below the strip unchanged except for the specified guards. There are at least
$$
 2^{(D-D_2)\log\varphi/2-O(K+1)}
$$
different edited words per input. The old wrong mask in $I_j$ has at most $C2^{D_2+2}$ possibilities across the entire family. Indeed each such mask can be combined with every subset of the full proper prefix up to $n$ in a smaller word in layer $j$. These families are disjoint by their wrong mask. The edited proper positions cost at most $D/2+O(K+1)$ bits to restore, with constant extra cost for the high margin and shortening bit. Given an input the choices of the edited word are distinct. Hence loss in passing to distinct $u+1$ is at most
$$
 \theta D+O(D_2+K+1),\qquad \theta=(1-\log\varphi)/2<0.16. \tag{8}
$$

The guard at each $S_i$ centre passes to $G$, and $V$ avoids radius 14 there. Remove outputs with $u+1$ counted by $Q_i$. It follows that $V$ is empty below $i$. Every proper site from $i-20$ through $n+12$ has a proper zero of $X$ at distance two, using the full end strips. This excludes that site from both $U$ and $Y$, and also excludes the next proper site past the last filled one. In particular $G$ contains the new proper strip $[i-19,n+12]$. No wrong zero of $X$ hits the strip at distance two. In the band use the pair transmission rule for all installed runs. In I the cap keeps the opposite runs separated, and both ends of the wrong run transmit. In II the only possible spoiled children are $a\pm2$, giving (7). These losses do not spoil guards. Below the dense strip the whole initial segment of the *formal* $P'$ need not be free in $G$. We use there only the transmitted guards, and restore the free initial segment by the second edit.

In II $a$ survives in $Z$. If $|V|\le18$, there are at most $2+2|V|+2\le40$ missing sites of $P_p$ in $I_j$ in $Z$. The three terms cover neighbours of $a$, attacks from $V$, and attacks from $Y$ across the upper boundary. Discard short $u+2$ as usual. This would give $a\in E_{40}(j)$, forbidden by the guard separation. Thus $|V|\ge19$. Every candidate in $V$ lies above $n+14$ and is at distance at least 15 from $S_j,S_n$ by the guards and the empty lower strip. It cannot neighbour a prescribed child of an installed pair, because every proper site in or next to its parent run is in $N_2(X)$. Lower uninstalled sites pose no problem by the empty prefix. Choose a candidate by the specified rule and fix its value, losing $O(\log(D_2+2))$ bits. Notice that $P'$ was determined **before** choosing the new site.

For the second edit shorten the actual $Y$ at $u+1$. The available strip starts at $i-19$, so replace the initial full part by $[i-18,i+30]$. Set the transmitted guards and the new proper band, and set precisely the new wrong sites through $j+25$. The strip above $i$ again supplies the same entropy up to constants. The old wrong sites of $Y$ relative to the new orientation below $n$ are already absent. Thus inversion costs at most (8) again, without using full proper freedom below $i$. If $v'$ is the earlier index of the second edit, discard outputs counted by $Q_i$ at $v'+1$ and the short and boundary cases. Both rounds of discards fit since
$$
 B'+2\theta D+O(D_2+K+1)<rD-2
$$
for large $A_1$. The second successor's actual wrong sites are absent below $i$ by the transmitted $S_i$ guards and through $n+12$ by the dense strip. At $v'+2$ all proper sites through $n-3$ are now free. The filled upper end and every prescribed band site are isolated in the second edited word and hence survive. This proves (6).

For (7), a run of at least two members grows by one member before spoiling. A compatible $a$ cannot spoil interior children, and can spoil at most one end of any one run. The guard at $j$ prevents creation of a singleton by upper clipping. At the lower boundary the full prefix has ample length. The analogous cap in I moves inward by at most one, so even the last pair retains two sites. These observations verify the induction hypotheses on runs. $\square$

## The gap calculation

We treat II first. In the prescribed proper set let $l<r_0$ be the endpoints facing across a gap between consecutive runs. Put $d=r_0-l=2h$ and
$$
 w(h)=\begin{cases}0&h<4,\\2^{h-4}&h\ge4,\end{cases}
 \quad \Phi(P)=\sum w(h).
$$
Every member of $V$ lies in one of these gaps. For the upper tail use the guard at $j$ and for the lower tail the empty prefix. In a gap it can occupy only $l+4,l+6,\ldots,r_0-4$, by the distance-two exclusions. This gives
$$
 19\le |V|\le\sum(h-3)_+\le \Phi(P). \tag{9}
$$
The last inequality is the elementary bound $s+1\le 2^s$ for $s\ge0$. This capacity count does not assume that successive choices of $Y$ are independent.

Write $H_P(a)$ for the sum of the weights of gaps with $a=l+3$ or $a=r_0-3$. These are the only ways to obstruct the inward children by (7). A gap of physical size four vanishes. Size six becomes four or eight, the latter only if both inward children are obstructed by the midpoint. For size at least eight at most one side is obstructed, so the distance decreases by two or stays the same. No interior gap splits, since the incident runs stay nonempty and consecutive on their parity. At most one size-six gap has the chosen midpoint. Thus
$$
 2\Phi(P')\le\Phi(P)+H_P(a)+2. \tag{10}
$$
The additive term cannot be dropped. A gap from 0 to 6 with wrong site 3 illustrates the exceptional geometry after translation to an interior position with a pair on each side.

For any 19 distinct candidates on the **new** prescription $P'$, each gap is charged at most twice. Choose $a'$ minimizing $H_{P'}$ on these candidates. Then $19 H_{P'}(a')\le 2\Phi(P')$. By the transport lemma we may retain that choice for the next step. After the first uncontrolled step this gives
$$
 38\Phi_{s+1}\le21\Phi_s+38,\qquad
 \Phi_{s+t}\le 3+(2/3)^t\Phi_s . \tag{11}
$$
The first step itself increases the potential by at most one. Initially there are at most $O(D_2+1)$ gaps each of size $O(C)$, so $\log(2+\Phi_0)=O(C)$. After $O(C)$ steps (11) violates (9). The timing of this minimization matters. It would be invalid to choose the already used $a$ from its own successors.

In I let the high start alternate between its initial value $b_0$ and $b_0-1$. All interior gaps decrease by two until filled. The proper right edge advances by one unless capped by $b'-11$, while this cap returns every two steps. The initial distance to the cap is $O(C)$. Thus after an even $O(C)$ steps the full proper prefix reaches $b_0-11$. The wrong run still extends through at least $b_0+1$. Now move the high start left for $\lceil 2^{14}C\rceil+10$ steps, keeping the cap tight and all wrong sites up to at least $b_0-1$ of the current wrong parity. The reserve $b_0-n\ge 2^{16}C$ suffices. Use every second step, skipping the initial one. In the single layer $k=b_0$, fix the least wrong zero at the current start and choose all other zeroes independently from the proper prefix and the rest of the wrong run below $k$. Each family contains at least $2^{\lfloor k/2\rfloor-10}$ words. Distinct starts give disjoint families, all previously visited by minimality. More than $2^{12}C$ starts contradict the layer bound. We deliberately count at $b_0$ even when $j-b_0$ is large.

Finally the initial loss in (6) is $O(C^2)$ and each of $O(C)$ iterations multiplies $B'+D_2+K+1$ by at most a fixed constant. The largest value is at most $2^{A_7 C}$ for some fixed $A_7$. Since $\log j=\log\log N+O(1)$ we can choose $\alpha$ so small that this is at most $j^{1/4}$, as is $D_1$. This verifies the uniform smallness requirement in (6) at every intermediate stage, closes both contradictions and proves (2) subject only to the earlier lemmas. R2 paid an exponential in $O(C^2)$ at this point. It is the number of transfers, rather than the width of the band, which has changed.

## Consecutive large layers

**Corollary 1a (strengthened width selection).** Decreasing $\alpha$ if necessary, for every sufficiently large $N$ there are $\lfloor\alpha\log\log N\rfloor$ consecutive layer indices in the range of (2) at each of which $C_{N,k}\ge\alpha\log\log N$.

**Proof.** Call a width small if $C_{N,k}\le C$, where $C=\alpha\log\log N$. Suppose every interval of $\lfloor C\rfloor$ widths in the range contains a small width. We specify the modifications to the proof of Theorem 1 to avoid using a uniform layer cap where none is available.

First, the number of short words at any width $l$ in the working range $2c\log N\le l\le J+O(C+1)$ is bounded by $2^{l/2+O(C+\log(C+2))}$ through layer $l$. Indeed, given any intermediate layer $h\ge c\log N+\lceil C\rceil$, take a small $h'\in[h-\lceil C\rceil,h]$. Every visited word in layer $h$ has its low zero mask restricted to $I_{h'}$ visited in layer $h'$, by shortening to that layer and minimality when $h'<h$. Each restriction has at most $2^{h-h'}$ preimages. Sum the resulting geometric upper bound and use the trivial bound for smaller layers. This replaces the short-word estimates throughout. In (31) of Third the additional factor $2^{O(C+\log(C+2))}$ on the short error may be left separate. Its product with $(i+2)^B$ is negligible relative to $N^\eta$ at each use. In the relative tests it is absorbed by the second term with an enlarged absolute coefficient. The uniform upper bound for $Q_i$ in Rate §2 uses the cap only at $i$ (FrequentLevels and WrongPoint at $k=i$). Likewise the binomial bounds in the approximate counter and the large transfer use the tested layer itself (ShortStart §1 and Profile §4). The other widths in the short-word errors of Rate §2 have just been accounted for.

Choose a small $J'$ in $[J-\lceil C\rceil,J]$. Losing $O(C)$ columns preserves a linear supply of both parities at $J'$. Establish the starting lower bound there and maximize only among small widths up to $J'$. Thus (4) holds for small comparison widths. Choose each of $i_1,n$ at a small width within $\lceil C\rceil$ below its original value. These extra $O(C)$ shifts are negligible relative to $D_1,D_2$. In the initial high-marker discards choose a small width within $\lceil C\rceil$ below $j-\lceil C^{7/4}\rceil$. The high marker can now be that much farther from $j$, still $o(C^2)$ away. Each time (6) is applied choose a small $i$ in $[j-D-\lceil C\rceil,j-D]$ and use the actual $j-i$ in (8). This changes the loss bound only by $O(C)$, already covered by $K$. All the centres and guards used here are at small widths. The $Q_n$ and $Q_i$ exclusions, inversion of the old wrong part at $j$, and the 19-candidate argument therefore use valid caps.

Finally in I take a small counting layer $k\in[b_0-\lceil C\rceil,b_0]$. During the same downward sweep skip the first $\lceil C\rceil+2$ steps and take every second remaining start. They are below $k$ and the wrong run reaches through the last required site below $k$. More than $2^{12}C$ disjoint families remain. This is the last application of a layer cap. Both contradictions follow as before. $\square$

The corollary yields entire multiplicative intervals of cutoffs on which (3) holds, by taking the preceding completed layer of each cutoff. The position of this interval may still vary by order $\log N$ in layer index.

## What this argument still costs

The fixed-band paired transport on its own does not yield an exponent above one on the double logarithm. In a band with gaps of order $C$, even in the absence of spoiling the inward fronts move by only one column per step. Moreover the last disjoint-family count in I needs order $C$ starts with its present constant-size gap. An upper bound of the form (6) iterated that often only guarantees losses exponential in $C$. This identifies a limitation of the proof budget, not an upper bound on the true sequence.

# A history obstruction to a purely local proof

Here a sequence is called fair if every fixed number that is legal at arbitrarily late times eventually appears. Legal refers to the attack test alone. We give the following separation to clarify how much of minimality is needed.

**Theorem 3.** Given any finite prefix of the actual sequence and any $\epsilon>0$, there is an injective legal fair continuation such that

* its attained set has a natural density strictly between $1-\epsilon$ and 1,
* $b_k\to\infty$,
* at least one choice in each subsequent block of six is the exact least unused legal integer, and the values satisfy $a_t\le t^{2+\log\varphi+o(1)}$, with $2+\log\varphi<2.695$.

This construction is not a trajectory of the greedy rule. In particular it cannot refute any of the three questions about the true sequence.

## The allowed words

Choose well-separated groups of even columns, beyond the prefix,
$$
 G_i=\{b_i^*\}\cup\{b_i^*+10+2u:0\le u<m_i\},\quad
 b_i^*=2^{i+i_0},\quad i=1,2,\ldots .
$$
Here $m_i\ge3$ is $O_\epsilon(1+\log(i+1))$. Increase $i_0$ so that even the radius-four neighbourhoods of the groups are disjoint. Call a mask $X$ allowed if there is no $i$ with
$$
 G_i\subseteq N_1(X)\cap N_2(X). \tag{12}
$$
This property depends only on the signature and is hereditary. In independent fair zero bits the violation probability $p_i$ is strictly positive and at most $(3/4)^{\lceil m_i/2\rceil}$, by taking alternate sites of the long part and testing just their distance-one targets. Those tests have disjoint sources. Choose the lengths so that $\sum_i p_i<\min(\epsilon,1/2)$. The events for distinct groups are independent.

The integers with allowed masks have natural density $\prod_i(1-p_i)$. A fixed initial list of groups gives a periodic test except for finitely many short words. To bound tails on $[0,2^L)$, couple the $L$ bits of a random integer with an infinite fair string. For positive integers displayed zeroes are a subset of its zero bits, and (12) is increasing. The special integer zero contributes at most $2^{-L}$. For arbitrary cutoffs pass to the next power of two at cost at most two. The tail vanishes uniformly. The product lies strictly between $1-\epsilon$ and 1.

## A schedule and its verification

After the true prefix append two fresh all-one words. Use the first true row as a prefix if given an empty prefix. In each block indexed by $s$ choose the centre word $c_s$ as the least still unused allowed integer, reserving it before the other entries are filled. Activate every group whose first site is at most the highest displayed position of the centre plus two. Previously active groups stay active, since the centre values increase.

Use six rows per block with offsets $-2,-1,0,1,2,3$ and centre at 0. For each active group do the following independently, superposing assigned zeroes.

* At offset 3 put the singleton $b_i^*$.
* If some $g\in G_i$ is missing from $N_2(X(c_s))$, put that $g$ at $\pm1$ and no group site at $\pm2$.
* Otherwise choose $g\in G_i$ missing from $N_1(X(c_s))$. Put it at $\pm2$ and no group site at $\pm1$. In this case the centre itself meets $G_i$, since the middle of a triple in the long part is hit at distance two and both possible sources lie in the group.

Every consecutive pair within a block and across its boundary now meets each group active throughout the pair, in at least one of its rows. All auxiliary group zeroes are even. For adjacent times the only potential interaction between two nonempty assignments in the same group involves the singleton at offset 3, which is equal to the selected site or at distance at least ten. The same check works between offset 3 and offset $-2$ of the next block. At time distance two there is no conflict between even sites. The centre interactions are legal by the choices of $g$. Any inactive group is beyond the reach of the centre.

### Encoding the auxiliary words

We give details since arbitrary long tags would invalidate the value bound. The centre has length $k$, and positive density with at most $6s+O(1)$ exclusions gives $c_s=O(s)$. Every assigned group site is below $k+O_\epsilon(1+\log(k+2))$. For each of the five auxiliary roles separately use tag sites of parity equal to the **absolute time** modulo two. For a fixed role this is constant because a block has even length. Avoid the radius-two neighbourhood of **every** group. There are $o(k)$ excluded positions below $4k$ by the choice of groups. Consecutive rows' tags have opposite parity, and tags two rows apart have equal parity. Thus they never conflict with each other. Tags do not interact with group zeroes and auxiliary words remain allowed. No other centre is within two time steps of the row in question.

For role $\pm1$ let $d_0=2$, and for role $\pm2$ let $d_0=1$. At every available tag site of the required parity in $[2,k-3]$ put a zero exactly when that site is outside $N_{d_0}(X(c_s))$. This encodes a pattern of covered and uncovered targets. We claim its multiplicity among length-$k$ centres is at most
$$
 2^{k/2}\varphi^{k/2}2^{o(k)}. \tag{13}
$$
To see this, regard each tested target $x$ as the edge $\{x-d_0,x+d_0\}$ on source sites. It is covered when at least one endpoint is a zero. The endpoints all have one parity. Up to deleted tests, the edges form one or two paths with spacing $2d_0$. Removing $o(k)$ tests creates at most $o(k)+O(1)$ path components including isolated vertices. In a fixed fibre set both endpoints of every uncovered edge to zero bits. This is injective within that fibre since their original bits are known to be ones, and all edges now have at least one zero endpoint. For a path on $l$ vertices there are $F_{l+2}=O(\varphi^l)$ such assignments. Multiply over the components and allow arbitrary bits on the other parity, proving (13). Fixing the leading bit only decreases the count. At role 3 there is no centre constraint, so copy the centre bits on the available low tag sites instead, giving multiplicity at most $2^{k/2+o(k)}$.

Use high tag sites above the centre and the active groups by at least three, with the same parity and exclusions. Encode the rank of the centre in its fibre and the role, using at most $(1+\log\varphi)k/2+o(k)$ tag sites. Use the same leading position $h(k)$ for all roles when the rank code includes the role on dedicated sites of its parity. Reserve one high site in each role as a mandatory zero, use disjoint dedicated role sites, and keep all other dedicated sites one. Take $h(k)$ strictly increasing above all prefix lengths and above these sites, with
$$
 h(k)=(2+\log\varphi)k+o(k).
$$
Such a choice is possible since the deleted sites up to $4k$ are $O_\epsilon((1+\log(k+2))^2)$ and the same bound suffices for the error in the logarithm in (13). A sufficiently large constant times $(1+\log(k+2))^2$ added to the linear formula and rounded up accommodates all small cases as well. Tags are uniquely readable for given $k$ and role, including the low pattern, since all group sites are excluded from the tag alphabet. Every auxiliary word exceeds the reserved and all previous centres. Future centres skip used words. This proves injectivity and the asserted exponent.

At the centre, a smaller disallowed word must violate (12) in an active group. The previous pair meets that group at some $g$, and the offending mask attacks $g$ at both distances. By symmetry the word is illegal. Every smaller allowed number was used already. Thus this turn really is greedy. Centres exhaust all allowed integers, and no disallowed ones were inserted. For each fixed group, after activation every sufficiently late preceding pair meets it. The same argument excludes from the free set any mask violating (12) there. This proves fairness. It also forces a blocked site within radius two of each such group, and these neighbourhoods are disjoint. Hence $b_k\to\infty$.

The separation leaves open a very concrete issue. A proof via fairness, a long initial prefix, bounded gaps between exact greedy choices, and even a polynomial value bound would have to use further information. At the five auxiliary rows this construction discards smaller eligible words. Precisely that freedom is unavailable to the true sequence.

# First releases and stabilization of sparse values

Here is a separate way to use the minimum rule and to extract exact information from an incomplete inverse table. Let $\omega(v)$ be binary Hamming weight and take $k\ge1$. Write
$$
 \tau_k(B)=\min\{t:a_t\ge2^k,\ |I_k\setminus F_t|\le B\}
$$
with the minimum of the empty set infinite. The height restriction is part of the definition. It prevents the early free empty board from trivializing the measurement.

**Proposition 6.** If $T(v)$ is the first time of value $v$, infinite when omitted, then
$$
 \tau_k(B)=\min_{\substack{0\le h<2^k\\ \omega(h)\le B}} T(2^k+h).
 \tag{18}
$$
At a finite first time $t$ the binary support of $a_t-2^k$ is exactly $I_k\setminus F_t$, with no extra low ones. For $i<k$, every word in layer $i$ with zeros in $F_t$ is already used strictly before $t$. In particular the finite first times increase strictly with $k$ for fixed $B$.

**Proof.** Each visited candidate on the right witnesses the event on the left. At any witness on the left form the word in layer $k$ having zeroes exactly $I_k\cap F_t$. It is no larger than $a_t$ by comparison of the leading bit and then the low bits. If smaller it has already occurred. At the first event this is impossible, proving (18) and the equality of masks. Shorten to a lower layer and retain any subset of the free zeroes. The word is strictly smaller, so its unique time is earlier. In particular taking all available zeroes at width $k-1$ gives the strict comparison of first times. $\square$

**A restriction on the next two choices.** If each hole at this first event has a free site in $I_k$ at distance two, then $a_{t+1}>a_t$. The analogous distance-one condition gives $a_{t+2}>a_t$. Indeed any later smaller value must have a displayed zero outside $F_t$, otherwise it already occurred before $t$. Every zero of a smaller word is below $k$. At the first event all the free witnesses in $I_k$ are actual zeroes. Their attacks rule out the needed zero. This argument uses both the past and the actual successor. It does not choose an available continuation.

**Proposition 7.** For $r=\sup b_k$ we have, in the extended integers,
$$
 r+1=\liminf_{t\to\infty}\omega(a_t).
$$
Moreover fix any budget $B$. For all sufficiently large $k$ the attained numbers $2^k+h$ with $\omega(h)\le B$ are described exactly by requiring that the support of $h$ contain one of a fixed finite list of sets. If $r>B$ the list is empty. Otherwise the number of such attained values in layer $k$ eventually equals a polynomial in $k$ of degree $B-r$ with leading coefficient $m_r/(B-r)!$, where $m_r$ is the number of distinct minimum-size cofinite omission sets of recurrent masks.

**Proof.** Every sufficiently late word with at most $B+1$ ones and length greater than $k$ witnesses at most $B$ holes below $k$. This gives one inequality. If $r$ is finite, an omission set $H$ of that size gives all words with ones on $H$, in particular the words with just $H$ below a sufficiently high leading one. This proves equality and handles $r=\infty$ as well.

Consider the family of zero masks of **omitted** words. A finite set $H$ hits all of them exactly when $D_H$ is recurrent. In one direction use occurrence from recurrence. In the other direction every word with zeroes in $D_H$ then occurs, including arbitrarily long paddings of any finite subset. Grow a tree from $H=\varnothing$. If $H$ hits all omitted masks stop successfully. Otherwise choose a single omitted word whose mask avoids $H$. If $|H|=B$ stop unsuccessfully, retaining the witness. At smaller depths make one child $H\cup\{x\}$ for each site of this omitted mask. The tree is finite because the branching and depth are finite. No ability to decide omissions algorithmically is claimed.

Choose $k$ above all witness lengths and all chosen sites. A visited word of layer $k$ must have a low one in the mask of every witness, by minimality at the time of the visit. Following such ones down the tree reaches a successful leaf whenever there are at most $B$ low ones. Conversely a successful leaf suffices at every large width. Remove duplicates and nonminimal leaves. Every minimum-size hitting set appears when its own elements are followed. This proves the finite-list statement. For one required set $A$ the count is $\sum_{j=0}^{B-|A|}\binom{k-|A|}{j}$, interpreted as zero for $|A|>B$. Intersect requirements by taking unions of the sets. Inclusion-exclusion gives the polynomial. Only individual sets of size $r$ contribute at top degree. $\square$

In particular if $r=\infty$, the weight of the entire tail goes to infinity. There must also be omitted words with pairwise disjoint zero masks in any prescribed number. Otherwise the union of a finite maximal disjoint family would be a finite transversal. These are necessary conditions. A single permanently omitted value does not imply them.

## The four neighbouring rows

Theorem III of the earlier Power Bounds manuscript (reproduced in baseline/Power.tex) gives a first-index bound $O_D(v^\gamma)$, $\gamma<0.9371$, for words with zeroes of one parity and bounded span $D$. Here is a consequence at a nearly full row that uses the actual time order on **both** sides.

Fix a finite set $H$ such that each $J_1(H),J_2(H)$ is contained in one parity, possibly a different parity for each set. This holds in particular if all holes have one parity. At any sufficiently large layer $k$, suppose the actual row at time $t$ has the signature of $I_k\setminus H$. Then
$$
 \min(a_{t-1},a_{t+1})\ge2^{k+3},\qquad
 \min(a_{t-2},a_{t+2})\ge2^{k+2}. \tag{19}
$$
Indeed, the greatest mask is free at $t$, and includes $I_k\setminus H$. Every smaller-layer word with zeroes restricted to this set has occurred already. Just layer $k-1$ gives $t\ge2^{k-1-|H|}$. In either adjacent row the only possible zeroes through column $k+1$ belong to $J_2(H)$, by the signature and the full high end. Similarly at time difference two the only possible zeroes through column $k$ belong to $J_1(H)$. For clarity, for $x$ close to the right end the left source $x-d$ alone already lies in the prescribed mask. If a neighbour were below its bound in (19), its entire zero mask would thus have bounded span and one parity. Its first index would be $O_H(2^{\gamma k})$, impossible at time $t\pm1$ or $t\pm2$. All-ones words are included in the earlier bound, or follow directly by comparing with a forced later occurrence of a larger pure word.

There is also a counting version without the parity condition. Suppose $D_H$ is recurrent. In layer $k$ the class of $I_k\setminus H$ supplies $\gg_H\lambda^k$ distinct times. For any one offset in $\{-2,-1,1,2\}$ there are only $O_H(k+2^l)$ possible neighbouring values below $2^{k+l}$, $l\ge1$. Below column $k$ there are only the constantly many permitted zero positions, and above it there are at most $l$ arbitrary bits including the leading one. Shorter lengths are covered by allowing the high block to be zero and at most $k$ choices of leading position below $k$. Thus in full generality the bound is $O_H(k+2^l)$, which is all we need. By injectivity, for every fixed $0<\xi<\log\lambda$ all but a vanishing fraction of these times have **all four** neighbours at least $2^{(1+\log\lambda-\xi)k}$. The estimate counts values, without assuming independent trials. It makes the simultaneous resource requirement quantitative, but very late times can still supply such values.

# Mixed masks and changing orientations

**Prior work within the project.** The original question in work/counting/Saturation is already settled in the later parts of R2, round2/audit/Blocks and round2/rank/Drift. In particular those proofs also give a single exponential in the covering radius. We give alternative proofs of the fixed-orientation estimates in Theorems 8 and 9 to set up the simultaneous, variable-orientation extension (25). No priority for the fixed-orientation statement is claimed.

**Theorem 8.** Write $C_k=2^{-\lfloor k/2\rfloor}|R\cap[2^k,2^{k+1})|$ and $H_k=1+\log C_k$. Take any recurrent mask in $I_k$, a parity $p$, and any fixed integer $T\ge1$. Let $W$ be its sites of parity $1-p$. Let $b$ count sites of parity $p+T\bmod 2$ in $I_k$ outside the $T$-step expansion of its parity-$p$ markers. Here a marker consists of two sites at distance two, and expansion adds both distance-one children, changing parity at each step. Expansion for this definition takes place on the whole integer line, starting from the given markers. Then
$$
             |W|\le L_T(b+H_k), \tag{20}
$$
where $L_T$ is independent of the width and of the mask. No bound on where successive wrong sites land is assumed.

In particular, if every position is within fixed distance $R_0$ of a same-orientation marker start, take $T=R_0+2$ to obtain $b=0$. Hence $C_k=2^{o(k)}$ implies $|W|=o(k)$ in precisely the situation asked about in R2, work/counting/Saturation. More generally a sequence with $|W|\ge\epsilon k$ and $b=o(k)$ at one fixed $T$ would imply an exponential improvement over the square root on these layers. We have no unconditional construction of such a sequence.

**Proof.** This uses the backward sum over subsets from H/h26/LocalGrowth §§4–5. There the starting hypothesis enforces a global phase and a bound on lengths of connected exceptional intervals. We instead track an ideal union of expanding pairs. It is not necessary to identify a phase of the orbit or even to have a marker on every part of the window.

Start with $P_0$ the union of the prescribed marker sites. Let $P_{i+1}=P_i+\{-1,1\}$ on the line. All components of $P_i$ on its parity track have length at least two. At level $i$ take any recurrent mask containing the required sites $(P_i\cap I_k)\setminus E$ and a set $W_i\subseteq I_k$ of opposite parity. Write $e=|E|$, $p_i=p+i\bmod 2$. At the last level the entire mask has at least $\lfloor k/2\rfloor-b-e+|W_T|$ sites. All its subsets occur at layer $k$, whence $|W_T|\le b+e+\log C_k$.

At any earlier level and for **each** $A\subseteq W_i$, realize arbitrarily late the exact zero set
$$
 X=A\cup\left(((P_i\cap I_k)\setminus E)\setminus N_1(A)\right).
$$
Use a subsequence on which $V_A$, the parity-$p_i$ actual zeroes of the next row within $I_k$, is constant. Denote by $G,Z$ the free sets one and two rows later. Two outputs refer to this same subsequence.

1. In $G$ we have $V_A$ and all $P_{i+1}\cap I_k$ outside a new exception set of size $e'\le 16(e+|A|+1)$. Indeed a new site comes from a pair of parents at distances at most three. Outside the three-site margins at the ends, the radius-three neighbourhood of $E$ and the radius-four neighbourhood of $A$, this pair is present and neither attack can spoil its child. Thus the resulting mask with the new exceptions is recurrent. The count $6+7e+9|A|$ suffices.
2. All of $A$ survives in $Z$, since all its distance-one neighbours were omitted and its distance-two attackers are excluded by $X$. At most $2|A|+2|V_A|+2$ proper sites of $I_k$ can be missing in $Z$. Their attackers can only come from $A$, from $V_A$, or across the top edge of the interval. Fix also a recurring projection of $Z$ on a further subsequence. Counting words with opposite part exactly $A$, disjoint for different $A$, gives
$$
 C_k\ \ge\ \tfrac14\sum_{A\subseteq W_i}4^{-|A|-|V_A|}. \tag{21}
$$

Now suppose the bound one level later is $|W_{i+1}|\le L(b+e'+H_k)$ for every permitted input. The first output gives $|V_A|\le 17 L(b+e+H_k+|A|)$. Put $h=b+e+H_k$. The second output yields
$$
 |W_i|\log(1+2^{-2-34L})\le\log C_k+2+34Lh\le (3+34L)h.
$$
This proves the induction with $L_0=1$, $L_{s+1}=(3+34L_s)/\log(1+2^{-2-34L_s})$. Start at $E=\varnothing$ to obtain (20). The bound deteriorates very rapidly in $T$. $\square$

The summation in (21), as in the two proofs in R2, bypasses the localization issue in the initial attempt. A single chosen set carried forward may see all its new candidates move into the old gaps. The two outputs together charge that case for every possible initial subset. The large constant is important. Taking $T$ to grow, or simply saying that a typical row has few long gaps on average, would not justify an exponential conclusion.

## A single exponential in the marker spacing

**Theorem 9.** For the same recurrent mask, suppose every site is within distance $R$ of a marker start of parity $p$. Then for some absolute $A_0$,
$$
            |W|\le 2^{A_0(R+1)}H_k . \tag{22}
$$
In particular, linear mixing and gaps $o(\log k)$ would already imply $\log C_k\ge k^{1-o(1)}$. This is a uniformity assertion which does not follow by substituting a growing $R$ in the preceding tower of constants.

**Proof.** Enlarge the integer $R$ to at least 10. We work with a recurrent submask consisting of prescribed proper runs $P$ of length at least two on their parity track, and a set of $m$ opposite sites inside their hull at distance at least three from $P$. The initial loss in passing to this convention is small. Ignore opposite sites within $10R$ of the ends and select the rest greedily at mutual distances at least $10R$. At least $(|W|-20R-2)/(21R)$ sites can be kept. Delete from the original marker list the pairs containing a neighbour of a selected site. The remaining starts have covering radius at most $6R$. Indeed a deleted start was within three of a selected site $a$. A replacement within $R$ of $a+3R$ exists and cannot be deleted by $a$ or any other selected site. Near the ends the original coverage is undisturbed. Take $P$ to be the union of the remaining markers. These choices give the convention above. Trivial small cases, including no selected sites, satisfy (22) after increasing the constant.

Put $D=20R$ and $B=2^{64}$. In every state the outermost prescribed sites stay within $D$ columns of the ends. For each interior gap with facing endpoints $l,r_0$ and $r_0-l=2h$ give it weight
$$
             w_B(h)={\bf1}_{h\ge5}\,B^{h-5},\qquad \Psi=\sum w_B(h).
$$
Initially $h\le D$. In a step we take $X=P\cup A$ for a selected subset $A$ of the opposite sites. We use both outputs in (21). On the first output prescribe $P'=(N_1(P)\setminus N_2(A))\cap I_k$. No sites other than the two outer children of each run can be spoiled by $A$, since its distance from $P$ is at least three. Every surviving child is free by the marker transfer. We impose the following restrictions.

* Do not obstruct the inward side of either outermost run. This excludes at most two candidates. In particular these runs cannot become singletons after clipping at the edge. Each outside endpoint moves outward one unit, or reflects by one unit at the edge.
* At most one side of a run can be obstructed, and at most one side of a gap with $h\ge4$ can be obstructed. A gap with $h=3$ can be hit twice by a single midpoint. It then grows only to 4, still of weight zero.

There is a pool of at least $m/64$ candidates from which **every** subset obeys these restrictions and each candidate touches weight at most $4\Psi/m$, provided $m\ge 64$. For a candidate $a$ count a gap when $a=l+3$ or $a=r_0-3$. The sum of loads is at most $2\Psi$, so at least half the sites satisfy this bound (all do when $\Psi=0$). Discard the at most two exceptional sites above. Within the rest make an incompatibility graph joining sites that would obstruct opposite sides of one run, or opposite sides of one gap with $h\ge4$. Each site is in just one gap and can affect at most two runs, hence has at most three such neighbours. A greedy independent set suffices.

With these restrictions every surviving run still has at least two sites. A gap with $h\ge4$ decreases by one in slot units or stays the same if hit. Smaller gaps never enter the positive weights. Merging runs cannot create additional gaps. Thus for $s=\lfloor m/B\rfloor$ and every size-$s$ selection from the pool,
$$
              \Psi'\le (B^{-1}+4s/m)\Psi . \tag{23}
$$
The new wrong candidates are the actual $V_A$ of (21). Any such candidate within the old hull is at distance at least three from $P'$. In fact a parent run excludes itself and its two neighbouring track sites from $V_A$. If an extremal endpoint has reflected, discard also any candidates outside the new hull. At most $2D+4$ sites need to be discarded.

Suppose $s\ge H_k+2D+10$. There are at least $(m/(64s))^s\ge2^{58s}$ possible selections. By (21) one has
$$
        |V_A|\ge 28s-1-\tfrac12\log C_k.
$$
We can keep exactly $m'=16s$ candidates as the next opposite set. This gives another recurrent state. Since $m/B< s+1\le 2s$, we have
$$
 m/B\le m'\le m/2,\qquad
             \Psi'/m'\le \tfrac38\,\Psi/m . \tag{24}
$$
Here the denominator is the number we deliberately **retain**. It is not a bound from above on all the candidates.

There is a reason for ignoring short gaps in (23). After $D$ steps every positive gap must have been hit at least once. Indeed positive gaps have unique ancestors and could otherwise only decrease from initial size at most $D$. One hit can contribute to at most one surviving gap. No positive gap has grown. If $m_0$ is the initial retained number, then
$$
 \Psi_D\le Dm_0 B^D,\qquad
             \Psi_D/m_D\le D B^{2D}.
$$
This removes any dependence on the original number of gaps, which could greatly exceed $m_0$.

Apply (24) for another $132D+\lceil\log(100 L_{10})\rceil$ steps, where $L_{10}$ is the fixed constant of Theorem 8. At the end $\Psi/m\le1/(100 L_{10})$. The number of sites missed by the ideal ten-step expansion is at most $2D+4+10\Psi$. Indeed gaps of size $h\le4$ are filled and for $h\ge5$ even their whole physical length $2h$ costs at most $10w_B(h)$. Thus (20) gives
$$
          m\le L_{10}(H_k+2D+4)+m/10 .
$$
If the iteration ever stopped because $s$ was too small we have the even simpler bound $m<B(H_k+2D+11)$ there. In either event apply $m\le Bm'$ backwards at most $133D+\lceil\log(100 L_{10})\rceil$ times and restore the initial loss of $21R$ and the discarded ends. As $H_k\ge1$ this proves (22). $\square$

## Arbitrary orientations and holes in the cover

**Theorem 10.** Let $S\subset I_k$ be recurrent. Let $u_R$ be the number of sites farther than $R$ from **every** marker start of $S$, either parity allowed. Let $a_d(S)$ count pairs $x,x+d\in S$, with $d$ any fixed positive odd number. For absolute constants $A_1,A_2$,
$$
 a_d(S)\le A_1(d+1)\,2^{A_2(R+1)}(H_k+u_R). \tag{25}
$$
In particular this tests pairs at distance three without prescribing a global parity. Neither a recurrent single orientation nor a lower bound on $q$ is needed.

**Proof.** First select starts from left to right, each time taking the first one at least seven beyond the previous selection. All starts are within six of a selected one. Let $s$ count constant-parity runs of this list. Then $s=O(H_k)$. Here is a uniform justification. By H/bundle/proofs/Hierarchy §1 any list of markers with at most $s$ parity runs and opposite starts separated by at least seven is recurrent. Indeed one representative per run may be contracted to starts $0,7,\ldots,7(s-1)$ by reflecting the ordered residuals after subtraction of these offsets. The simultaneous moves reverse, and any target run of a single parity may be expanded by pair transmission, as in that proof.

Use $v=\min(s,\lfloor k/4096\rfloor)$ alternating runs when $v\ge1$. Start the first at 0. For each later run $i$, numbered from zero, choose its first zero $y_i$ of the prescribed parity in the first 512 columns of the block starting at $4096i$. Fill the preceding run by all sites of its parity through $y_i-7$. Finish the last run at the last possible site below $k$. The union is a recurrent union of marker pairs. Require each selected $y_i$ as a zero and leave the other sites optional. The first zero of the new parity after each change recovers the choices in order. Relative to $\lfloor k/2\rfloor$, the loss in optional sites is at most $6v$ by counting the omitted end intervals and mandatory sites. There are $256^{v-1}$ choices. Thus $\log C_k\ge 2v-8$. Since $s\le k$, this proves $s=O(H_k)$, also for $v=0$.

Put $R'=\max(10,R+6)$. Group the selected starts into the same run only when they have the same parity and consecutive distance at most $2R'+1$. An added cut consumes at least one uncovered site, by considering the midpoint. The number of groups is therefore $O(H_k+u_R)$. Use the intervals from the first start to two beyond the last, inclusive. They are disjoint, and the total length omitted is $O(R'(H_k+u_R))$, since in each gap all but $O(R')$ sites are uncovered. We may discard all intervals shorter than $100R'$ and trim ten columns at either end of the others. Keep the markers lying wholly in the resulting intervals. They cover each such interval with radius at most $4R'$. Denote the number of retained intervals by $z$ and the total omitted length by $b_0$.

We justify applying the preceding argument simultaneously to these intervals. On each interval call the parity of its retained markers proper, reversing all labels together at each first output. Let $W$ contain the opposite sites of $S$ in all intervals. The result needed is
$$
 |W|\le 2^{O(R')}(H_k+b_0+z). \tag{26}
$$
Here are the changes in full detail, since (26) would not follow by applying a single-interval inequality to unrelated shifted sequences.

* Use only the prescribed sites in the intervals for the exact word $X$. Every two intervals are separated by at least ten columns. On the first output retain $V_A$ only inside the intervals, using the old proper parity separately in each. On the second output $A$ survives by the same isolation test. The potential loss in the number of free proper sites from ignoring exterior sources is at most four per interval. Rounding and the uncovered part of the window cost at most $z+b_0$ more. Thus the prefactor in (21) can be replaced by $2^{-5z-b_0}$. All the families indexed by $A$ remain disjoint, since the local orientations are fixed throughout this summation.
* For the ten-step terminal bound of Theorem 8, take the ideal expansions separately on the whole line for each interval, and count only within that interval. At each step the exceptional count is at most $7e+9|A|+6z$. The last-level count costs an additional $z+b_0$. Thus the same backward induction gives an absolute constant $L'$ multiplying $b+e+H_k+b_0+z$ for ten steps, with $b$ counting the missed sites within the intervals.
* For Theorem 9 initialize within every interval separately, using radius $4R'$ and $D=80R'$. Intervals of length below $100\cdot4R'$ may first be discarded at an additional total cost $O(R'z)$. The initial loss is a factor $O(R')$ and $O(R'z)$ sites. In the pool argument sum the weights over all gaps, discard at most $2z$ candidates before the independent-set test, and keep the same pool fraction $1/64$ whenever $m\ge64(z+1)$. Take the selection of size $\lfloor m/B\rfloor$ from the whole pool. Require this size to exceed $10(H_k+b_0+(D+1)(z+1))$, stopping with the corresponding bound otherwise. This absorbs the prefactor in the second-output count and at most $(2D+4)z$ lost candidates outside the hulls. Hence (23) and (24) are unchanged.
* The hit count after $D$ steps is global, as no two gaps can descend from a single positive gap. Use the same remaining number of steps with $L'$ in place of $L_{10}$. Now the terminal missed count is bounded by $(2D+4)z+10\Psi$. Applying the modified ten-step bound and undoing the iterations proves (26). Empty collections of intervals give the assertion immediately.

Every pair inside one interval uses one opposite site and a site can serve at most two such pairs. The other pairs number at most $2b_0+2dz$. This and (26) give (25). $\square$

The obstruction left by (25) has explicit quantifiers. If $H_k=o(k)$ and a sequence of recurrent masks has $a_3(S)\ge\epsilon k$, then **for every fixed radius** $R$ these masks leave at least $c\epsilon\, 2^{-A_2(R+1)} k$ sites uncovered for all sufficiently large widths, for an absolute $c>0$. The existence of many distance-three pairs in a positive fraction of long but finite inputs, as in H/o26/all_three, alone does not give the requisite recurrent masks at those same growing widths.

# A power of a single logarithm

**Theorem 15 (power bound, proposed proof).** There are absolute constants $\epsilon,c,\delta>0$ with the following property. For every sufficiently large $N$ there are $\lfloor(\log N)^\epsilon\rfloor$ consecutive indices in
$[c\log N,(2-\delta)\log N]$ for which
$$
 C_{N,k}>(\log N)^\epsilon . \tag{35}
$$
In particular on an unbounded sequence of cutoffs
$$
              D(X)\gg \sqrt X\,(\log X)^\epsilon . \tag{36}
$$

The exponent is not evaluated numerically. A very small absolute positive exponent suffices. This improves the *order* of the double-logarithmic gain of Theorem 1. We include that proof separately because its dependence on the uniformity of the width counters is milder. Here we re-use its elementary edit geometry, the width selection, and the final dense transport lemma, not its conclusion. The extra ingredients are a sparse selection at a changing scale, restoring a full lower interval after a bounded number of actual edits and a harmonic sum for the cost. The next three subsections describe the earlier inputs required and the changes in their parameter ranges. We use $H$ below for an integer size parameter, unrelated to a set of holes.

## A uniform counter bound

Set $L=\log N$, $C=L^\epsilon$, $H=\lceil C\rceil$. Assume to the contrary that every interval of $\lfloor C\rfloor$ indices in the range of (35) contains a small index, meaning $C_{N,k}\le C$. We always use $k\asymp L$ and take $\epsilon$ sufficiently small. In particular $C\le k^{1/100}$ and $\log k\le H$. We need
$$
           Q_k\le 2^{A k}\quad\text{at small indices}, \tag{37}
$$
with $A$ absolute. We give the uniformity details, since the original cap in WrongPoint is stated for fixed $C$. All references to the earlier files in this section are to the sources specified under Theorem 1.

The two-marker count is covered by FrequentLevels §1 with $r=2$, since $C=o(k)$. Its reduction to the fixed mask takes $O(k)$ shifts at bounded cost per shift apart from short words. For the other count use WrongPoint §§2–8, stopping the calculation at largest gap $k^{3/4}$, and replace §8.1 as described below. Its set of centres may be smaller than ours, since it uses a high frequency threshold. A guard for our larger set together with a sufficiently distant wrong point qualifies for the smaller set. In particular every use of its exceptional set $E$ has size $2^{O(k)}$, including the bound $2^k 2^{4(k+80)+20}$ for masks with low frequency on the first $k$ sites, with a constant extension of the exponent if counting the margin. The number of centres is $K=O(k^{1/100})$.

Here are the changes in the estimates (6)–(9) of WrongPoint. Its gap variable $g$ measures physical distance between marker starts. In a block with $g_0\le g\le k^{3/4}$ put $M\asymp k/g$ and $T=\lfloor g^{1/4}\rfloor$, in the notation of that proof. Writing the centres, prescribed positions and special blocks explicitly adds $O((K+1)\log k)$ bits per edit, as in Rate §2. For $g\ge (A'(K+1))^4$, with $A'$ a large absolute constant, at most $g^{1/4}$ sites or trials per block are spoiled by these assignments. For smaller $g$ exclude the $O(K+1)$ special blocks from the tests. This is $o(Mg^{-1/4})$ because $K=O(k^{1/100})$ and $g=O(k^{4/100})$ in that case. The bounded-pattern tests and the local positive fraction in the emergence lemma therefore have absolute constants. The extra path cost $O((K+1)T\log k)$ is $o(Mg^{1/2})$ uniformly, since its ratio is $O((K+1)g^{3/4}\log k/k)$. This justifies (8) there. In (9) the main costs $O(MTg^{-\delta'/2})$ for absolute $\delta'>0$ sum to $O(k)$ over the dyadic scales as before. The extra costs sum to $O((K+1)k^{3/4}\log k)=o(k)$. Each separate error exponent is $O(k)$ and the errors are added after multiplying by at most the product of the main factors. The final bounded-gap calculation takes an absolute number of exact window assignments. Hence the cap holds up to gap $k^{3/4}$.

For larger gaps start with a fixed orientation and use windows of length $v=\lfloor k^{2/3}\rfloor$ partitioning $I_k$, allowing a final overlap to give every window this length. We show that if the initial family of guarded pairs exceeds $2^{A k}$ for a sufficiently large absolute $A$, a family of size at least $2^{Ak-o(k)}$ has a compatible proper marker within $O(\log k)$ of every window. This contradicts the preceding cap by increasing $A$. There are $O(k^{1/3})$ windows. Keep one fixed assignment of a marker for each served window. Keep the guards and a compatible wrong point at each stage. The point may change as in the relative tests of Theorem 1. Use batches of depth 1200 with both branches, allowing $G$ only when $V\ne\varnothing$. The costs of a batch, including inversion, recording assignments and fixing a subfamily, are $O(k^{1/3}\log k)$. Here even the positions of wrong points can be recorded explicitly. Each old assignment shifts by at most 1200 or stays fixed, so at termination it is enough for the start to be within $O(\log k)$ of its window.

For clarity, we use the test with gain $c_0v^{3/4}$ of WrongPoint (7) for failure on one specified window. In the proof of that test, install the current assignments as well as the guards and the compatible point. The resulting shortened inputs lie in the initial guarded family (or are short). The number of lost trials is $O(k^{1/3})=o(v^{3/4})$ and the number of changed bits is $o(v)$. The same insertion and erasure estimates apply. In the local compactness proof a uniformly shifted bounded window meets the changes with probability $o(1)$, which is sufficient for the fixed depth. The special case $V=\varnothing$ is exactly WrongPoint §6. Persistence of a positive fraction of the markers is needed here for fixed depth only. The cost through $O(\log k)$ batches, counting the test paths too, is $O(k^{1/3}\log^2 k)=o(v^{3/4})$. Thus failure counts relative to the initial guarded family are negligible even after all losses. So are short words, the ends of the time interval and outputs with opposite markers, by the choice of $A$ and the guard markers at both ends. At each successful batch an averaging over paths serves at least a $2^{-1200}$ fraction of the remaining windows. Fix compatible assignments as in the proof of (5). They can avoid the selected point because every served window has a positive fraction of markers. After $O(\log k)$ batches all windows are served, with every gap at most $2v+O(\log k)< k^{3/4}$. This proves (37). In this argument “served” refers to the time of selection, with the drift just specified.

## Starting the comparison

At $J'$ as in Corollary 1a choose the search radius $R_0=A'\log(H+2)$ for a sufficiently large absolute $A'$. The union bound from Visible applies at the $O(H)$ centres. The constants $M,B$ in Third (31) are at most $(H+2)^{A''}$ for a fixed absolute $A''$. Indeed the number of successive shifts is $R_0+20$, the reserve needed at the start is $O(16^{R_0+20}(K(R_0+20)+\log(C+2)+1))$ and each shift costs $O((M+K(R_0+20)+\log(C+2)+1)\log(k+2))$ bits, as in Rate §2. The extra short-word factor in Corollary 1a costs $O(H)$ bits. Take $\epsilon$ so small that these costs summed over the shifts are $o(L)$ and $M=o(L)$. The initial supply from all_three still exceeds $M$ by a factor tending to infinity. Consequently $Q_{J'}\ge N^{1-o(1)}$. Using (37), maximize over small indices just as in (4). We obtain a small $j>4cL$, $Q=Q_j$ and absolute $r>1/2,\eta>0$ satisfying
$$
          Q\ge N^\eta 2^{rj},\qquad Q_i\le Q2^{-r(j-i)} \tag{38}
$$
for all small $2cL\le i\le j$. We will always have $j-i=o(j)$. Lengths at most $j+105$ cost at most $2^{j/2+O(H)}$ exceptional indices by the projection and geometric sum in Corollary 1a. This applies throughout the argument. Each family has loss $o(j)$ bits from $Q$, so removing short words and the bounded number of end effects at every edit is harmless even after inversion. A choice between finitely many branches or inverse types is always charged.

## The initial lower interval

Choose a small $n$ between $j-\lceil H^9\rceil-H$ and $j-\lceil H^9\rceil$. We need a family of loss $O(H^6)$, with full freedom on the proper parity through $n+12$, guards at $S_n$ and one of the following.

* I. A free opposite marker at a fixed $b_0=j-O(H^4)$ with $b_0\le j$.
* II. Guards at $S_j$ and a free wrong site $a\in[n+15,j)$ at distance at least 15 from $S_j$ and $S_n$.

Here is a version of the preparation using no intermediate exponentially large radius. Choose I if it has at least $Q2^{-H^2}$ inputs in the original two-marker test, II otherwise. Take $v=\lceil H^4\rceil$. In I specify the two starts and orientation, costing $O(\log j)$ bits. The upper start is at least $j-O(H^4)$ by (38) at a small width near $j-\lceil H^4\rceil$. Use the initial low window and then windows for $S_n$ as in the proof of Theorem 1, now without a grid and without $S_{i_1}$. In II the only windows needed are for $S_n$. On each batch carry the old pins in both allowed branches. The relative failure estimate is the original estimate (35) of Third with gain $c_0v^{3/4}$, or (5) with the linear gain. All prices through all batches are $O((H+\log j)\log^2(H+2))=o(H^2)$ in addition to the initial price. Thus no restarts are needed. Opposite outputs below $n$ are excluded via (38), or in II via the initial I threshold before the protection stage. The orientation change after finding a low marker in I is valid since the marker opposite the new low one must be high, by (38) again. We have proper assignments within $O(v)$ of $S_n$.

Move and protect these $O(H)$ assignments. In I ordinary shifts take $O(v+H)$ steps and retain the high marker by reflection. In II use the large-output transfer (11) in Profile at **every** step of this preparation only, taking its threshold $L_{\rm act}=j$. Then the error counting inputs with more than $L_{\rm act}$ wrong sites is identically zero. For $h=O(H)$ pins the activation audit of R2 gives loss
$$
 O((h+1)\log(j+2)+\log(C+2))=O(H^2)
$$
per step. The extra fixed factor for specifying a site is included. This follows by the same $O(\log(j+2))$ levels of the entropy descent and the last joint erasure in Activation. The required sets and permitted choices of $a$ are exactly the ones in Third §3, with the $S_{i_1}$ assignments deleted. Use the simultaneous approach, two-step return and successive expansion there. In particular reaching an assigned centre means reaching it on one of the two alternating parities. The other parity may keep a start one place away. A guard then covers both parities at their corresponding steps. The number of steps is $O(v+\log(K+1)+K)=O(H^4)$. This proves the claimed loss before the final reset.

Remove inputs counted by $Q_n$. Install the pins in a shortened word and clear the wrong sites within radius 14 of $S_n$. At the outgoing first successor discard $Q_n$ again. Its guard transfer excluded all the actual wrong sites near these centres, so there are no actual wrong sites below $n$ on either row, in their respective orientations. The second successor gives the full lower interval, as in Profile §6. All $Q_n$ removals are justified by $r(j-n)\gg H^6$. In particular the free site in II is now above $n+14$ and may be fixed. This proves the initial assertion.

## Reducing I to separate fixed targets

In I take a small counting layer $k\in[b_0-H,b_0]$ once and for all. For each integer $m$ with $H+2\le m\le 2^{14}H$, run a separate construction with target
$$
                  b=b_0-2m .
$$
Move the opposite marker down by one per first-output edit for $2m$ steps, at each step retaining the entire opposite run up to the last site of its parity at or below $b_0+2$. Keep the guards at $S_n$ by pinning them. This is possible since $b-n\gg H$. Restore the lower interval by the same reset at $n$. The extra losses are $O(H^2)$ and (38) still applies. These separate paths need not have disjoint sets of starting inputs. The *words counted at the end* will be disjoint by their lowest wrong zero. This change avoids carrying a dense lower interval for a further order $C$ expensive steps.

From now on in I each pair of successive first-output edits shifts the start $b$ to $b-1$ and back. Keep the opposite run through the last site of its parity at or below $b_0+2$, throughout. The proper prescription has a cap at the current start minus 11. Distance at least 11 keeps the two transmissions independent. In II keep the single wrong site and all guards of $S_j$.

## Sparse rounds

There is a frontier $n_s$ at the start of round $s$, initially $n$. The family has a fixed free prescription $P$ of the proper parity, a union of runs of step two, each of at least two sites, with the full proper prefix through $n_s+12$. In I we also prescribe the opposite run described above. In II the wrong point is above $n_s+14$, at distance at least three from $P$ and at least 15 from $S_j$. All guards at $S_j$ are included in $P$ in II. We work up to $j+12$ in II. Let the physical distance between consecutive sites of $P$ be at most $g$, even. In I require in addition that the difference between the cap and the last proper site is at most $g$. Initially take an even $g_{\rm in}$ between $4H^9$ and $4H^9+2$. Only the free sites of the initial assertion, including the full lower interval, are needed. We will reduce $g$ by two in each round until it is less than an absolute constant $g_*$ chosen below. There is no assumption on unprescribed bits.

In a round choose a new small frontier $i<n_s-40$. Write $D=j-i$. The old full prefix already provides the guards of $S_i$. Thin the proper prescription above $i$ and also below $i$ as follows.

* Use blocks of length $\lfloor g/16\rfloor$ from $i$ through the upper end. In each nonempty block retain its first and last prescribed sites, each with a neighbour at distance two in $P$. Retain the guards at $S_i$, also those at $S_j$ in II. At the left edge, include the full prescribed guard at $i$ and its overlapping edge sites. The guard alone suffices below $i$ there.
* No thinning below $i$ needs to be recorded except the explicit guards and the bounded edge extension. These are the only lower pins. Conceptually fill the prefix through $i+12$ again in measuring gaps. It will really be free after the round. The actual edits never assert that this whole prefix stays free during the round.

In this description a gap at least $g/2$ between retained upper sites was already a gap of the unthinned prescription. Indeed its two ends are in different blocks and are respectively the rightmost and leftmost sites of the original set on those blocks, with no nonempty intervening block. Added neighbouring sites or guards cannot create any larger gap. The rightmost site in I is unchanged. The number of pins is
$$
                  O(H+1+D/g). \tag{39}
$$
In particular we do **not** retain every site on an already filled long upper segment. All positions are fixed on the current family and found by a deterministic rule, so no factor $\log j$ multiplies $D/g$.

Perform four preferred transitions, followed by one reset. A preferred transition means a shortening with the current pins installed, clearing opposite sites at distance one and three from the proper pins except the distinguished wrong site or run. Clear the distance-one neighbours of the wrong site, and in I also the distance-three neighbours of the opposite run. All required zeroes are free. The first-output rule gives the proper children of the pins on the new parity, except possibly $a\pm2$ in II, with the caps already specified. Carry all surviving children in a first-output transition. The two exterior guards in II allow clipping without losing a run. In I the cap moves by a unit and a last pair still has two children on the retained side. During the four transitions, the number of pins grows by at most a fixed factor. The positions of all newly prescribed children are determined by the old pins and the chosen wrong point.

The following details justify the gap calculation without treating the conceptual lower interval as an available edit. The actual guard at $i$ covers all of its radius 12 at every transition. Indeed every child in the new guard has a pair of parents in the old guard. The possible exception $a\pm2$ is outside. In order to produce any child above $i+12$ only parents within three of that child are needed. These parents were explicitly pinned whenever used in the gap calculation. The same applies to extensions through the second output below. Thus the conceptual gap calculation on the full prefix is valid from the upper edge of that guard onwards. Nothing is inferred about the intervening lower row away from the listed guards.

**Branch rule in II.** Use the actual $V=Y\cap P_p\cap I_j$ of each edit. For $V\ne\varnothing$ pass to $G$. Choose the new wrong point from $V$, keeping it fixed on a subfamily at cost $O(\log(j+2))$. It is compatible with every surviving child by the distance-two exclusions. It avoids radii 14 at $S_i,S_j$ and lies above $i+14$, because we discard $G$ outputs counted in $Q_i$. Whenever $1\le |V|\le2$ and a further preferred transition is to be made in this round, on that next edit erase all extra wrong zeroes below $j$. This costs only $O(\log(j+2))$ additional bits since the input to that edit is precisely the row $Y$. Now the new $|V|$ must be at least 19. Otherwise the isolated wrong site would survive on the second output with at most $2+36+2$ proper sites missing below $j$, contradicting the distance from $E_{40}(j)$. This is the small-output correction of WrongPoint §3. It need not cross a reset.

For $V=\varnothing$ use $Z$ without changing parity and retain $a$. The old proper pins survive, and in an upper gap we can extend a run into the gap by one proper slot except when that slot is adjacent to $a$. Indeed the potential distance-one attackers were cleared at distances one and three from the old endpoint. The distance-two attackers would have to belong to $V$. At the right margin use the unchanged guard of $j$, since only positions strictly below $j-10$ can be in an interior gap there. This is a genuine preferred step too. It is not a claim that the first output may be chosen at will. In I always take the first output.

**Decrease of the largest gap.** Consider II. In $G$ a physical gap $\ge8$ decreases by two unless one of the two inward children is spoiled. In that case the facing endpoints both shift in the same direction and the gap stays unchanged. A gap of six can grow only to eight, and smaller gaps cannot become large. In $Z$ with $V=\varnothing$ every gap of size at least eight decreases by at least two because $a$ can obstruct at most one side. A single $a$ can delay at most one large gap, since it is in its interior, exactly three from one of the facing endpoints. No new interior gap can arise except by the opening of a smaller one as already described.

Thus after the first preferred step at most one gap at the threshold $g$ remains. In the case $|V|\ge3$ avoid its two obstructing choices when selecting the new point. This selection uses the **already determined** new endpoints. A second step then reduces that gap. If instead the first step left only one or two candidates, the additional correction makes the second first-output step supply at least 19. Any gap still at the threshold can be protected on the third step. In all cases four steps suffice, including arbitrary first choice, for the new maximum to be at most $g-2$ when $g_*>100$. In I every interior gap shrinks until filled. Over two steps the shortfall at the right cap falls by at least two until zero, since an uncapped right end advances and the cap returns. These assertions include the case of merging intervals, where the old gap disappears.

**Reset.** At the end of the four steps remove inputs counted by $Q_i$. The guards at $S_i$ are still present. Hence every actual wrong site below $i$ is within 14 of these centres. Shorten and install all current pins, clearing those neighbourhoods of wrong zeroes and also clearing the usual interferences. There is no prescribed wrong site there. The first output carries the guards with flipped parity. Discard its $Q_i$ exceptions, so there is no actual proper site of the old parity below $i$ in its row, by the guard exclusions. The second output now has the full proper parity through $i-3$ and all installed pins, including the guard at $i$. On this second output the orientation is the same as just before the reset. We have the full prefix through $i+12$, all the upper pins and the required wrong site or run. One can discard lower pins superseded by the prefix. This is the starting prescription for the next round with $n_{s+1}=i$. In II a lower guard inherited *only* for this round can be dropped, since it is in the new full prefix. No count for $Q_{n_s}$ was needed in this round.

## Cost of a round and the closing argument

Write $D_s=j-n_s$ and let $B_s$ denote a bound on the loss from $Q$. At onset $B_0=O(H^6)\le D_0/8$. Before the $Q_i$ exclusions, the total costs through this round, including all inverse multiplicities and selection of branches, are at most
$$
                  A_8(H+D_{s+1}/g),\qquad D_{s+1}=j-i, \tag{40}
$$
for an absolute $A_8$. Here and below a fixed extra number of bits for the discards is included. To see the claim, given the time of either output we know the time of its edit, with at most a factor two if the output type was unspecified. Record the erased and overwritten bits and the shortening bit. Each pin costs a bounded number of such bits. We can freeze the branch types, sizes truncated at 3 and the new point on each transition at an additional $O(1+\log(j+2))$ bits, taking a largest subclass. Conditional on the fixed data the positions of all pins in that transition and any interference sites are then known. This reasoning can be applied to the preimage of a discarded index before any subsequent selections. It never uses the different formal paths as extra outputs. There are only a bounded number of transitions and discards per round.

Choose an integer $K_1\ge 100(A_8+1)$ and then an even $g_*>10(K_1+100)$. Take $i$ small so that
$$
 K_1(H+D_s/g)\le D_{s+1}-D_s\le(K_1+3)(H+D_s/g).
$$
The extra space for rounding and the search for a small width is sufficient. As $D_s\ge H^9$ and $H$ is large, $D_{s+1}\le2D_s$. Thus (40) is at most $(D_{s+1}-D_s)/8$. Inductively we have $B_{s+1}\le D_{s+1}/8$. Indeed at every discard the target exceptional count is at most $Q2^{-rD_{s+1}}$ by (38), or a short-word error. Even after all possible charges of the round the former is smaller than the available mass by a factor at least $2^{(r-1/8)D_{s+1}}$. This justifies the constant slack for discards in (40).

The crucial point is that the widths can grow at only polynomial cost. With $U_s=D_s+H g_{\rm in}$ we have
$$
 U_{s+1}\le U_s(1+(K_1+3)/g),\qquad
 (1+(K_1+3)/g)(g-2)^{K_1+3}\le g^{K_1+3}. \tag{41}
$$
The second inequality follows by the binomial theorem applied to $g=(g-2)+2$. Since $g$ decreases by two, telescoping gives $U_s\le U_0\,g_{\rm in}^{K_1+3}=H^{O(1)}$. This is precisely where a fixed fraction of the full current $D_s$ paid at each step would have led to an exponential instead.

At termination all gaps are bounded by the absolute $g_*$. Keep the current frontier fixed and fill the final gaps with the **dense** transport lemma (6), choosing its auxiliary widths among small widths as in Corollary 1a. Its proof works with the current $D_s$ in place of $D_2$ and the present proper runs. In II keep the $S_j$ guards. The $S_{n_s}$ guards lie in the prefix and $a>n_s+14$. In I the current start is at least $2^{16}C$ above the frontier and the cap can alternate as before. After at most $2g_*+4$ steps in I the full proper prefix reaches the cap at the original target $b$ with the desired parity. In II the potential from (9) is $O_{g_*}(D_s+1)$ initially. Equations (9)–(11) contradict each other after $O_{g_*}(1+\log(D_s+2))$ steps. The first choice may again be uncontrolled. Applying (6) that many times still costs at most $H^{A_9}$ for a fixed absolute $A_9$. The same polynomial bound, enlarged if needed, covers the auxiliary widths and all prior expenses. Choosing $\epsilon>0$ last, with $\epsilon A_9<1/8$ and satisfying the starting requirements, keeps every loss and comparison distance below $j^{1/4}$ for large $N$. This verifies the comparison range by induction, including every selection of a small width.

Finally in I, for each target $b$ keep its lowest wrong zero, take any subset of the proper prefix through $b-11$ and any subset of the remaining opposite run below $k$. We have at least $2^{\lfloor k/2\rfloor-10}$ words per target, already visited since the input has length above $j+1$. The orientation is identical at all targets, the starts are different and below $k$ and the run reaches the last required site. Their disjoint union violates the small-layer bound at $k$. This finishes the proof of (35). Equation (36) follows by the same cutoff argument as after (2). $\square$

**Scope.** The proof does not give a density bound, all-scale growth, a power of $X$ above $1/2$ or a mechanism producing a bounded number of simultaneous obstructions. It uses only finitely many inequalities at each fixed $N$. The important uniformity tests are (37), the polynomial cost of the initial activation, the physical gaps after thinning, and the fact that a reset is needed just once per bounded group of preferred transitions. These are identified explicitly so that an independent review can challenge them separately.

# Arbitrarily small positive budgets of exceptions

**Theorem 16.** Fix any genuine finite prefix and $\epsilon>0$. There is an injective legal fair continuation for which

1. the lower asymptotic fraction of steps choosing the exact minimum is at least $1-\epsilon$, and every subsequent interval of 22 steps includes an exact minimum,
2. the range contains all one-parity words and has natural density in $(1-\epsilon,1)$,
3. $b_k\to\infty$,
4. $a_t=O((t+2)^7)$.

This strengthens the frequency conclusion of Theorem 3 at the cost of a larger polynomial bound. The continuation is allowed exceptions to the greedy rule. The claim is for every **fixed positive** budget. It does not produce a walk with a zero-density exception set, nor a counterexample to the original conjecture.

## Groups and the local test

Use disjoint intervals $G_i=[b_i,b_i+3m_i+4)$ of columns, $i\ge1$, with $m_i=M+i$ and $b_i=2^{i+i_0}$. Choose $M$ large, then $i_0$ large enough to leave more than ten columns between groups. In each group put $m_i$ tests at $g=b_i+2+3l$, $0\le l<m_i$. Call a row good for a group if at least $m_i/8$ tests have neither $g-1$ nor $g+1$ among its zeroes. A row having at most one zero in the group is good. Say a row meets a group if it has a zero there. A pair meets the group if at least one of the two rows does.

As in (12), disallow a mask for a group when it covers every site of the group by both types of attacks. A one-parity mask cannot do that. On independent fair bits the disallowance probability $p_i$ is positive and at most $(3/4)^{m_i}$ by the disjoint tests. We choose $\sum p_i<\min(\epsilon,1/2)$. The integers allowed for all groups have density $\prod(1-p_i)$, as in Theorem 3. Here we permit finitely many early violations per group, before activation.

A decision begins at time $t$ with $t$ values used. Activate the groups whose right endpoints are at most $\tfrac12\log t$, keeping the active set unchanged until the next decision. Decisions take one, eleven or twenty-two steps. Start the construction after following the true rule sufficiently long, before the first activation. The choice of $i_0$ permits this. At a decision with no new activation require that both previous rows be good and their pair meet every active group. At an activation require this only for the old groups. No such invariant is required in the interior of a multi-step decision, but after a group's initialization every consecutive pair must meet it. Consequently a word disallowed for that group is illegal by symmetry.

## An eleven-step insertion

We give a construction that places any designated unused centre $x$ allowed for the active groups at offset 6 of the decision (offsets start at 0). Auxiliary rows have at most one zero per active group. They have no other low zeroes. Distinct high encodings are specified below.

In each group, if some $g$ is outside $N_2(X(x))$, where $X(x)$ denotes the displayed zeroes of $x$, put $g$ at offsets 5 and 7, leaving 4 and 8 empty in the group. Otherwise put a site outside $N_1(X(x))$ at 4 and 8 and leave 5 and 7 empty. In the latter case the centre meets the group, since $b_i+2$ has a distance-two source in it. All pairs from 4 through 8 meet it. Equal singleton zeroes two rows apart are compatible.

For an old group, let $V,U$ be the two preceding rows. If $U$ misses this group put at offset 0 a test site not attacked from $V$ at distance one. It is not attacked from $U$ because its distance-two sources are inside the group. If $U$ meets the group leave 0 empty there. At 1 always choose a test site avoiding attack from $U$ at distance one and from row 0 at distance two. The latter rules out at most two sites, so $m_i/8>2$ suffices. For a new group leave 0 and 1 empty there, initializing the pair condition from offset 2. At 2, 3, 9 and 10 put a singleton each, in that order, respecting all assignments already made within two rows, including the fixed ones at 4, 5, 7 and 8. At most eight sites are excluded at each choice, as the centre is out of range. All old-group pairs are now covered and the final two rows restore the invariant. The separations of the groups make the choices independent.

When the centre is the least unused number allowed for the active groups, its selection at 6 is genuinely greedy. Indeed both preceding rows together meet each active group, and all smaller allowed numbers are already used. Call this the service insertion.

## The schedule and the encodings

Number decisions starting at one. Use the service insertion whenever a new activation occurs or the decision number is a power of two. At every other decision ask for the actual least unused legal number $x$ on the current history. This **proposal** is allowed on all active groups. Accept it immediately unless

* it fails goodness for some active group, or
* it and the preceding row both miss some active group.

In either exceptional case insert the proposal by the eleven-step construction and follow immediately with a service insertion, using the same active set. The proposal is thus used before any later proposal is requested. In particular no failure can be counted repeatedly by asking about the same unused number. The gap between guaranteed exact choices is at most 22, including between successive exceptional decisions. Services occur infinitely often. In particular every number allowed for all groups is used, by exhaustion of smaller numbers. Each fixed word disallowed somewhere is eventually illegal. This proves fairness.

Here are explicit size and freshness bounds. Put $L=\lceil\log(t+64)\rceil$ at the start of a decision. A proposal has at most $L+1$ zeroes. Indeed shortening below the leader and taking arbitrary subsets of the remaining zeroes gives distinct earlier values. There are also at most $L+1$ free sites below its leader by the same argument. The claims hold trivially for length one. A service centre has length at most $L+4$, using the density lower bound $1/2$ on powers-of-two cutoffs up to a one-word error. Both kinds of centres have at most $L+4$ zeroes. We keep auxiliary counts at most $L+4$ too. Thus attacks from the last two rows and the free-site bound give proposal length at most $5L+18$. The genuine prefix satisfies the same bounds.

In each auxiliary row take $L+5$ sites of the parity of its absolute time starting at the first such position at or above $5L+24$. Use a leading one above them and choose at most half the sites for zeroes. At least $2^{L+4}$ choices are available by symmetry, so old values and the reserved centre can be avoided. The number of active groups is $O(\log L)$ and hence the zero count is at most $L+4$ for large $L$. This explains the sufficiently long initial prefix. Tags at time distances one and two cannot attack each other because their parities are respectively different and equal. They are beyond interaction with nearby centres and active groups, also across consecutive decisions since $L$ is nondecreasing and changes by at most one there. This proves the claimed induction and length bound $7L+O(1)$. Unactivated groups require no protection.

The density is still exactly $\prod(1-p_i)$. For the upper bound, all but finitely many words pass each fixed initial list of group tests. For the lower bound all words passing every test occur. Each protected group forces a missing site within distance two on all sufficiently late free rows. The disjoint group neighbourhoods give the divergence in item 3.

## Counting the exceptional decisions

For a horizon $N$ count proposals made before $N$. They are distinct, even if the last insertion straddles the horizon. For each proposal all smaller words admissible at **the time it was requested** already appear before $N$, whether or not the request was accepted immediately. These two observations suffice. We never apply greedy minimality to an auxiliary row.

Fix a group of length $3m+4$ starting at $b$, and consider proposals at which it was active. Those of length below $b+3m+7$ cost at most $2^{b+3m+7}$ by distinctness. For all groups activated by $N$ this is $O(\sqrt N\log\log(N+64))$ in total.

For longer proposals delete the bit under the leading one, and take arbitrary erasures at the $2m$ test sources $g\pm1$. All resulting words are already used by the proposal rule. Their union has size at most $N$. With all other bits and the length fixed this union is hereditary on the tested bits, so a uniform member is dominated by independent fair bits there. Indeed the conditional probability of a zero is at most one half by deletion. Failure of goodness increases with the zero set. For independent fair bits the number $B$ of empty tests is binomial with parameters $m,1/4$. Thus
$$
 \Pr(B<m/8)\le 2^{m/8}\mathbb E 2^{-B}
      = \big(2^{1/8}7/8\big)^m.
$$
The shortening without erasures is at most two to one and preserves failure. Therefore at most $2N(2^{1/8}7/8)^m$ long proposals fail goodness.

If both proposal and preceding row miss the group, there are at least $m/8$ free test sites on the proposal. This uses goodness of the row two steps earlier and absence of distance-two sources on the preceding row. After the same shortening, independently insert any subset of these sites. All words produced are smaller and admissible at the request. An image determines the shortened proposal by erasing every group zero, since there were none there originally. Only one deleted bit is unknown. This bounds the number of such proposals by $2N2^{-m/8}$. These two estimates give, for the number $E_N$ of exceptional decisions,
$$
 \limsup_N E_N/N\le
  2\sum_i\left[\big(2^{1/8}7/8\big)^{m_i}+2^{-m_i/8}\right]. \tag{42}
$$
All scheduled services outside exceptional decisions have total cost $o(N)$. Choose $M$ so that 22 times the right side is below $\epsilon$. All other decisions are immediate exact choices. This proves the theorem. $\square$

The 22-step bound is only a convenient absolute constant. The important feature of (42) is that a uniform positive tolerance for the frequency of nonminimal choices, even with bounded gaps between exact choices, cannot by itself enforce bounded recurrent obstruction. The proof uses the entire prior list at each proposal. It still leaves full minimality at every single step as a genuine additional condition.

# A gain close to the square root of the logarithm

**Theorem 17 (intermediate bound, proposed proof).** With absolute $c,\delta>0$ put
$$
 L=\log N,\qquad H=\left\lceil \sqrt L/(\log L)^6\right\rceil .
$$
For all sufficiently large $N$ there are $H$ consecutive indices in $[cL,(2-\delta)L]$ with $C_{N,j}>H$ at **every** index. In particular at unbounded cutoffs,
$$
 D(X)\gg \frac{\sqrt{X\log X}}{(\log\log X)^6}. \tag{43}
$$
This is stronger than (35) for any specified exponent less than $1/2$, however close to $1/2$. It does not assert the endpoint without the denominator.

The proof below replaces the polynomial-loss argument of Theorem 15. We retain that argument as a separate route to a smaller power with fewer requirements on relative counts. Here we pay a small fraction of a comparison distance only once to reduce all large gaps. The input for the initial count is also strengthened. The additional mechanism needed to do this in case I is the following. Unwanted colours can occupy long stretches of the band. If they occur in too many separated blocks of a *covered* band, they supply an alternating set. We first rule out this latter event at the required frequency by allowing both colours in an auxiliary argument. Only then can we treat the unwanted blocks as exceptional in the one-colour argument.

## Setup and sizes

We continue to use the exact finite counters, guards, earlier-word edit and notations of Theorems 1 and 15, with $C=H$. All previous file references are to H, the source collection specified under Theorem 1, or to the other paths identified there. For this section denote the directory by $\mathcal B$ to avoid confusion with the new $H$. Besides the relative test (R) of Restart, we use the following specific earlier arguments.

* ThreePower §1, part of $\mathcal B$/t26, gives at least $c_2L$ disjoint exact pairs of distance three inside $[c_2L,\min(2L,\ell_t)-c_2L)$ at all but $O(N^{1-\eta_2})$ times, for absolute $c_2,\eta_2>0$. This is stronger than the version of all_three used earlier.
* WrongPoint §§3–7 and FrequentLevels §§2–4 in the same directory give the relative tests on blocks, the marker emergence argument and separated two-colour motion. The bounds there with constants depending on a fixed cap are **not** used with a variable cap. We give the needed changes in the estimates below. The unmodified two-marker bound follows from FrequentLevels (1) with $r=2$, since $H=o(j)$.

Assume that every $H$ consecutive indices in the range contain a small index, $C_{N,j}\le H$. Thus the short-word bound of Corollary 1a is $2^{j/2+O(H)}$ through layer $j+105$ for interior widths. We work with $j\asymp L$ and with one of two bands.

* The main band has $n$ small, with
$$
 D=j-n=H^2\lceil(\log j)^{10}\rceil+O(H),
$$
using a downward rounding of $n$ to a small index. Hence $D=o(j)$.
* For the preliminary proof of the upper bound $Q_j\le2^{A j}$ use the full band $n=0$, $D=j$. There are no $S_n$ requirements here. Only type II needs this proof.

Put $v=\lceil\sqrt D\,(\log j)^3\rceil$. Throughout,
$$
 \begin{split}
 H&=O(\sqrt D/(\log j)^5),\qquad H v\log j=o(D),\\
 (H+D/v+1)(\log j)^2&=o(v),\qquad
 (H+1)(\log j)^2=O(D/v).
 \end{split} \tag{44}
$$
The number of protected sites is $O(H)$, with an absolute constant which may include $2^{41}$. All estimates below are asymptotic. Choose constants in any block tests first, then the large absolute cutoff $g_*$ for gap reduction, then the still larger absolute cell size $B$ for counting switches. Only after these choices take $j$ sufficiently large. Constants in lower-order errors may depend on $B$.

## Initial and extremal widths

At a small $J'\in[J-H,J]$, $J=\lfloor(2-2\delta)L\rfloor$, take $\delta<c_2/4$. By Visible §1, at a positive fraction of the inputs there are actual markers within $O(\log j)$ of every centre of $S_{J'}$, taking starts inside $[0,J']$. Here and just for this assertion $j=J'$. Use a union bound, applying the visible test to windows on the inner side of the endpoints and removing short inputs. Markers of both parities give I, since the two endpoint markers are far apart and any additional marker is far from one of them. Otherwise move all markers to their assigned centres in parallel by first outputs and expand them to guards. One may use the nearest start of the right parity and oscillate by one at arrival. All same-colour prescriptions are compatible. With their starting positions fixed, this costs $O((H+1)\log^2 j)$ bits including inversion and the original selection. All comparisons are against $N$ here. Short inputs and the two time boundaries cost negligibly. The final family still has size $N^{1-o(1)}$. **Now** apply ThreePower. Its exceptions do not exhaust the family. For either final parity there are linearly many actual wrong sites below $J'$, of which only $O(H)$ can be close to the centres. This gives
$$
                    Q_{J'}\ge N^{1-o(1)} . \tag{45}
$$
We do not try to follow a particular wrong point through these edits.

The full-band proof of the cap is given below, using only smallness of its own layer. With this cap and (45) the selection leading to (38) applies without change. Choose $c$ after the absolute constant $A$ in the cap. On the main band use the resulting $j,Q$ and $r>1/2$. Costs of order $O(D)$ will be $o(j)$ here, including when the implied constant is extremely large. Choose a small $i_0=j-D/4+O(H)$ below $j-D/4$. A family guarded near zero with an opposite marker at a start between 30 and $i_0$ contributes to $Q_{i_0}$. If the start is close to zero and we need to exclude it, the proper marker near $n$ is available once that centre has been protected. Thus with both of these guards the cost of excluding opposite markers through $i_0$ is at most
$$
 Q\,2^{-D/8+O(H)}. \tag{46}
$$
In the short preparatory step before protection we use only the separated pairs. Removals at $n$ are even smaller.

Choose I if its total count at $j$ is at least $Q2^{-D/1000}$. Otherwise choose II, where the entire I count can be removed at this last price. In the full-band cap argument the I count, including starts in the margin through $j+20$, is at most $2^{A_0j}$ for some absolute $A_0$. Indeed move both starts to the standard pair by the bounded-cost simultaneous shifts and apply FrequentLevels (1). We argue by contradiction from a type II family of size above $2^{Aj}$ with $A$ sufficiently larger than $A_0$ and all subsequent fixed costs per column. There is no maximization in the full-band proof.

## Installing the lower guards and a coarse covering

We spell out the two uses of selection on windows of length $v$. At either use the initial mass $M_0$ is the count of **all** long inputs of the starting type, including the guards required when that use begins. We can keep the starting orientation variable and specify it at the cost of a factor two. Each current list has $O(H+D/v+1)$ assigned sites or markers. The lists require only free positions and, for II, a compatible free wrong site. In a batch, transmit the list on both available outputs as in the proof of (5). In I the distinguished pair is preserved as a pair of opposite colours. In II keep a wrong site of the current wrong parity, using $Z$ if $V$ is empty. Exclude an output if the imposed guard at $n$ and the new point would count in $Q_n$. As usual we may record the site for $O(\log j)$ bits. The two-output tree and actual successors are those in the proof of (5).

For a window not yet served the relative test is (R) in Restart §2 with the list cost replaced by $O((H+D/v+1)\log j)$. Specifically, one loses a fraction bounded by
$$
 2^{O((H+D/v+1)\log j)-c_3 v}
$$
of $M_0$, plus the short errors with the same positive cost in the exponent. To see the first factor, in each auxiliary edit install the positive list and omit all trials meeting its assigned bits. Record the list and the old assigned bits, including the wrong point where appropriate. Every long edited word still belongs to the starting type. The number of trials omitted is $o(v)$ by (44). The linear exponent follows from the fixed-depth, fixed-tolerance version in Third §6 and Restart §2, not the $v^{3/4}$ version. Both the changes per node and the fraction of excluded local trials tend to zero. There are $O(\log j)$ successful batches, each of depth 1200, since each serves a fixed positive fraction of outstanding windows by the averaging argument after (5). The inverse cost over all paths used and all choices of assignments, including any selection of a positive fraction of roots, is $O((H+D/v+1)\log^2 j)=o(v)$. Hence the bound relative to $M_0$ suffices throughout one use of selection. A specific marker is carried with at most unit drift per step, in particular with total drift $O(\log j)$. We always have a positive fraction of $v$ actual markers to choose from in a newly served window. We give the starting types in detail to account for the two different values of $M_0$.

**First use, main band only.** In I start with all I inputs. Specify the original pair and begin with a low window as in Theorem 1. The highest start of the original pair is above $i_0$ after removing $Q_{i_0}$. Move both left in a first output, reflecting at zero if needed. If the high start was only just above $i_0$, falling below it counts as a removal. At the end of the low window keep a well-separated low marker and the distinguished marker opposite to it, which again must be high. Subsequent shifts preserve this two-marker type with the upper start at most $j$. For II start with all type II inputs. In both cases select markers near the centres of $S_n$ with the windows of Theorem 1, using the low marker or the guard of zero for very small centres. All required lower markers have the proper parity by the low separated pair exclusion. The total prices for selection are $o(v)$ measured from the respective starting masses. The short and pair-count exclusions fit (46) or the II bound, as applicable.

Move the selected markers to these centres and guard them. In I use the ordinary edit, reflecting the high pair near $j$. In II use the transfer of Profile (11) with $L_{\rm act}=j$ as in Theorem 15, with the cost from the R2 Activation audit. The simultaneous approach, return to a reached centre and successive expansion cost $O(v+H)$ steps. Each costs $O((H+1)\log j)$ bits, a total $o(D)$ by (44). No grid is being carried at this stage. We thus have the $S_n$ guards. In II the wrong point can be required above $n+14$ by removal of $Q_n$. In I retain an opposite marker in $(i_0,j]$, removing $Q_{i_0}$ if necessary. This ends the first use.

**Second use.** Start afresh with all inputs with the guards now obtained and with the specified type. In I the additional requirement is some opposite marker in $(i_0,j]$. In II keep $S_j$ and the distant wrong point. In the full band this just means the original type II count. At this use the relative estimates refer to this new mass. At every shifted list all the required guards persist. In I reflect the high marker within $(i_0,j]$ and stop before its window. Use a grid of length-$v$ windows spaced by $4v$ between $n$ and the upper endpoint, omitting a margin of $5v$ on either side. The grid in I can be fixed after specifying the high marker. In a first output during this selection keep that marker within one of its original start by oscillation. The windows are mutually separated even after all drifts. In II no opposite marker in these windows is allowed, and the selected markers avoid the wrong point. In I keep the grid until the first opposite marker in its order, including this marker, forgetting everything above. If there is none, keep the old high marker. Let $b_0$ denote the selected high start. By (46), $b_0>i_0$. This yields gaps $O(v)$, with the required guards still installed.

In I choose a single small counting layer $k\in[b_0-H,b_0]$. For each integer $H+2\le m\le 2^{14}H$, move the high marker to $b=b_0-2m$, keeping the opposite run through the last site of its parity at or below $b_0+2$. This uses the first-output motions of Theorem 15, with the same initial proper grid, maintaining guards at $S_n$ but without requiring the full prefix. Clip the proper starts at the current upper start minus 13. The price is $O(H(H+D/v+\log j))=o(D)$. Subsequently the upper start oscillates between $b,b-1$ on first outputs and stays put on second outputs. We will apply a separate argument to each $m$. All start with the same orientation when the upper start is $b$. There are no cross-path multiplicity charges since only the final words will be counted together.

At the end we have mass at least $Q2^{-D/1000-o(D)}$ in I and $Q2^{-o(D)}$ in II, or $2^{Aj-o(j)}$ in full-band II. The physical gaps of the proper starts are bounded by $100v$. In I count the distance from the last proper start to the moving cap as a gap, using the cap as a virtual endpoint. In II measure the gaps along the whole band through the upper guard. The full-band case has the zero guard at its lower end.

## A reduction with an arbitrarily small proportional cost

We give a common accounting lemma for three forms of gap reduction, all using the band parameters (44). The initial gap parameter is at most $500v$, and we may start at this larger bound in all three. Constants in the estimate below are uniform for these initial bounds. There are fixed guards of total size $O(H)$, which are kept at every ordinary edit. In all cases a first output flips the proper parity, a second output keeps it. The left guard is the one at $n$ (at zero in the full band). In the main band the other $S_n$ guards below $n$ are carried too.

1. In II keep a compatible wrong point and both endpoint guards. Use all proper marker starts compatible with the point in the band, including the end guards. Require maximum gap at most $g$. If the point lies below $n+15$ in the main band discard via $Q_n$. Opposite markers in the band count as exceptions by I, since they are far from one of the guards at $0,j$.
2. In mixed reduction keep a **separated** covering by either colour, through a right endpoint $b_0$ with $b_0-n\asymp D$. Separation means that starts of different colours are at least seven apart. Prescribe $O(\log j)$ well-separated starts, called landmarks, between the endpoints, as well as a marker at $b_0$ or $b_0+1$. The landmarks and the right marker all oscillate together by one to the right and back. Here $g$ can be taken to be the covering radius, meaning every site in the band is within $g$ of a start. Only the left guard and the guards below it are required. Opposite starts near the left guard are excluded by (46).
3. In pure reduction for I keep the prescribed opposite run at the top, and use only proper starts up to the cap, with the maximum-gap convention just specified. In this application we will prove a bound for the number of blocks containing clean actual markers of the unwanted colour, with an exceptional count specified below.

In each case the number $s_g$ counts all long inputs with an appropriate prescription, including orientation and at most a bounded number of phase flags. Choices of witnesses such as the wrong point can be made deterministically, and recording one point costs $O(\log j)$. No past of an input is prescribed. In the mixed case we fix the landmarks in advance. In pure I fix the target and the two possible positions of the moving cap. In II a marker at $x$ is compatible with a wrong point if both $x,x+2$ are at distance at least three from it. Maximum gaps at the ends are measured using the actual guards where required. We can retain a guard in its entirety outside the working interval as it has only bounded width. The high opposite run in pure I lies beyond its working interval. For the mixed covering one may include the exterior guard starts and the right marker just beyond the band. The two end markers cover the boundary so that starts farther outside are never needed.

Let $E$ bound the number of indices discarded at one test, including short inputs or outputs, boundary errors and the forbidden events specified for the application. We may enlarge it by a polynomial in $j$ for the choices of tests. For any fixed $\theta>0$, choosing an absolute $g_*$ sufficiently large gives
$$
     s_{g_{\rm in}}\le 2^{\theta D}(s_{g_*}+E),\qquad
                  g_{\rm in}=\lceil500v\rceil+O(1). \tag{47}
$$
In (47) we may additionally specify the surviving bounded-gap list at the right side, replacing $s_{g_*}$ by the mass for one such list. The cost of that last selection will be included in $\theta D$. We will use $\theta=10^{-5}$. The cutoff $g_*$ can be increased further.

### Geometry in a batch

Use $T=\lfloor g^{1/4}\rfloor$, $K_0=1200$ and $M\asymp D/g$ successive blocks of lengths between $g/20$ and $g/8$. The bounded oscillation of an endpoint can be handled by treating the last two blocks as special. A block is poor if it has no usable clean actual marker in its interior, with the usual nine-position window entirely inside the block. In mixed reduction we instead require a sufficiently large **absolute** number of clean markers to declare it nonpoor. Below we explain the marker selection for that case. We may count any block meeting the fixed assignments, the ends, the moving point, or the extra erasures as special. Their number is $O(H+\log j+1)$. Special blocks need extra edits even if nonpoor.

For the single-colour tests, keep the extreme admissible starts of every poor or special block and of both neighbours, and all required protected runs. Elsewhere a clean actual marker of the required colour can be used without overwriting it. The retained markers still have the property that any gap at least half the current bound was a gap in the input. Indeed it crosses a whole block, and every completely crossed block must have been empty of admissible starts. Its two neighbouring blocks contributed their extremes. Include the virtual end in this argument in pure I. The bound being used never drops below $3g/4$ during the batch.

In II both the movement and the branch flag are exactly those in WrongPoint §§3–4. A preferred step is $G$ if $V$ is nonempty and $Z$ otherwise. A nonpreferred step uses $Z$. In three consecutive preferred steps the upper bound on the gap drops by two, using the candidate correction described under Theorem 15. To make clear the convention for starts, a pair with start $x$ has its right shift spoiled only at $a=x+5$ and its left shift only at $a=x-3$. A single $a$ delays at most one long gap. Additional markers found after a step can only improve this bound. In the few-candidate case on a preferred first output, the extra erasure at the immediately following edit costs $O(\log j)$ bits. The case $1\le |V|\le2$ cannot then recur immediately, by $E_{40}(j)$. In the second-output step for $V=\varnothing$, advancing into a long gap by two works as in Theorem 15. During this computation the guards persist, including through a nonpreferred step.

In pure I use $G$ as the preferred output and $Z$ as the other one. In $G$ carry both shifts where possible with the specified cap. For a gap between starts this reduces large gaps by two. At the right boundary the cap moves by a unit and returns after two preferred steps. The shortfall decreases by at least two in two such steps if still positive, because the rightmost start advances when uncapped. In $Z$ both colours survive. All requirements hold again with the same or a smaller bound. The starts of the upper run are sufficiently separated for these steps.

For mixed reduction use the construction of FrequentLevels §§2–3. In every poor block take up to two starts from the original separated covering sufficient to cover the block at the current radius. More explicitly, use the extreme interior starts when the block has any. Otherwise consider the nearest exterior start on each side and retain it only when its radius ball intersects the block. The discarded starts cover no point of the block. In a block with starts, one inside suffices because the block is short. Include the landmarks and guards. For the nonpoor nonspecial blocks select one clean actual marker separated from those assignments. Only a bounded number of selected representatives from the poor blocks can be within six of that block. Indeed each such poor block lies within the current radius plus the lengths of two blocks and supplies at most two representatives, by the intersection requirement. The fixed landmarks touching the neighbourhood are handled as special, along with the entire guard where necessary. We can use an absolute threshold, for instance $2^{16}$ clean markers, on the ordinary blocks. Distinct interior windows from different blocks have starts separated by at least nine. Special blocks can just use their representatives from the original covering. At an edited marker with start $x$ clear the opposite colour throughout $[x-3,x+5]$. An opposite marker at separation at least seven has both sites outside this window. These prescriptions are simultaneous even if nearby starts of the **same** colour are selected. No same-colour neighbour needs to be erased. The clean nine-site tests on unedited blocks certify more than this required absence of interference.

On the first preferred step of the mixed reduction retain every right child and the left children except when their parent has another parent seven positions to the left. On the next preferred step interchange right and left. These rules preserve separation and the required oscillations, while decreasing the radius by one. For example, when a left child of $x$ is lost, the start $x-6$ is present from $x-7$. A point to the left at distance $g'$ or $g'-1$ from $x$, for current radius $g'\ge8$, is covered by this substitute. Closer points on the left are covered by the right child. In the reflection use the same calculation with directions reversed. The lower guard transmits every required child since there is no nearby opposite start. At the upper boundary the required right marker covers the endpoint and permits clipping. The second output keeps the same starts and radius. This proves the claimed geometry also with both colours.

### Relative counts and exceptional blocks

We give the parameter check in (47) in detail. It is important that $H$ may exceed the number of trials in an individual block. Let $b$ count poor blocks. If a desired clean marker already exists and is retained without changing its bits it need not be specified in inversion. For changed blocks, record the poor-block list, the representative starts there and in the neighbouring blocks, the old bits, the phase and the branch. All choices for the special blocks can be recorded separately. Thus the inverse count for one step is at most
$$
     2^{O((H+1)\log j+(\log j)^2)}
                    \binom Mb(C_4g)^{C_4 b}. \tag{48}
$$
Constants in the term $(\log j)^2$ may depend on the final cell size $B$. In the pure application $O_B(\log j)$ additional blocks may be declared special at each individual node and included in that term. They are specified by their locations. The main constant $C_4$ is absolute and independent of $B$. The same bound with $b=M$ and an enlarged constant gives the crude path cost per step, sufficient for discards. All of these counts are counts of preimages of an actual time: a given child and step type specify $u$, hence the entire edited word.

Here is why concentrated guards do not invalidate the local tests. At each node mark as untested the blocks in which more than $g^{1/4}$ assigned or changed sites meet the block and its adjoining test windows. One can count separately the sites forced along the path and the auxiliary ones forced to preserve the positive conditions in an insertion or deletion test. Apart from $O(1)$ sites per block, there are $O(H+\log j+1)$ such sites in total, counted with bounded overlap. The number of heavy blocks is therefore
$$
 O((H+\log j+1)g^{-1/4})=o(Mg^{-1/4}), \tag{49}
$$
by $M\gg D/v$. The special blocks of a moving point and the edges can be untested too. Even $O_B(\log j)$ additional exclusions fit (49) in the sense of its right-hand little-oh, since $M/g^{1/4}\gg D/v^{5/4}$. A block need not be made untested just because one protected position is present. In particular (49) is not an estimate obtained by spreading the centres uniformly. The change budget on the other blocks is $O(g^{1/4})$, with constants fixed before $B$.

Apply the relative insertion and erasure estimates of WrongPoint (7) (or FrequentLevels §3 for mixed covering) to the remaining blocks. For failure on at least $l$ tested blocks, the bound is
$$
 (s_g+E)\,2^{O(M\log g+(H+1)\log j+(\log j)^2)-c_4 l g^{3/4}} . \tag{50}
$$
We recall why these are relative bounds. In the test shortening pin the extreme starts of each occupied block of the current list, the guards, compulsory opposite run or point and other prescribed starts. In mixed covering use the covering representatives. On any given block a retained start covers its interior and the extremes preserve the exterior extent of coverage. The assignments describe a positive witness for the *same* $g$ test in the earlier actual row, unless it is short. The auxiliary edits may ignore all other requirements on that row. In particular a ban on unwanted markers at other places is never a membership condition of $s_g$. Encoding this list and overwritten bits has the first cost in (50). In a tested block omit local trials meeting the assignments. The remaining estimates are exactly the bounded-pattern insertion and erasure tests of LevelsTime §5 with $O(g^{1/4})$ local changes, as used in WrongPoint §§5–6. Over $l$ blocks the gains multiply by using disjoint internal trials. Choice of blocks and tests costs $2^{O(M)}$, already included. The horizontal limiting argument for emergence does not change, since the affected fraction in a tested block tends to zero as $g$ increases. A bounded shift at the edge can be absorbed in the omitted trials. If only $Z$ is available in II, the empty $V$ supplies the extra one-child case of WrongPoint §6.

For clarity, these tests are used on full classes, not iterated on a prescribed small fraction of a class. Start a tree of depth $T+K_0$ at every input counted by $s_g$ and carry the indicated upper bound, changing it by two after each disjoint triple of preferred transitions. For every current witness the original $g$ still qualifies. If an exceptional index is met we may discard the entire root with the crude inverse cost of its path. By (48) the exponent of the crude count through the tree, including choices of paths, is
$$
 O\big(T(M\log g+(H+1)\log j+(\log j)^2)\big).
$$
For $l$ of order $Mg^{-1/4}$ the saving in (50) has order $Mg^{1/2}$. The ratio of the first crude term to this is $O(\log g/g^{1/4})$ and that of the last terms is $o(1)$ uniformly, by (44). Thus as in WrongPoint (8), after removing at most $s_g/2$ roots and
$E$ times the crude inverse factor, at every node at most $O(Mg^{-1/4})$ blocks fail or are untested. This includes the exclusions in (49). For a test accuracy needed for emergence take the threshold $g_*$ sufficiently large.

For the averaging step take a preferred transition with probability one half and $Z$ otherwise. As in WrongPoint §7, in a tested subtree of depth $K_0$ some descendant has a positive proportion of clean markers on the given block. A path reaches such a descendant with probability at least $2^{-K_0}$. On continued successful tests the supply persists above $g^{3/4}$ for $c_5\log g$ steps, by the local persistence estimate. In pure I the blocks with unusable colours are counted as untested, with the bound established below. At a given time the last $c_5\log g$ steps and their depth-$K_0$ subtrees can spoil at most $O(2^{K_0}M g^{-1/4}\log g)$ blocks in expectation. On disjoint $K_0$-step trials without such a failure, the probability of continued absence decays geometrically. Including the first $O(\log g)$ steps, the expected sum of the numbers of poor blocks is $O(MTg^{-\delta_1})$ for some absolute $\delta_1>0$. This argument uses a conditional trial bound at every node, not independence of the masks. With positive probability one gets both $O(MTg^{-\delta_1})$ total poor blocks and at least $\lfloor T/100\rfloor$ all-preferred triples. The latter follows from the binomial tail on the independent branch coins.

By (48) and $\binom Mb\le(eM/b)^b$ the comparison with the next full class, $g_-=g-2\lfloor T/100\rfloor$, thus costs at most
$$
 O\big(T((H+1)\log j+(\log j)^2)+MTg^{-\delta_1/2}\big) \tag{51}
$$
bits on the main term. This includes the fixed-factor losses and coding the path. On a dyadic scale $G\le g<2G$ the sum of $T$ is $O(G)$ and $M=O(D/G)$. Hence the sum of (51) is
$$
 O(v((H+1)\log j+(\log j)^2))+O(D g_*^{-\delta_1/2}).
$$
The first term is $o(D)$ and the second can be made smaller than any fixed fraction of $D$. Each crude error exponent is separately bounded by $o(D)+O(D\log g/g^{3/4})$. Errors are added with at most the preceding product of the main factors, not multiplied together. The number of rounds is polynomial in $j$. Continue down to a fixed cutoff, allowing a bounded factor of two in its definition. A last specification of at most two representatives per block and the compulsory positions costs $O(D\log g_*/g_*+(H+1)\log j+(\log j)^2)$ bits. This proves (47) by choosing the fixed cutoff large enough. In particular neither $\log j$ nor the number of assigned centres multiplies the principal term $MTg^{-\delta_1/2}$.

## Completion at a fixed gap bound

On the main band suppose the surviving family is of size at least $Q2^{-D/20}$ and the prescribed list has been fixed as in (47). Discard $Q_n$ and perform the reset of Theorem 15. When installing the list leave all wrong zeroes below $n$ absent, clearing the neighbourhoods of the guards there. For mixed reduction discard (46) before this edit, so the first opposite upper start is well away from $n$. The extra inverse cost of the pins in the upper band is $O(D/g_*+H+1)$, accommodated by increasing $g_*$. At the first output the transmitted guards exclude all candidates near $S_n$ and we remove $Q_n$ again. On the second output the entire proper prefix through $n+12$ and the prescribed markers are free, by the isolated-site and guard arguments already proved. Note that $Q_n\le Q2^{-rD}$ and the loss through these removals can be kept below $D/10$.

Now use a bounded number of dense steps (6), with $D$ in place of $D_2$ and the auxiliary widths chosen small. Each costs a constant multiple of the current loss plus $D+O(H)$. Any fixed number of steps fits, since $D=o(j)$. The constants may depend on the previously fixed cutoff and the cell size. We emphasize one extension of (6). In the band we may transmit *any specified shifted children of separated markers*, so long as the assigned children for the next step are themselves separated and the first band near $n$ remains of the prefix parity. Indeed in the first shortening, above $n+12$ install exactly the union of the parent markers, clearing the unused sites through $j+25$. No opposite colour spoils a child of a parent seven or more starts away. The intervening strip still has the same Fibonacci choices. The old wrong mask still has at most $H2^{D+2}$ possibilities by the layer-$j$ argument in (8). At the second shortening install the chosen separated children above the strip. Each of their sites is isolated and survives. The old wrong mask of that second edit is empty below $n$ by the same guard and dense-strip exclusions as in (6). The arguments near $n$ use a fully prescribed guard, adjoining the filled prefix, so no transmission in this step presupposes a free prefix on the intermediate row. This is the only extension needed for mixed reduction.

In II start with the actual proper runs thus prescribed and apply (7). Use physical gaps between proper *sites* for this paragraph. Their initial maximum is $O(g_*)$. At a maximum at least ten, at most one gap at that maximum survives a first step. Using the 19 candidates established at that step, the next chosen point can avoid spoiling the surviving gap. No gap below the maximum can increase to it, since the only increases are from six to eight. Thus we reach maximum at most eight in a bounded number of steps. On the next first-output transition an eight can survive only by spoiling and a new eight can arise only from a six with its obstructing midpoint. At most one such event in total is possible, since the obstructing point is strictly inside that gap. Thereafter (9) gives at most one candidate for the next first output, a contradiction. This is also a bounded-time alternative to the geometric sum in (11).

For full-band II in the cap proof there is no reset or entropy strip. Each terminal edit can just install the whole prescribed pattern and wrong point and clear all other sites through $j+25$. This costs $O(j)$ bits per edit. The same 19-choice test applies by the definition of $E_{40}(j)$, with the usual short and time-boundary exceptions. The bounded number of steps thus costs $O_{g_*}(j)$. Choose the absolute $A$ in the cap larger than this coefficient plus $A_0$ and all earlier linear costs. This contradicts the assumed initial count. Thus the proof of the cap is independent of (38), (45) and the main-band conclusion.

## Why many alternating landmarks are impossible

Fix one of the case I targets, and choose a large even absolute $B$ with $B>10^6(g_*+1)$. Write $l_*=\lceil4\log j\rceil$. Consider long inputs with the lower guards and a proper covering as in pure I, gaps at most $100v+O(1)$ or, more generally, $500v+O(1)$, including the upper run. Suppose in addition there are $l_*$ alternating free marker starts, separated by at least $10B$, in
$$
                [n+10B,k-10B].
$$
We claim the count is less than $Q2^{-D/40}$.

Otherwise remove (46) and freeze the starts and parity data at cost $O((\log j)^2)$ bits. A marker of the upper run at $b_0$ or $b_0+1$ can also be fixed. Take the union of the original covering markers and the landmarks, removing earlier starts conflicting with a landmark. The conflict neighbourhood is bounded. The landmarks replace those starts within distance six, so there is a separated covering with radius at most the old bound plus a constant. The lower guards remain, since an opposite start near them was excluded. The right landmark and the oscillations in (47) may start on either phase by recording the initial choices. Equivalently, if the right marker is at $b_0+1$, begin with a left shift, giving the other landmarks the same displacement. Its position and theirs then alternate between these two lists. The covering radius can start at $+10$ above the pure bound in this auxiliary application.

Apply mixed (47). Its exceptions are only (46), short inputs and the ends of the time interval. No assumption excluding I at width $j$ is used. Even after the loss and fixation in (47), we have more than $Q2^{-D/20}$ inputs. Remove (46) once more. Reset and use the mixed completion just proved. In particular at the start of completion we have a fixed covering of bounded radius near all the landmarks and across the band, with all the prescribed landmarks still present up to a common unit displacement. All starts in $[n,i_0]$ are of the lower parity.

Here is the switch count, including a way to handle landmarks not placed at regular grid centres. Keep the landmarks and add centres in $[n+2B,k-2B]$ until their mutual separation is at least $B$ and their list is maximal subject to that separation. Adjacent centres are at most $2B+2$ apart, and the distance to either endpoint of $[n,k]$ is at most $3B+2$. At an added centre use a representative marker within the fixed covering radius, and at a landmark take the prescribed marker. We have starts with spacings between $B/2$ and $3B$, with the first and last within $4B$ of the ends. Their colours change $t\ge l_*-1$ times. The initial stretch has the lower colour, for a distance tending to infinity from $n$.

At each change, independently choose an even cut in the interval of radius $B/10$ about the midpoint of the two consecutive starts. There are at least $B/12$ choices. Between cuts, fill all starts of the respective colour, beginning at least five columns after a cut and ending at least six columns before the next one. At the two exterior boundaries use the prefix and end at $k-3$. Every original representative is inside its run. Each target start can be reached from a representative of its run by a walk of even length $16B$ with unit steps, staying in the interval of that run. Indeed the distance to the nearest representative of the run is at most $6B$, is even and the interval contains space for any necessary backtracks. Keep paths near $n$ above the guard by taking the prefix itself as the source for positions through $n+12$, and connecting to the first representative over the next $4B$ columns. In more detail one can keep the full prefix and an additional start of its parity at the last available position at or below $n+10$, and assign walks from this start or the first representative to all intervening target starts. Reflections there can take place inside the first interval. The union of the walks at a given step is separated from every opposite-colour walk by at least eleven columns. Use the mixed dense steps for each fixed choice of cuts. The constants in the inverse costs are independent of the number of cuts. The final events can be produced separately for every list of cuts from the same initial family.

At each final event there are at least $\lfloor k/2\rfloor-10(t+1)$ available starts, including the proper prefix. In a layer-$k$ word demand a zero at the first available start of each new run and otherwise choose any subset of the available starts for zeroes. The first zero of the new colour in the corresponding fixed midpoint window, for example of radius $B/6$, determines its cut, since it is five or six columns beyond the even cut according to its colour. No other change occurs in that window. All these words have occurred by minimality. Thus their number is at least
$$
       2^{\lfloor k/2\rfloor-10-11t}(B/12)^t
                  > H 2^{\lfloor k/2\rfloor}. \tag{52}
$$
This contradicts smallness of the **same** layer $k$, proving the claim about alternating landmarks.

## Unwanted colours and completion of case I

We now justify applying pure (47). At any node of the reduction the proper starts give a covering with gaps at most $g$ between the guards and the virtual cap. A block containing a clean actual marker of the other colour supplies such a free start $x$. We show that, except for the just excluded inputs, only $O_B(\log j)$ of the blocks need be set aside for unwanted colours. Blocks entirely beyond the cap are outside the test, not part of this count.

Set $R=20(B+g)$. Ignore a margin of $5R$ at each end of the proper working interval, taking also a margin of $5R$ below the counting endpoint if it intervenes. This costs $O_B(1)$ blocks since $g\ge g_*$. From more than a sufficiently large constant times $(1+B/g)\log j$ remaining blocks with the wrong colour, greedily extract $\lceil l_*/2\rceil$ such starts $x$ separated by at least $5R$, since a neighbourhood of that size intersects only $O(1+B/g)$ blocks. For each one take a proper start in $[x-2R,x-R]$ from the current covering. The two starts in each pair and successive pairs have separation at least $10B$, with both endpoints in the interval for the landmark claim. We can truncate to the first $l_*$ of these alternating starts. This was the excluded event. The same argument applies at intermediate nodes, using the current shifted high run and its cap. Thus we may mark all remaining wrong-colour blocks as special and untested. Their number fits (48)–(50), and their locations can be recorded at each step. This argument uses a separate upper bound for the occurrence of alternating landmarks **before** the one-colour reduction, so it does not assume the conclusion of that reduction.

We can now apply (47) in all cases. For II on the main band the discarded count at each node is at most a polynomial times $Q2^{-D/1000}$ plus short errors. The starting count is $Q2^{-o(D)}$. The reduction and fixation with $\theta=10^{-5}$ fit before those discards. For pure I the starting count is at least $Q2^{-D/1000-o(D)}$ and the discarded count at each node is bounded by the landmark claim, (46), and short errors, up to polynomial factors. This leaves the required mass at the bounded-gap stage for each target $m$ separately. Full-band II and the absence of a terminal configuration for main-band II have already been proved.

In pure I after reset, within a bounded number of (6) steps the prefix reaches the cap at $b-11$ in terms of **sites**. Every $G$ fills both inward children of the proper runs, reducing the remaining gaps, and the last edge advances until it meets the oscillating cap. Use a last step if necessary so that the upper start is $b$ rather than $b-1$. The upper run reaches the last required point below $k$. The orientation is identical at all these terminal events, since $b$ varies by even amounts and a change of orientation accompanies every change of parity of the upper start. As in Theorem 15 count at least $2^{\lfloor k/2\rfloor-10}$ words per target by prescribing its lowest wrong zero. More than $2^{12}H$ different targets give disjoint families, impossible at $k$. This concludes the proof of Theorem 17. $\square$

**Status and losses.** The argument depends on the earlier quantitative tree tests and on ThreePower. It does not derive (43) from the numerical frequency of any event. The most sensitive new comparisons are the relative tests with concentrated assignments in (49)–(51), the two different starting masses before and after lower protection, and the order in which the mixed reduction and the single-colour reduction are used. The six powers of $\log L$ in the choice of $H$ leave slack in (44). The exponent six has not been optimized. Nothing in this proof converts a finite-layer excess into recurrence of all the masks counted in that layer.

# Removing the iterated-logarithm loss

**Theorem 18 (endpoint in the comparison argument, proposed proof).** There exist absolute constants $c,\delta,\zeta>0$ such that at every sufficiently large $N$ some $H$ consecutive indices in $[cL,(2-\delta)L]$ all have $C_{N,j}>H$, with
$$
          L=\log N,\qquad H=\lfloor\zeta\sqrt L\rfloor.
$$
Consequently
$$
             \limsup_{X\to\infty}
          \frac{D(X)}{\sqrt{X\log X}}>0. \tag{53}
$$
This strengthens (43). The constants are ineffective for the observed range. In particular we are not claiming a gain at $X=2^{22}$.

We give the changes to Theorem 17 in detail, keeping the previous version because it avoids a tight choice of constants and uses the simpler full-class argument during preparation. There are four changes. We use a small **fixed** relative band at the final comparison. Within preparation only, a local change of the starting list is permitted when it gives sufficient extra mass. We price the transfer which guarantees many choices only at the boundedly many steps where it is necessary. Finally, prescribed guards of a common parity do not require a separate pair of recorded extremes per guard at each step of the main reduction.

## Scales and order of choices

Argue from the absence of the indicated run as before. Use the same short errors, the same definition of $S_i$, the same starting width and (45). In particular $C=H$ and $H\log^2 L=o(L)$. Put
$$
 \begin{split}
 D&=j\quad\text{for the cap},\\
 D&=\sigma j+O(H)\quad\text{on the main band},\\
 v&=\lceil K\sqrt D\rceil,\qquad
 A_v=H+\lceil D/v\rceil+\lceil\log^2 j\rceil .
 \end{split} \tag{54}
$$
Here $K$ denotes a new large absolute constant, not the number of centres in Theorem 1. The main-band rounding selects a small $n=j-D$ just below $j-\sigma j$. We will ensure $H\le\beta\sqrt D$, with $\beta>0$ as small as needed after choosing $K$. Thus
$$
 A_v/v\le \beta/K+1/K^2+o(1),\qquad
 H v\le(\beta K+o(1))D,\qquad
 H/(D/v)\le\beta K+o(1). \tag{55}
$$
Two types of slack will be used. The cost $O(A_v\log^2 j)$ is $o(D)$ with all constants fixed. A cost $O(Hv+H^2)$ can be made smaller than any **fixed required fraction** of $D$ by taking $\beta$ small. The constants for these assertions will be independent of $\sigma,c,\zeta$.

Here is a noncircular order of choices. Fix the initial top margin, the slope $r$ in (4), a positive $\eta$ as there, and the prescribed fractions for the case split and exceptional counts in Theorem 17. First take the fixed accuracies for the finite tree tests, the large cutoff in (47), and the large cell size $B$ in (52). The extra terms depending on $B$ below are lower order for fixed $B$. Fix $K$ large enough for the local tests and then $\beta$ small enough for (55) and the desired total loss. The cap needs only the full-band parameters, and its terminal coefficient is independent of the lower limit in the choice of $j$. Choose the cap exponent, then $c$ using (38). Only now choose $\sigma>0$ sufficiently small to allow the bounded number of dense steps at the end of the main-band argument. Finally take $\zeta>0$ so small that $H\le\beta\sqrt D$ in both bands at every relevant width. One may require $\zeta<\beta\sqrt{c\sigma}/10$. All limits below are taken after those choices.

## A list of known positions during selection

In both uses of window selection in Theorem 17, work with the unrestricted initial mass $M_0$ for that use. At each successful stage keep a **specified** list $L'$ of the same kind as in (5), using all long inputs with those positive requirements and with an admissible point in II. Write $M(L')$ for this count. An initial fixing of parity and a bounded number of starts costs $O(\log j)$ bits. Every admissible list must still impose the starting type for its own use, so its count cannot exceed $M_0$. An opposite pair near the left end in I is ruled out only as an error, not by requiring absence in a list.

There are $O(A_v)$ prescribed positions and windows. In a tree of depth 1200, old specified starts move by at most 1200. Recording the vector of their movements costs $O(A_v)$ bits. All locations relative to that vector are known. One wrong point or its new choice can always be recorded in $O(\log j)$ bits. The auxiliary shortened inputs used in the test at a node satisfy exactly the corresponding displaced positive list, except for short errors. The test (5) with this list therefore costs $O(A_v)$ bits, with a linear saving $c_3v$. Changes and omitted trials at any window number at most a constant times $A_v$. The fixed-accuracy version of the emergence test explicitly allows a sufficiently small fixed fraction of changes, as proved in Restart §2. By (55) both this fraction and the ratio of the path cost to $c_3v$ can be made sufficiently small.

Before each batch consider all allowed displacements of the existing list within the depth bound, leaving the targets fixed and respecting the endpoint rules. Only lists of the current type are admitted. If a displaced list has mass greater than $2^{A_v} M(L')$, replace the current list by it and start the batch anew. Otherwise the relative loss on testing all nodes and all windows is at most
$$
                 2^{O(A_v)-c_3v}
$$
apart from the usual short, time-boundary and pair exclusions. The constant includes the union over the $2^{O(A_v)}$ vectors and branch paths. A displacement outside the admitted type is not silently discarded. At the lower threshold $i_0$ it is counted by the separated pair bound, and at the upper endpoint we prescribe reflection. In II all the guard, point and shift requirements are those of (5). As in Theorem 17 we do not require a guarded centre at $n$ before it has been obtained.

A successful tree therefore serves a fixed fraction of the $u$ outstanding windows at cost $O(A_v+u\log j)$ bits, including the specification of newly acquired positions. This estimate does not include $u\log j$ in the cost of the tests *before* selecting the new positions. The number of successful batches is $O(\log j)$ and the sum of their outstanding counts is $O(A_v)$. Since $M_0$ bounds all the list masses, every restart gains $A_v$ bits and there can only be $O(\log j)$ restarts, including at a partial stage. Total losses are $O(A_v\log j)=o(D)$ and drifts are $O(\log j)$. In particular no restart can invalidate an earlier service by an uncontrolled displacement. This also justifies neglecting the exponentially small errors throughout the selection. Neither of the two uses charges losses before its initial mass to its own restart budget.

For the first low window in I keep the two original opposite starts, moving both to the left on first outputs as in Theorem 1. At zero reflect the lower start. There is ample separation in that case, since otherwise the pair has already been excluded at $i_0$. A selected low marker is far from at least one of the opposite starts, and we can demand it be far from **both** when selecting from a positive fraction of $v$ actual markers. Its opposite partner must exceed $i_0$ by the same exclusion. For the second use, the fixed high start may be confined to two adjacent sites by oscillation. If one would cross $i_0$, use (46) as an error on that branch. When selecting a grid in I one may keep **all** the widely spaced selected markers until selection ends, moving each by one on a first output, before truncating at the first one of the other colour. The drift is negligible against their spacing. Thus no previously discharged window has to be opened again when that first opposite grid marker is identified.

## Protection without a logarithmic charge per centre per move

In I all the markers approaching $S_n$ have the same colour. With current positions known, the ordinary prescribed approach, unit return and expansion cost $O(H+\log j)$ bits per step. In II keep guarding $S_j$ and clear a fixed interval of radius 500 about every $S_n$ centre as in the protection argument of Theorem 1. Clearing concerns the wrong zeroes, saving the chosen point. The marker positions are fixed on each current subfamily. In the case $|V|\ge19$ use the actual first output and retain a common vector of displacements, along with one suitable choice of the next wrong point. There are $2^{O(H)}$ such vectors and at most $j$ possible point locations. The weight decrease, return and expansion argument above (6) takes $O(v+H+\log j)$ steps. The first step with a previously unchosen point is allowed there. The cumulative cost is
$$
                   O(Hv+H^2)+o(D). \tag{56}
$$
This includes the constant loss when choosing between large and small outputs at each stage. The direction of a choice for the next wrong point is determined from the current input and its actual first output. It does not impose a new condition on an unrealized continuation.

If we stop this procedure at a first smaller output, its $Z$ makes every required centre guarded except within distance 14 of a set of at most 39 points, exactly as in the protection proof above. The $S_j$ guards and the compatible point survive. The identities of the remaining centres and initial nearby pairs cost $O(\log j)$ bits, with an absolute constant. Complete them by the large-output transfer, with $L_{\rm act}=j$. Only a bounded number of these expensive calls is necessary, independently of $v,H$. For a fixed list this costs $O((H+1)\log j)$ per call by the R2 Activation estimate. Geometric waiting distances may increase by one after a call. With a bounded number of exceptional centres and starting distances bounded by 490, the successive waiting argument in the proof of Theorem 1 still takes an absolute number of calls. This proves (56) in both cases. In particular paying for a general activated step at every distance would have been unnecessary.

There is no need to carry a grid while protecting $S_n$. The second use of selection starts with all the newly protected inputs. In case I the subsequent sweep, with a fixed target for that sweep, costs $O(H(H+D/v+\log j))$ as before. By (55) and the small choice of $\beta$ the combined cost in addition to the initial case split can be made less than $10^{-5}D$ in the large-$j$ limit. The sweep length $2^{15}H$ can also be taken much smaller than $v$, and the selected high point remains far above $n$. As with all exponent comparisons, the large numerical constants in this paragraph are absorbed **before** choosing $\beta$.

## Guards in the gap reduction

One logarithmic factor in (48) must be removed from the main comparison cost. In the one-colour reductions the only protected sites in the working interval, apart from the two ends and the moving site, are ordinary guards of the proper parity. All their positions are known once the phase is specified. We need not treat a block as special for recording extremes merely because it meets such a guard.

Indeed an ordinary nonpoor block can keep an interior actual clean proper marker alongside all these guards. Setting proper guard bits and clearing opposite bits does not spoil a proper clean marker. The block of the moving point and the adjoining blocks can be special. At the ends and in the remaining complementary blocks we keep the old rules. To see the long-gap property directly, if a new long gap crosses entire blocks they contain no retained marker. A nonpoor ordinary block cannot be crossed this way. Every other crossed block had its extremes retained, so was empty of old starts. In the adjacent blocks the retained extremes recover each endpoint of the old gap. This includes special blocks when they are empty and both their neighbours. A guard inserted into a block can only shorten the resulting gaps. No extra locations have to be encoded for it. In mixed reduction all the centres at or below $n$ are exterior except within a bounded distance of the left end. Its other prescribed landmarks number $O(\log j)$. The additional special blocks in the pure reduction number $O_B(\log j)$. Each such block can still pay $O(\log j)$ bits separately.

Consequently in (48) the exponent *outside* the poor-block factor can now be taken to be
$$
                     O(H)+O_B((\log j)^2). \tag{57}
$$
For the auxiliary edit in (50) one can still use the old crude exponent, since it is not accumulated as a main loss. The number of heavily assigned blocks in (49) is now $O(Mg^{-1/4})$, with a uniform constant, by (55) and $g\le 500v+O(1)$. The extra $O_B(\log j)$ blocks are still $o(Mg^{-1/4})$. This is sufficient. One counts all these blocks as exceptions for the averaging step, and uses the test threshold $\lceil Mg^{-1/4}\rceil$ just on failures among the other blocks. For the union over test paths, the ratio of the crude guard exponent $O(T(H+1)\log j)$ to $Mg^{1/2}$ is
$$
           O\big((H+1)g^{3/4}\log j/D\big)=o(1)
$$
uniformly. The same holds for the additional squared logarithm. A crude **individual** error exponent from this term is $o(D)$, since $T=O(v^{1/4})$. Thus neither the accuracy of emergence nor the power saving in poor blocks changes. Upper bounds for the constants in the heavy-block count can be fixed in advance by imposing $\beta K\le1$.

After summation in (51) we obtain instead
$$
 O(Hv)+O_B(v(\log j)^2)+O(Dg_*^{-\delta_1/2}).
$$
This is less than the required fixed fraction of $D$, including the final specification, by the choices of $g_*$ and $\beta$. The same reasoning applies to the full-band cap. In particular the comparison at (47) holds with the required $\theta$. The landmarks are still discharged first and the unwanted blocks second. The numerical margins between $1/1000$, $1/40$ and $1/20$ are more than sufficient after the extra $10^{-5}$ losses. All uses of $o(D)$ specific to the earlier preparation are thus replaced either by a fresh $o(D)$ estimate or by an explicit allowance within these margins.

## Ending at a fixed relative width

The only remaining place where $D=o(j)$ was used is the terminal application of (6) and the short errors. Fix $g_*,B$ as above. The number of final calls is bounded by an absolute $R_*$, in all three main-band cases. Starting with loss at most $D/10$, (6) bounds every total loss and every auxiliary distance during those calls by $C_*D$, for an absolute $C_*$ independent of $\sigma$. To apply (6) with these distances, inspect its proof. We need a small index near $j-A_1(B'+D+K'+1)$ where $K'=O(H)$ counts guards. The rounding loss is $O(H)$ as in Theorem 15. We need $i\ge2cL$, room for the two end strips, and a short bound negligible relative to the smallest retained mass, even after charging all inverse and auxiliary costs. Choose $\sigma$ so small that, with an enlarged $C_*$ covering these costs as well, $C_*D<j/4$ and $C_*D<\eta L/4$. We have $j>4cL$. These choices suffice by (38). The inequality $2\theta<r$ for the strip exponent of (8) is unaffected, and the intervening length tends to infinity. The proof of (6) therefore works with this **sufficiently small fixed** fraction, including the mixed version. In the cap argument all bounded terminal calls are paid for by the initial $2^{Aj}$ as before.

This completes the comparison and proves the assertion about the $H$ indices. Choosing $X=2^{j+1}$ at any one of them gives (53), since $cL\le j<2L$ and the parity rounding costs a bounded factor. $\square$

The new comparison does not imply a bound at all cutoffs. The factor still missing from a linear guarantee on this subsequence has order $\sqrt{X/\log X}$. The restriction on the power of the logarithm in this proof arises from the simultaneous costs of handling $O(H)$ forced positions over a distance of order $v$ and of placing order $D/v$ markers in the initial tests. These are costs of this implementation. We have no impossibility theorem at the square-root-of-logarithm endpoint.

# A linear gain in the layer index

**Theorem 19 (log gain, proposed proof).** There exist absolute constants $c,\delta,\zeta>0$ with the following property. For every sufficiently large $N$, with $L=\log N$ and $H=\lfloor\zeta L\rfloor$, some $H$ consecutive indices in $[cL,(2-\delta)L]$ satisfy
$$
          C_{N,j}>H\quad\text{at each index}. \tag{58}
$$
In particular
$$
                  \limsup_{X\to\infty}
            \frac{D(X)}{\sqrt X\log X}>0. \tag{59}
$$

There are two changes of principle. We require more of the second type of event from the outset. It must include a fairly sparse but **bounded-gap** covering. This looks more difficult to start, but the initial covering can be made without carrying a single exceptional centre. The extra condition then has to be maintained each time the counter is used for exclusion. The second change concerns the first type of event. In order to count many different positions for a switch of colour we move just two markers and then obtain a new covering. Different positions are allowed to produce the same word. A multiplicity estimate using the switches in that very word suffices.

This proof uses the common reduction (47), its geometry, the refinement (57), the reset and the mixed version of (6), and the earlier relative tests used to prove them. It does not use (53) as an input. In particular no change of exponent follows simply by substituting $H=\lfloor\zeta L\rfloor$ in (54).

## The counters and the constants

Assume every run in the stated range contains a small index, $C_{N,i}\le H$. At small indices keep type I without change. A type II event now requires all the old guards at $S_i$, the old distant free wrong point $a$ and, for this same $a$, a compatible set of proper free marker starts spanning the interval with gaps at most $g_0$. Include the runs at the two endpoint guards. Equivalently take all compatible starts in $[0,i+10]$ together with the starts of the required guards. Here and below a start $x$ is compatible with a point if both $x,x+2$ are at distance at least three from it. Write $\widehat Q_i$ for the count of long indices in the union of the two types. All the requirements are positive. As before, bounded changes of the minimum length are charged as short errors. We use $i+80$ in the definition and keep the extra length of the earlier argument during operations.

The constants can be fixed in the following order. Their sizes need not be reasonable computationally.

1. Choose $\delta$, the slope $r>1/2$ and $\eta>0$ as in (4), with $\delta$ also small enough for ThreePower. Choose a fixed terminal cutoff $g_*$ for an upper-band reduction costing at most $10^{-6}$ of the band length in its principal term. Increase it as needed for specification of the terminal list. Choose $B$ as in (52). The resulting number $R_*$ of terminal dense steps is bounded in terms of these constants alone. Allow $32B$ steps for the mixed filling below.
2. Choose a small $\sigma>0$ so that a main band of width $D=\sigma j+O(H)$ permits these terminal costs, as in the last paragraph of the proof of Theorem 18. In particular even with a fixed factor of two on $\sigma j$ the enlarged bound $C_*D$ there is less than $j/4$ and $\eta L/10$. Take $\sigma$ small also relative to the power saving in ThreePower.
3. Choose a much larger fixed cutoff $g_1$ for reductions on the **whole** interval through $j$. Their individual costs, including final fixation if needed, are to be less than $10^{-7}\sigma j$. Next choose $g_2$ sufficiently large in terms of $g_1,\sigma$ to retain a sparse list through the protection stage. Last choose $g_0$ sufficiently large in terms of $g_2,\sigma$ to retain an even sparser list on the left through the upper-band stage. All the displayed $g$'s can be taken even. A factor of two in a terminal cutoff is immaterial and can be included at the time it is chosen.
4. Choose the absolute cap exponent $A$ below, then choose $c$ as in (38), decreasing it if necessary. Finally take $\zeta$ sufficiently small. In particular $H/j$ is as small as needed for every width $j\ge 2cL$. These choices permit absorbing costs of order $O_{g_0}(H)$ and $O_{g_0}(H\log(j/H))$ into any of the prescribed positive fractions of $\sigma j$. We take $N$ sufficiently large only at the end.

Here $g_*\ll g_1\ll g_2\ll g_0$ are all independent of $N$. The distinct roles of these cutoffs matter. In particular $g_0$ is allowed to be larger than any specified function of the cost of the terminal steps. The number of terminal steps in the main comparison does not grow with $g_0$.

The full cap $\widehat Q_j\le 2^{Aj}$ is immediate from the earlier bounded-gap terminal argument. For I use FrequentLevels (1) with two markers after moving a specified pair to the standard pair. That theorem gives $C_{N,j}\ge c' j$ if the cap fails, contradicting $H<c'j$ by the choice of $\zeta$. For II every gap is bounded by an absolute constant from the beginning. On each first-output edit set exactly the indicated proper runs and the one compatible point, clearing everything else through $j+25$. The short errors cost $2^{j+O(1)}$ even using the trivial bound. At each long continuation the definition of $E_{40}(j)$ gives at least 19 choices as in (7). The maximum-gap argument after (51) gives a contradiction in $O_{g_0}(1)$ steps. Each costs $O(j)$ bits. This proves the cap with an $A$ allowed to depend on $g_0$ and requires no maximization.

## The two covering estimates used below

For clarity we give details on how to apply the earlier finite-tree estimates with the new constants. Throughout the proof a cost $\epsilon j$ for a comparison includes its own path inversions. At least one terminal family has the resulting lower bound if the initial mass exceeds the discarded count times the comparison factor, with room for a factor of two. We will apply these estimates only with strict exponential margins.

**Mixed covering with at most two specified markers.** Consider either all long inputs or all long inputs containing two specified separated free markers of opposite colours. In the latter case allow the pair to oscillate together by one, and count both phases. They can start with one column of room at each end. One can first move a pair at an endpoint into the interior in a bounded number of ordinary steps, changing its spacing by at most a constant and keeping it at least seven. If the two are near the same endpoint move them together. If they are near different endpoints there is ample separation.

From such a family we can obtain a separated covering throughout $[0,j]$, with covering radius at most $g_1$, preserving the specified markers up to that common displacement. The cost is at most $10^{-7}\sigma j$, subject only to short and time-boundary errors. Indeed first use $v=\lceil\sqrt j(\log j)^3\rceil$ and take length-$v$ windows spaced by $4v$ as in Theorem 17. Skip windows within distance $3v$ of a compulsory marker or either end. Their number is bounded. The trials in each remaining window can keep either colour. Transmit previously obtained pairs by a unit shift on first outputs and keep them on second outputs. Different windows cannot conflict, even after the total $O(\log j)$ drift. The two compulsory markers oscillate in unison. For any one window the inverse and list costs on all paths of this selection are $O((1+j/v)\log^2 j)=o(v)$, with the linear saving in (R) measured against the starting mass, exactly as in the second use in Theorem 17. This needs no guard at $S_j$ and no control of a wrong site. We therefore have a separated covering with radius below $500v$ at loss $o(j)$.

Now apply the mixed version of (47) on the full interval down to $g_1$. Here there are at most two specified moving starts and no guards. No colour exclusions are used. We can clip the lists at the two endpoints. For example, in the right-directed step only a right child of $j$ or a left child of 0 can be lost to clipping. At $j$ either the left child remains or the start $j-6$ is present from $j-7$, covering the end for every radius under consideration. At 0 the right child suffices. Reflect this argument on the other step. Thus the same radius decrease holds, and all compulsory starts remain. This proves the mixed estimate. If the resulting list has both colours it has an adjacent pair of different colours at distance at most $2g_1+2$. If it is of just one colour it supplies proper pairs within $g_1$ of every target. We may freeze a list of $O(j/g_1)$ representatives and its colours, or just a few starts. The full cost of specification $O(j\log g_1/g_1)+o(j)$ is included in the choice of $g_1$.

**Ordinary reduction with a linear number of fixed assignments.** In II reduce gaps on the full interval from $g_0$ to $g_1$, keeping the guards of $S_j$ and the point. In a later application reduce the upper band from $g_2$ to $g_*$. We describe here the dependence on prescribed sites in both cases. In a mixed upper band the guards are at or below its left end and there are two interior landmarks. In a one-colour band the guards are of the proper colour and their exact locations are known. Additional prescribed pairs below the band will also have known locations up to their recorded shifts.

Write $P_0$ temporarily for the number of specified sites, not for the even parity. In the full one-colour comparison $P_0=O(H+1)$. In the upper comparison $P_0=O(H+j/g_0+1)$. In (48) and (50) one may replace the extra exponents concerning assignments by
$$
                         O(P_0+\log^2 j). \tag{60}
$$
For (48) this is (57). For (50), in an auxiliary shortening the positions of all guards are already known. Include their bits and their fixed-radius neighbours at constant cost per site. The few movable labels cost $O(\log j)$, and the extra pairs in the lower list will be chosen with two known phases, or recorded by bounded shifts. The $O(M\log g)$ cost of the positive representatives in the tested region is unchanged. No enumeration of arbitrary sets of $P_0$ sites is needed.

At scales bounded by a fixed initial $g_{\rm in}$ we can require $P_0\le \epsilon_0 M$ with an arbitrary small fixed $\epsilon_0$, since $M$ has order the working length divided by $g$. In the upper band this uses $g_0$ sufficiently large after $g_2$ and $\zeta$ sufficiently small after both. Thus the number of heavily assigned blocks is $O(Mg^{-1/4})$, the exponent for all path inverses in a single tree is still dominated by the saving of order $Mg^{1/2}$, and the extra main cost sums to
$$
              O\big(g_{\rm in}(P_0+\log^2 j)\big).
$$
The individual crude errors obey the same bound for this extra term. In particular the earlier power saving for poor blocks has constants independent of the fixed initial cutoff: in each tested block the local change count is still $O(g^{1/4})$, and all heavily hit blocks have been charged. This proves the two reductions with the specified costs on their respective lengths. For the upper application we can allow an additional $10^{-6}D$ for the cost of the extra assignments. For the full application this term is absorbed in $10^{-7}\sigma j$ by leaving a strict margin when choosing $g_1$. In II, inputs with opposite markers are treated as errors by the type I count as before.

## Starting and choosing a width

Take the small $J'\in[J-H,J]$ as in Theorem 17. Start the mixed covering estimate at this width with no prescribed markers. The short count through layer $J'+105$ is at most $2^{J'/2+O(H+\log L)}$ by the rounding argument of Corollary 1a. To see the bound also at the lower end of that argument, sum trivially through $cL+2H$ and apply the nearest small index above that range. We take $c$ small and $H/L$ still smaller. Thus the loss of $10^{-7}\sigma J'$ is permitted. If a substantial fraction of the outputs have both colours we have I. Otherwise take a one-colour family. For every $S_{J'}$ centre take a pair within $g_1$. Also retain one pair near each point of a grid of spacing $\lfloor g_2/100\rfloor$ across the full interval. These are known pairs after selection. Movement of all their children on first outputs gives every required guard after $O(g_1+1)$ edits. It is enough to expand the pairs near the centres and carry one shifted child of the other pairs, reflecting at the ends. A guard at the right end may extend through $J'+12$. We always have the extra height for these assignments. The number of pins is $O((g_1+1)H+J'/g_2+1)$, and each movement costs a constant per pin. The total additional loss can be made smaller than $10^{-6}\sigma J'$.

On this family, **after** the last edit, use ThreePower. Its power error does not exhaust the family. For the resulting proper orientation there are at least $c_2 L$ actual wrong sites below $J'$ on each surviving input. The number within 14 of the specified centres is $O(H)$ with absolute constant, smaller by choice of $\zeta$. Choose any remaining one. If necessary drop the few starts incompatible with this point. More explicitly deleting all starts within four of the point from a list of maximum gap $g_2/5$ leaves a gap at most $2g_2/5+10$, less than $g_0$, and the compulsory guard starts themselves are compatible and can be restored. This gives II. Consequently $\widehat Q_{J'}$ exceeds $N^{1-\eta/2}$, by decreasing $\sigma$ at step 2 if necessary and taking $\zeta$ as above. The initial comparison did not demand $O(H)$ displacements at every one of a growing number of steps.

Maximize $\widehat Q_i2^{-ri}$ over the small indices from $2cL$ to $J$. The cap and the last bound give a maximizing $j>4cL$, $Q=\widehat Q_j$, with
$$
      Q\ge N^\eta 2^{rj},\qquad
      \widehat Q_i\le Q\,2^{-r(j-i)}
                    \quad(2cL\le i\le j,\ i\text{ small}). \tag{61}
$$
In fact the objective at $J'$ is at least $N^{3\eta/2}$ by the definition of $\eta$. As in Theorem 18 choose $n$ small just below $j-\sigma j$ and $i_0$ small just below $j-D/4$, $D=j-n$. The term $O(H)$ from rounding is a sufficiently small fixed fraction of $D$. The short errors up through layer $j+105$ are bounded by $2^{j/2+O(H+\log L)}$, and $O(H)$ here is much smaller than $\eta L$. Choose I when its mass is at least $Q2^{-D/1000}$. Otherwise choose II, discarding I at this price whenever needed.

In II start with the full bounded-gap reduction from $g_0$ to $g_1$ just proved. The point and the $S_j$ guards are retained. The final mass exceeds $Q2^{-D/10000}$ with room to spare. We postpone until protection of $S_n$ the requirement that the point be above $n$. In I we need the following extra preparation.

## Moving a single switch and rebuilding

In I fix any one pair of opposite starts and apply the full mixed covering estimate with the two specified markers. Initial fixation costs $O(\log j)$. Discard $\widehat Q_{i_0}$ at the end. In the retained covering all starts through $i_0$ have just one colour, since the list is separated. There are starts of both colours. In particular there are successive opposite starts with distance at most $2g_1+2$ and both above $i_0-2g_1-3$. Fix them across a subfamily, again at a cost of at most $O(\log j)$ bits. We can now forget the entire covering.

In a bounded number of ordinary first-output edits arrange their separation to be $4B+1$. The odd distance changes by two when the starts move in opposite directions and stays fixed when moving together. First move both left by a bounded amount to allow any needed expansion. Shrinking never goes below seven. By another bounded shift if needed give them room at the right end. Let $z$ be their new left start. We have
$$
             i_0-O(g_1+B)\le z,\qquad z+4B+1\le j .
$$
For each of $2^{24}H$ labels $s=1,\ldots,2^{24}H$ in a **separate** construction, shift the pair left together until the two starts are
$$
              z_s=z-40Bs,\qquad z_s+4B+1. \tag{62}
$$
They lie above $n+D/2$ and below $j-10B$ since $\zeta$ can be taken as small as needed. Only two clean pairs are installed at each ordinary edit. The shift direction and the starting sites are fixed. Inversion costs an absolute constant per step and the total cost is $O(B2^{24}H+g_1)$, which can be made smaller than $10^{-6}D$. Short errors on these steps are harmless by (61). We have not kept an opposite run of length proportional to the distance moved.

For each label use the full mixed estimate **again**, with the new pair fixed up to its two oscillating phases. One can use the full class with these prescribed starts, counting both phases. If a path is to begin in the other phase, reverse the directions of its oscillation. The first covering is no longer a constraint. Discard $\widehat Q_{i_0}$ again. We have, for each label, a separated covering with radius at most $g_1$, including the two compulsory starts to within a common displacement of one. The lower portion is of a single colour. At subsequent stages keep the prescribed pair by common oscillation, never allowing cumulative drift. The available mass in each construction is at least $Q2^{-D/500}$. The words obtained from different labels will be counted with their actual multiplicities below. Nothing requires disjoint input or output times for different labels.

## Protection at a bounded distance

We detail the only use of activation with a list of size comparable to a small fraction of the width. We need the following price for the transfer with at least 19 choices of the next wrong point in II. Given fixed proper pairs and guards, let $h$ count all the forced bits including their exclusion sites and the chosen point. Set $h'=h+\lceil\log(j+2)\rceil$. For $h'\le j/2$ an admissible exponent of loss is
$$
                O\left(h'\left(1+\log(j/h')\right)\right). \tag{63}
$$
The short error before the inverse factor is the usual count through $j+105$, with polynomial factors allowed.

To verify (63), apply Profile §4 with $L_{\rm act}=j$ so that the initial tail $e_a$ is empty. Recall the proof rather than its fixed-list statement. The levels $m=j,\rho_0 j,\rho_0^2 j,\ldots$ have a fixed $0<\rho_0<1$ from the entropy argument, independent of the list. At a continuing level $n(\rho_0m)\ge 2^{-h-4}n(m)$. The proof uses the entropy obstruction of MedianStart §2. Both relative entropies in the contradiction are $O(h+1)$ by the preceding constant number of levels and the inverse counts. The threshold may be taken to be $m_*=C_6 h'$ with absolute $C_6$ sufficiently large, by the uniform calculation of Third §3 at (37). In that calculation the cap on layer size enters the entropy obstruction only through $\log C$. This is at most $\log(j+2)$ here. One can enlarge the stopping threshold to $C_6 h'$ even when the prescribed list is shorter. If this exceeds $j$, start directly at the last step. The number of continuing levels is at most $O(1+\log(j/h'))$.

At the last level use the separate argument in the embedded R2 file round2/audit/Activation.md. For completeness, with $m\le C_6 h'$ extra wrong zeroes, shorten and clear their neighbours, costing at most $2m+1$ bits. If the first output has fewer than 19 choices, at the second output those extra zeroes and the point are free and at most $2m+40$ proper sites are missing. Thus all the possible **sets** of extra wrong zeroes in this branch number at most $H2^{2m+40}$ by counting disjoint families in layer $j$. Shorten again and erase that set. Its identity and the removed high bit suffice in inversion. Now there must be at least 19 choices, since otherwise the chosen point is in $E_{40}(j)$. These applications preserve every required pair and all guard bits in the edited input, including compatibility. The final cost is $O(h')$. One may fix the point at the beginning of each call for $O(\log j)$ bits. This proves (63), including when a criterion for the choice of point is prescribed from the current input and its available candidates. In particular when $h'/j$ is sufficiently small, the relative cost is as small as required. Using $O(h\log j)$ here without truncating the levels would not suffice.

We now install $S_n$ in both cases. Initially select a proper marker for each such centre from the $g_1$ covering within distance $2g_1+O(1)$. In II use the compatible starts. In I all such starts are of the lower colour by removal at $i_0$. Retain a much sparser list across the entire working interval, taking one representative near each grid site of spacing $\lfloor g_2/100\rfloor$, including sites near the ends. In I also retain the two compulsory starts and omit grid points within $10B+10$ of them if necessary. One can simply take a sublist of the separated covering. The additional number of bits for specifying these locations is $O(H\log(g_1+2)+(j/g_2)\log(g_2+2)+\log j)$, or use the fixation already included in the $g_1$ comparison. Keep the $S_j$ guards in II.

In I spread the proper markers for the lower centres in parallel by ordinary first outputs. They are far from every upper opposite marker. The sparse list in the upper part follows the directed shift rule with reflection from (47), using the direction required by the two compulsory starts. After $O(g_1+1)$ steps the guards are installed and the sparse upper covering has radius less than $g_2/4$. The sparse part need only carry one marker near each original representative, up to bounded displacement. For example away from an endpoint use the compulsory common direction and reverse it on the next step. At a clipped end choose the surviving child or its substitute at distance at most six. Interior marked positions are kept in the common direction. All left-end targets have ample proper room to expand with clipping at zero.

In II use first outputs with at least 19 choices by (63). Initially give every waiting target both children of its chosen pair except for any spoiled child. We can retain all descendants in its expanding interval, taking only complete pairs. At least one child of each parent survives by compatibility. A marker at zero has a right child since the point is distant from the zero guard. Every retained child is compatible with every new candidate, by the distance-two exclusions. The $S_j$ guards remain. For $T_0=4g_1+100$ such steps a centre not within $2T_0+50$ of any of the $T_0$ used wrong points has undergone ordinary unspoiled expansion: from its initial marker the starts fill their entire parity between the two outward fronts, clipped at zero. Thus its guard is available. The number of remaining centres is at most $T_0(4T_0+101)$, independent of $j,H$. Once acquired, a full guard can be kept: on the following first output the candidates avoid its 14-neighbourhood if its full parent guard was imposed. For a newly reached guard one can either use one further unspoiled expansion or include in the exceptional list every centre near the most recent point. Indeed for the centres outside the displayed exceptional list the full guard has already been present at the penultimate step. It is installed in that last edit.

For each remaining centre preserve a waiting pair by one surviving shift per step. Process these centres one at a time. If the waiting start is $x$, choose the next point to allow the desired unit shift to the target, then expand the whole run at both ends. At most two point values have to be avoided in a step. On an expansion with a compatible point only an outer child can be lost. Once the guard has been held for a further step all future candidates are clear of it. Previously protected guards persist throughout. The first step for any pending centre may take an arbitrary surviving shift. The initial distances are $O(g_1)$, and after $u$ steps a waiting distance has increased by at most $u$. Iterating this inequality over the bounded number of exceptional centres gives a bound $R_1=R_1(g_1)$ for the total number of calls. This bound is fixed **before** choosing $g_2$. During this procedure the sparse list only needs one surviving shift per representative. We can take $g_2>10^4(R_1+g_1+B+1)$, so its physical gaps at the end are below $g_2/4$. The first and last guards in II already supply the extreme starts.

At every step the current positions and phase can be fixed on a subfamily. In II all shift decisions to be imposed on the point are based on the candidates of the preceding first output. After choosing it we fix it and the current list **before** using (63). In the new mass we use the candidates of the new first output, with no inherited counterfactual condition on them. A constant number of bits per existing marker pays for displacements and their optional children, and the number of different sites involved is at most
$$
          O_{g_1}(H+1)+O(j/g_2)+O(\log j).
$$
The extra logarithm allows the point and the time flags. The cost of the $R_1$ applications of (63), plus those of fixation, can thus be made less than $10^{-5}D$: first take $g_2$ large depending on $g_1,\sigma$, then take $\zeta$ sufficiently small. The simpler estimate for I fits the same allowance.

## Maintaining the lower test through the upper comparison

At this point both constructions have the guards of $S_n$ and a sparse list below and above $n$. Below $n$ keep a sublist with gaps at most $g_0/8$, selected near deterministic sites of spacing $\lfloor g_0/100\rfloor$ from the $g_2$ list. This costs $O((j/g_0)\log g_0+\log j)$ bits and uses $O(j/g_0+1)$ starts. To avoid any phase coding issue we can take each starting site with a forward or backward unit companion **position** to which it is to move, without requiring the companion to be initially free. At the ends use the guards. All other retained lower starts can be chosen at distance at least 50 from the endpoints of the lower interval by simply omitting those near the ends. On first outputs the starts oscillate by one. On second outputs they stay put. These rules apply in II once the point has been confined above $n+14$. In I we maintain the proper colour for a neighbourhood of $n$ by excluding $\widehat Q_{i_0}$ when necessary. The lower list and the two mandatory upper starts have a bounded number of common phase flags.

Here is the revised exclusion argument. With the guards at $S_n$ and a proper list spanning the lower part with gaps at most $g_0/4$, any free wrong site below $n$ at distance at least 15 from $S_n$ gives type II at $n$. Simply drop any starts too close to the witness and keep the compulsory guards. The resulting gaps are at most $g_0/2+10<g_0$. In particular the required compatible list exists even if the original list was not chosen for that site. In II the current point is clear of the guards by the last first output of protection. If it is below $n$ remove the input by $\widehat Q_n$. Otherwise it is above $n+14$. This argument works again at every physical node and requires no condition on the past of the index. The same removal works at the initial reset and at its intermediate first output, since the oscillating lower list remains available and compatible with the transmissions. By (61) the price is at most $Q2^{-rD}$ per exclusion.

Apply (47) on the band $[n,j]$ from $g_2$ to $g_*$, using (60), at a total cost less than $10^{-5}D$. In II follow WrongPoint with the $S_j,S_n$ guards and the compatible point. The point and type I exclusions have just been accounted for. The blocks at the lower end are protected by the guard at $n$. In I use **only** the mixed reduction with the two marked starts. There is no need to bound the number of unwanted colours. Separation, the left guard and the opposite-marker exclusion at $i_0$ ensure that all starts near the left guard are proper. At the right endpoint use the clipping argument of the full mixed comparison. The auxiliary positive lists at each scale include the prescribed lower starts and guards in the indicated phases. They impose no absence test on other free sites. The initial spacing estimates give the starting gap hypotheses, including across the join at $n$. The extra costs concerning the lower list are at most $O((j/g_0)\log g_0+g_2j/g_0)$ and hence within the allowance by our choice of $g_0$.

All error comparisons have slack. In II all losses before the terminal specification can be taken below $D/2000$ versus the type I exception $Q2^{-D/1000}$. In I each label has loss below $D/100$ versus the low opposite-marker exception at most $Q2^{-D/8+O(H)}$. Short errors fit (61). We can thus fix the final list on the upper band and apply the reset as in Theorem 17. To make explicit its lower part, after removing $\widehat Q_n$ the only actual wrong zeroes below $n$ are near the known centres. Erase those, install all required pairs, and take the first and second outputs of this one shortening. The transmitted lower list and guards exclude every candidate below $n$ on the first output, by another removal of $\widehat Q_n$ and the guard exclusions. The second output consequently has the full lower free parity and the isolated prescribed sites in the band. The cost is $O(H+j/g_0+D/g_*+\log j)$, after fixing the upper list with the cost already charged. These removals have been made before the terminal dense steps.

There is one more change to the terminal proof. On a dense step (6), the counter used at an auxiliary width $i$ is now $\widehat Q_i$. In addition to $S_i$, impose proper pairs at deterministic grid points with spacing $\lfloor g_0/100\rfloor$ below $i$, leaving room at either end for the guards already present there. They are available in the full proper prefix. Their first children transmit a list with gaps at most $g_0/4$. Impose those children again at the second shortening. At each of the two first outputs a wrong candidate below $i$ now implies membership in $\widehat Q_i$, by the same deletion of incompatible starts. The grid costs $O(j/g_0)$ bits in each edit, including any entropy loss in the dense strip. This is a sufficiently small fraction of $D$. Choose the auxiliary distance of (6) allowing this term with $K'$ and round down to a small index. The entropy coefficient in (8) does not change. By step 2 of the constant choices all these distances and losses fit (61) for $R_*$ successive calls. The bounded terminal argument after (51) therefore rules out II in this proof too.

## A switch counted with its multiplicity

In I complete the mixed lists as in (52), now counting in the single small layer $j$ for every label. For a given label there are two prescribed starts in the positions (62), up to a common unit displacement. Include them both as consecutive centres. Complete the other centres to a maximal $B$-separated family in $[n+2B,j-2B]$ **outside** this designated interval. Use covering representatives within $g_*$ of the added centres. We get spacings from $B/2$ to $5B$ and at least one switch. The exterior end distances are at most $4B$. The lower stretch is proper by the exclusion at $i_0$. Write $t_s\ge1$ for the number of switches of the resulting list.

For the designated switch take a fixed even cut nearest its midpoint. For each of the other $t_s-1$ switches take the independent even cuts as in (52). The prescribed intervals of possible starts contain their own representatives. All target starts are within $10B$ of an available representative of their own run or of the full prefix. The same walks and backtracks now fit into $32B$ first-output transports. The distance between opposite runs stays at least eleven. For the new run after each cut require the first allowed start to be a zero. Also require the last start **before the designated cut** to be a zero. Both of the latter flanking zeroes are in the interval
$$
                 J_s=[z_s-B,z_s+6B].
$$
The intervals $J_s$ are disjoint. The imposed zeroes are consecutive in the ordered zero list and have opposite parities. The other cuts can still be decoded from the first zero of the new colour. Consequently the set $W_s$ of words forced for this label satisfies
$$
 \begin{split}
 |W_s|&\ge 2^{\lfloor j/2\rfloor-11-11t_s}(B/12)^{t_s-1}\\
      &\ge 2^{\lfloor j/2\rfloor-22}\,2^{t_s-1}
       \ge 2^{\lfloor j/2\rfloor-22}\,t_s .
 \end{split} \tag{64}
$$
This uses $B/12\ge2^{12}$. For the first bound the available zero choices before the required ones number at least $\lfloor j/2\rfloor-10(t_s+1)$ in the exponent, as in (52). The sole additional required zero costs at most one bit.

For a word $w$ let $d(w)$ be the number of changes of parity in its ordered list of zero positions. If $w\in W_s$, then $d(w)\le t_s$ by construction, and one such change occurs entirely within $J_s$. Thus $w$ occurs for at most $d(w)$ labels, and its sum of weights $1/t_s$ over all its labels is at most one. Every word was forced by minimality at a long input within the original time horizon. Summing (64) gives
$$
  |R_N\cap[2^j,2^{j+1})|
       \ \ge\ \sum_s |W_s|/t_s
       \ \ge\ 2^{24}H\,2^{\lfloor j/2\rfloor-22}
       \ >\ H\,2^{\lfloor j/2\rfloor}.
$$
This contradicts smallness at $j$, finishing (58). Taking $X=2^{j+1}$ proves (59). $\square$

**Scope.** The proof is quantitative in its powers but not in its usable numerical constants. The large cutoffs are nested, not simultaneous limits. The conclusion still concerns an unbounded sequence of cutoffs. The power of $X$ is unchanged. The main new points to audit are the two levels of sparsification before and after the $S_n$ preparation, the fact that the new counters are available at every exclusion, the truncation in (63), and the passage from switches of prescribed markers to switches of the words actually being counted.

# A power gain in the size of the integers

**Theorem 20 (proposed proof of a power improvement).** There are absolute constants $c,\delta,\zeta>0$ such that, for every sufficiently large $N$, there is an interval of $\lfloor\zeta L\rfloor$ consecutive indices in $[cL,(2-\delta)L]$, $L=\log_2 N$, on which
$$
                  C_{N,j}\ \ge\ 2^{\zeta L}. \tag{65}
$$
In particular for some absolute $\epsilon>0$,
$$
            D(X)\ge X^{1/2+\epsilon}
                 \quad\text{for arbitrarily large }X. \tag{66}
$$
No numerical value of $\epsilon$ is claimed.

This section gives a different argument from the count of disjoint switch locations in Theorem 19. It uses the two resolutions of a sparse covering, but carries a **linear** number of witnesses in place of one. A positive fraction of the witnesses can be arbitrarily small. We must never replace a positive fraction by a sequence tending to zero. The definition of exponential rate below is designed to make this distinction explicit.

There are three issues. The number of wrong sites no longer has an exceptional set of size $O(H)$ that we can afford to protect. We instead exclude *positive-density* wrong sets on smaller widths, using a local choice of parity with a sublinear number of changes. Next, a first output with relatively few candidates might lead indefinitely to further small candidate sets. A single additional erasure on the next step prevents that repetition, by a sum over subsets. Finally a relative comparison has to allow the fraction retained at one node to be different from the one at the preceding node. All reductions involving this last issue have fixed finite depths, however large.

## Conventions, rates and two kinds of witnesses

We will fix constants independently of $N$ in the order specified below. Suppose the conclusion (65) fails for the selected $c,\delta$ and every $\zeta>0$. Pass to increasing $N$ with no such interval for $\zeta$ tending to zero, taking $L\zeta\to\infty$. Uniformly for
$$
                  2cL\le i\le (2-3\delta/2)L
       \qquad\text{we have}\qquad \log^+ C_{N,i}=o(L). \tag{67}
$$
Indeed, a preceding width $i'\le i$ at distance $o(L)$ has $C_{N,i'}\le 2^{o(L)}$. Each word in layer $i$ has the restriction of its mask visited at layer $i'$ by minimality, with at most $2^{i-i'}$ preimages. We write $\log^+ u=\max(0,\log u)$, with value zero at zero. Put $J=\lfloor(2-2\delta)L\rfloor$. For $4cL<j\le J$ all words of length through $j+105$ together number at most $2^{j/2+o(L)}$ by summation and the trivial bound below $2cL$. Bounded increases in the constant 105 make no difference.

We say a number of columns is negligible if it is $o(L)$ and is linear if it is bounded below by $\gamma L$ for some fixed $\gamma>0$. These conventions concern sequences of finite families. Bounds are uniform on the family in question. Subsequences are permitted. All spatial distances, block sizes and depths used after the starting estimate are fixed as $L\to\infty$. Thus the union of a bounded number of fixed-radius neighbourhoods per negligible set of sites is negligible. Choosing a negligible set of positions among $O(L)$ takes $o(L)$ bits, by the binomial bound. Choosing at most $\alpha L$ positions costs at most $h(\alpha)L+o(L)$, where throughout this section $h(\alpha)$ may be taken to be $C\alpha\log(2/\alpha)$ with a sufficiently large absolute $C$ for a fixed number of masks. In particular this cost can be made arbitrarily small as a fraction of $L$. It is generally **not** $o(L)$ at a fixed $\alpha$.

A covering can have negligible omissions. For a radius $g$ we mean that all but negligibly many columns lie within $g$ of a listed start. For a bound $g$ on gaps of one parity we mean that the sum of the lengths of gaps exceeding $g$ is negligible, treating any end strips beyond the first and last starts as gaps. These conditions are properties of a *witness sublist*. No absence of extra starts is required. At a fixed scale we may delete the exceptional gaps and their bounded margins, making a negligible number of extra pieces. Conversely rejoining pieces with only a negligible total length of exceptional intervals and bounded margins gives the stated covering condition. We will use the following positive witnesses at width $i$ on a long index $t<N$, $\ell_t\ge i+80$.

* **I.** A separated list of free marker starts with radius at most $100g_0$, allowing negligible omissions, has linearly many changes of colour in its order. As in (47), starts of opposite colours in a separated list are at least seven apart.
* **II.** There is a partition into a negligible number of intervals with one proper parity assigned on each. There are proper free marker starts of maximum gap at most $g_0$ on these intervals, allowing negligible omissions, and linearly many free wrong sites with respect to the same assignment. No requirement about the number of potential exceptional centres is made.

Starts and sites are in the width, with markers required to lie in their own piece. Bounded boundary margins may always be omitted. For II we may assume that all but negligibly many sites lie in long pieces, for any fixed meaning of long. The sign of a whole piece can be reversed on a first output. Specifying the partition and all its signs costs $o(L)$. We can thin a linear set of sites to an arbitrarily small positive fraction separated by any given fixed distance, avoiding negligible regions. In I a linear number of alternations can be so thinned while retaining alternating order. Take one representative of each successive colour run. After keeping one, skip the bounded number in the distance margin and, if necessary, one more to get its opposite. Deleting a negligible number from the original list removes at most twice that number of changes.

Here and subsequently a rate of a class is the supremum of
$$
                  \limsup \frac{\log|\mathcal A_N|}{L}             \tag{68}
$$
over subsequences and families satisfying the indicated requirements. Empty classes have rate $-\infty$. Width sequences can be fixed in advance. We may instead subtract $ri$ in the numerator when optimizing over widths. A family in the supremum has a **fixed positive** lower fraction for each linear requirement, and a uniform $o(L)$ bound for each negligible one. The supremum ranges over all such choices. The rate is an upper bound along every further subsequence for every such family. Thus a test producing auxiliary outputs with a possibly smaller fixed positive fraction can use the same upper rate. It does not have to recover a prescribed numerical threshold on the original input. We use near-maximizers with a strictly positive margin below any saving from a test. No attainment of (68) is assumed.

We record two consequences for later use.

1. If all witnesses with a linear second quantity have rate strictly below a retained exponent, then on a family with the other requirements we can remove inputs above that error exponent and take the second quantity negligible. To justify this, use thresholds $L/m$ for successive positive integers $m$. At each fixed $m$ the count has the claimed upper bound with a strict margin for all sufficiently large $N$, since otherwise a subsequence contradicts (68). Let $m$ tend to infinity sufficiently slowly. The conclusion also holds for the **existence** of a bad witness, since one can choose one deterministically for each bad index. This argument is used with the other requirements already uniform on the family.
2. In a tree of fixed finite depth a count $v\in[0,2L]$ at a node can be separated into $v=o(L)$ and $v\ge\gamma L$ at a cost of arbitrarily small fixed probability under counting of the roots, after subselection. Indeed using rational thresholds take limits of the fractions with $v/L\le 1/m$, by diagonal selection. These limits decrease to an infimum. Choose a fixed $m$ within the allowed probability of the infimum, then a slowly increasing $m'$ with the same limiting infimum. Discard values between $1/m'$ and $1/m$. Give each node an arbitrarily small fraction of a fixed total allowance. Assign arbitrary zero values to absent nodes. Apply the construction one level at a time, defining the next edits after the preceding thresholds have been fixed. This involves only finitely many selections. The result is a common positive lower fraction on all large branches where required. A nonnegligible count is never assumed to have a uniform lower bound without this selection or an explicit subsequence.

## Two terminal tests at bounded gaps

We state the end calculations first. There are a whole-width version and a version with a restored lower prefix. In the first, the working interval is $I_j$. In the second it is $[n,j)$, of length $D$, and all lower positions of a piecewise proper parity except negligibly many are free, with a negligible number of changes in that assignment. Orientations and the initial prescribed upper data can be fixed within the losses indicated below. In the second version the lower assignment may reverse as a whole on a step. We describe the required edits and then verify the cost of obtaining them in each application.

**Many switches.** Suppose a separated covering in the working interval has a fixed radius $g$ and linearly many switches. Ignore the negligible exceptional strips and bounded margins at their ends. Use a fixed even $B$ much larger than $g$, with $B/12\ge2^{12}$. Preserve linearly many alternating representatives at mutual distances at least $10B$. A negligible number of pieces can lose at most a negligible number of switches at their endpoints. Complete to a maximal family of centres separated by $B$ within the remaining intervals as in (52). A prescribed representative is used at its own position. Other centres take a marker within $g$. Take the independent even cuts, fill the runs and require the first zero of the new colour after each cut. Walks of length $32B$ suffice on each piece. Trim incomplete end intervals of fixed size. This leaves $t\ge\gamma' L$ cuts for some $\gamma'>0$. The endpoint, partition and lower-prefix losses omit only $o(L)$ sites. By (52) this gives at least
$$
              2^{\lfloor j/2\rfloor-11t-o(L)}(B/12)^t
$$
different visited words of layer $j$, contradicting (67). There is no summation over the paths leading to the same words. Each list of cuts can be realized separately and decoded from the word using the fixed windows. In the version with a lower prefix it is sufficient that the lower proper sites be free with negligible omissions, which can differ between cut lists.

**Many wrong sites.** Suppose a fixed piecewise proper assignment with negligibly many pieces has prescribed proper pairs covering the working interval with fixed gap bound $g$ except for negligible omissions. Suppose also that $W$ consists of linearly many fixed free wrong sites in this interval. Use ideal expanding sets $P_l$ on each piece as in (20), starting with the prescribed proper pairs and expanding in both directions. Expand on the whole line separately for each piece and ignore bounded end margins. At $T=2g+20$ the ideal union fills the proper parity of the working interval except at $o(L)$ sites. At an intermediate stage assume that the current list supplies the ideal sites apart from $e$ exceptions and a fixed set of $m$ free wrong sites. The ideal pattern in a piece is always a union of runs of at least two sites, up to negligible boundary losses. We permit arbitrary $e$, even of linear size.

We claim that with the remaining steps paid for, $m\le K_{T-l}e+o(L)$, for finite constants depending only on the remaining depth. At the final stage this follows by counting subsets of the free mask and using (67). For the inductive step, for each subset $A$ of the $m$ sites, set exactly the wrong set $A$ in the working interval, taking all the available prescribed proper sites there except neighbours of $A$. At piece boundaries omit a bounded margin, excluding any such wrong sites from the initial $m$ at the cost of $o(L)$. Write $V_A$ for the actual old-proper sites of the following row $Y$ in the working interval. At $G$ these are new wrong sites. Each retained pair supplies its children apart from distance-two attacks from $A$. Hence at most
$$
                  e'\le 16(e+|A|)+o(L)
$$
of the next ideal sites need be dropped, by the same radius count as in (20). Retain only children actually supplied by intact pairs. All these sites are at distance at least three from $V_A$, since $Y$ avoids the parents and their outside neighbours on the parent track. The new wrong sites and the retained children can thus be installed together as isolated sites on a second shortening if one is needed to restore the lower prefix.

At the **second output of the first shortening**, all $A$ survive by isolation. The missing proper positions in the working interval number at most $2|A|+2|V_A|+o(L)$. The whole-width version needs no other condition, and in the prefix version we will also have the lower proper positions free with negligible loss at that same output. By counting disjoint families indexed by $A$ as in (21) we get
$$
         C_{N,j}\ \ge\
           2^{-o(L)}\sum_{A\subseteq W_l}4^{-|A|-|V_A|}, \tag{69}
$$
where $W_l$ is the current wrong set. Fix a choice of the next upper data on a subfamily before invoking the next stage on each branch. The induction hypothesis gives $|V_A|\le 16 K_{T-l-1}(e+|A|)+o(L)$. The error can be taken uniformly in $A$: if the largest violation were of positive linear size along a subsequence, use a maximizing violating branch on that subsequence. All remaining length, loss and error requirements are uniform on the branches. This would contradict the induction hypothesis for those families. The same worst-branch argument works for each of the finitely many levels. Substitution in (69) gives
$$
 m\log(1+2^{-2-32K_{T-l-1}})
             \le 32K_{T-l-1}e+o(L).
$$
This proves the claim. Initially $e=0$ up to negligible terms, which contradicts a linear $m$. This finite-horizon argument uses the two outputs of the very same earlier row. It does not require recurrent masks or independent choices of $Y$.

In the whole-width version one can simply prescribe the full edited pattern through $j+25$, paying $O(j)$ bits per step. Fixing initial and subsequent data also costs $O(j)$ bits per step. Costs are uniform across subset or cut choices. For each one we pass to its own subfamily, without dividing by the number of other branches. Short indices and endpoints cost at most $2^{j+O(1)}$ before inversion. It follows that for both initial types any rate is bounded by the rate of $2^{A j}$, for an absolute $A$ depending only on $g_0$. More precisely along a sequence with $j/L\to x$ the rate is at most $Ax$. This proves the cap required for optimization.

## The sparse comparison with linear witnesses

Here we prove the extra comparison used in the power argument. It is local in scale. Let $l$ be the length of the working interval, $l\asymp L$. It will be either $j$ or $j-n$. Both ends are allowed negligible margins. The maximum initial gap parameter $G_0$ is fixed, possibly very large. Only finitely many rounds are needed. At each scale $g$ we use one of the following classes in the working interval.

* A separated list of radius $g$ with linearly many switches.
* A list of proper starts of maximum gap $g$ for a partition with negligibly many pieces, with linearly many free wrong sites **compatible with the list** in the working interval. Require the wrong sites at mutual distances at least $1000(G_0+1)$. No prescribed lower bound on their positive fraction is used in taking the rate.

Gaps and radii have the convention of negligible omissions. The second starting condition is available from type II with $G_0=4g_0+40$. Take a separated selection of wrong sites, discarding the negligible regions and margins, and drop starts within four of the selected sites. As in the proof of Theorem 19 the resulting gaps are at most $2g_0+10$ except on negligible strips. In later rounds the newly retained wrong sites will already be compatible. For a smaller upper working interval we take $G_0$ appropriate to that interval and may thin again.

When a lower list is present, it consists of specified proper pairs on $[0,n)$, with piecewise orientation and with gaps at most $g_0/5$ apart from negligible omissions. Each start has a prescribed unit shift on first outputs and return on the next first output. The two versions are fixed, including their orientations. They are kept in every positive list. We use $P$ for their number in this subsection. In the full-width case $P=0$. We require $P\le\epsilon_0 l/G_0$ with sufficiently small $\epsilon_0$, and charge $O(G_0 P)$ bits in total. The upper comparison can take $g_0$ large enough for both requirements.

Here are the additional exceptions allowed in the comparison. In the proper-list case, finding linearly many actual markers of the unwanted colour away from the cuts and the negligible strips permits exclusion by type I at width $j$. Indeed take a linear, sufficiently widely separated subcollection of such starts, insert them, dropping old starts within six, and keep the intervening proper starts. In an interval of a single orientation there are still proper starts on either side of each insertion within $O(g+1)$, by the original coverage. The radius is at most $100g_0$ for the scales used here, including when $g\le4g_0+40$. At joins and omitted regions one can trim further bounded strips. The lower list completes the covering in the upper comparison. This creates a type I witness. Thus if the type I exponent is sufficiently small, the number of such unwanted markers may be taken negligible by the first consequence of (68). We only need this exclusion for the one-colour tests, not in the definition of the positive classes. In either upper comparison use the same consequence at $n$ to assume that the actual lower wrong sites are negligible on each physical input carrying the lower list. A linear set there would give type II at $n$. In particular this applies to the actual first-output row when that child is used. Numerical margins are specified below.

### A preferred step and the extra erasure

In the mixed class keep an alternating set of widely spaced mandatory starts, as in (52). It can be thinned to an arbitrarily small fixed positive fraction. They oscillate together by one, and their number stays linear. Drop a negligible number at new boundaries if needed. The directed shift of (47) preserves them. All fixed-radius margins around the mandatory starts can be made special in the block count at the price estimated below.

In the one-colour class write $m$ for the number of available compatible wrong sites on the chosen list. Select a linear subset $A$ of as small a positive fraction as necessary, never exceeding $\alpha L$, where $\alpha$ can be chosen after all fixed spatial scales. The choice may be further restricted by the preceding step. Perform the ordinary edit on the selected proper markers and $A$. Clear the distance-one neighbours of $A$, and clear opposite zeroes in $[x-3,x+5]$ at every selected proper marker $x$, except the prescribed $A$. For an unmodified clean representative this requires no new edit. The possible second-output extensions at $x-2$ and $x+4$ have all their distance-one sources in this window. We do not clear all wrong zeroes on an ordinary edit. At the ends of the pieces ignore bounded strips. Write $V$ for the actual old-proper sites of $Y$ in the working interval, away from such boundaries. As before $G$ is available with new wrong sites $V$ and $Z$ is available with the old wrong sites $A$. Every retained parent survives at $Z$. Every retained shifted child on $G$ is compatible with every candidate in $V$, by the parent exclusions. All the effects of ends below are negligible.

Use the size separation in (68), item 2, at each node, with total removed probability less than $1/20$ on the roots. Prefer $G$ when $|V|$ is linear, and $Z$ when it is negligible. The nonpreferred choice is always $Z$. A negligible $V$ may touch negligibly many blocks. Outside these blocks and their neighbours, the geometry and the one-child local test are exactly those for empty $V$. Such a preferred $Z$ shortens every long gap by at least two in the distance between starts, up to negligible exceptions. Only one selected wrong site can interfere with a given long gap, since the separation exceeds its length with room to spare. At most one inward step can be lost. In particular we need no empty-$V$ assertion at a block actually hit by one of its members.

For a preferred $G$ with $|V|\ge32|A|$, choose the next wrong sites from $V$, avoiding obstruction of every surviving maximum gap that should be decreased at the next step. There are at most $|A|$ such gaps. Indeed a gap at the current upper bound can persist only by a hit at one of its endpoints, and each point of $A$ hits at most one long gap. Each such gap at the next step forbids at most two values. Even after excluding the negligible ends and taking a separated subcollection there are linearly many choices left. The new list may include extra free markers, but adding them cannot create a longer gap. We keep the witnessed parents if necessary when choosing the next list. All comparisons of maximum gaps here are comparisons with the current **bound** outside the negligible exceptions. Newly small gaps cannot grow to the current large bound.

The remaining case is a preferred $G$ with a linear $V$ but $|V|<32|A|$. At its child flag the **next** edit. The actual row there is $Y$, with fewer than $32\alpha L$ wrong sites in the working interval. In the upper comparison the lower wrong sites are negligible by the lower list and exclusion at $n$. Outside piece interiors there are only negligible margins. Retain a separated subcollection of $V$ of size $m_1$ linear in $L$, compatible with the new list. Put $s=\lfloor m_1/2^{100}\rfloor$. For each of its $s$-subsets $A'$ one may shorten $Y$ and erase **every other wrong zero below $j$**, putting in the ordinary prescribed proper markers as before and clearing the neighbours of $A'$. Ignore or clear bounded margins at the ends of pieces. Inversion of the extra erasure costs at most $h(32\alpha)L+o(L)$ bits. We can choose the common proper representatives for these edits from the compatible witness list; blocks near the pool can all be treated as special. The preserved proper list is needed only for the chosen continuation.

At least one such edit has $|V'|\ge32s$, where $V'$ is the next actual old-proper set in the working interval, with the current orientation. Indeed, otherwise on every second output $A'$ survives, while the number of missing proper sites through $j$ is at most
$$
                      2s+64s+o(L).
$$
For an upper comparison use the lower exclusion at the intervening first output, which still carries the lower list. For full width there is no such term. The margins cost $o(L)$. If a branch hits a short or exceptional index, it can instead be charged as a discarded path, with the cost for **all** attempted subset choices included. In the absence of such a branch, counting words with prescribed wrong set exactly $A'$ gives
$$
       C_{N,j}\ \ge\ {m_1\choose s}\,2^{-66s-o(L)}
                  \ \ge\ 2^{34s-o(L)} . \tag{70}
$$
This contradicts (67), since $s$ is linear. Choose a successful edit, and use it for the two outputs at the flagged node. Its $G$ has the large ratio of candidates and its $Z$ still retains $A'$. The next preferred step through $G$ can no longer be another small-ratio step. The flag is not an assumption about the old word after a nonpreferred transition. A $Z$ output does not need such a flag.

It follows that in three consecutive preferred steps the upper bound decreases by two outside negligible margins. For a negligible $V$ this happens in the corresponding step already. For a large ratio the next step can avoid all still delayed gaps. For the other first-output choice the flag forces the large ratio at the second step, and avoidance is possible at the third. The second and third steps only have to eliminate gaps still at the original bound. For a nonpreferred step the bound does not increase. In a bounded number of steps the additional exceptions from small $V$ and the piece ends stay negligible. This is the place where a statement for one wrong site alone would not have sufficed.

### The rate estimate for a round

**Reading convention.** The comparison in (50) uses the full auxiliary class for each test, closed under erasure at the tested bits with the prescribed data fixed. The roots themselves need not have this property. Charge the union of failures of attempted edits before making any favourable choice. The finite-tree selection and strict rate comparison are detailed in the companion paper on the power gain.

We verify that the relative block estimates survive the changes just made. For this paragraph suppose $j/L$ and $l/L$ have limits, with $l/L\to\lambda_0>0$. Use $s_g$ for the rate (68) of the positive class at scale $g$, on the chosen sequence of widths, not for an actual count. One can restrict the sequence further to approach this supremum. Let $E$ be an upper rate for the discards already indicated. These consist of short and time-boundary errors, the lower event at $n$ when relevant, and the type I exclusion in the one-colour case. All actual auxiliary tests need only *positive* upper witnesses, as in (50).

Use $M\asymp l/g$, $T=\lfloor g^{1/4}\rfloor$, $K_0=1200$ and $g_-=g-2\lfloor T/100\rfloor$. The mixed bound can be decreased at this same slower speed. At a node retain the representatives of (47), using pieces of constant orientation for the one-colour case. In that case first augment the available list by the compatible actual clean starts of the required parity. Keep extreme starts in poor and special blocks and their neighbours, using the original compatible starts around mandatory assignments. Adding compatible starts can only subdivide pre-existing gaps. Also mark blocks meeting a piece boundary, a negligible gap or a site of a negligible $V$ that is being treated as empty, including fixed neighbouring blocks. They number $o(L)=o(Mg^{-1/4})$ at fixed $g$. Their prescribed representatives and the information on such omissions add $o(L)$ to each exponent. We can give up coverage in a bounded enlargement of these strips, since that is still negligible. For the one-colour comparison, starts at which the wrong set might spoil an ordinary clean marker and all affected blocks may be made special. Preserving known compatible extremes there maintains the original gap calculation. For the mixed comparison treat blocks meeting the compulsory landmarks and their neighbours as special. If necessary use the representatives of the original covering instead of an actual marker near a landmark. In either case these extra special blocks number $O_{G_0}(\alpha L)+o(L)$ and the choices for them can be encoded in $O_{G_0}(h(32\alpha)L)+o(L)$ bits. These blocks can be excluded from all local tests. The same applies to blocks touched by the **additional** erasure at the flagged step. No test requires a density of unaltered sites in such a block.

For a one-block auxiliary test or a simultaneous test on several blocks, also prescribe a linear sublist of the compatible free wrong points, even when testing an input without any flag. This is possible on every reached positive list. The points can be chosen with cardinality at most $\alpha L$ but still linear, by the finite tree selection. In a mixed test prescribe a linear sublist of separated alternating markers. As in (50), include the extreme starts or covering representatives of the whole current list. These prescriptions are compatible. In particular the eligible auxiliary shortened word still has a witness for the same rate $s_g$, or is short. For the one-colour witness one keeps a subset of its original compatible starts, not arbitrary conflicting additional markers. The new sites of the shortened word need not respect any upper bound on the number of unwanted markers. Such a bound is never part of the auxiliary membership test.

For clarity about uniform counts, the membership restrictions just used have fixed positive lower fractions after selection of the tree and negligible margins. For any choice of deterministic witnesses or the existence of a witness satisfying them, the total number of long auxiliary outputs is at most $2^{(s_g+o(1))L}$ in the upper-limit sense. Otherwise passing to a subsequence contradicts the definition of $s_g$. Assignment identities need not be the same on the different outputs. Their recovery is paid for in the inverse exponent. At a flagged node the number of possible attempted subsets, their locations and the erased sets can all be bounded by $2^{O(h(32\alpha)L)+o(L)}$. We take the union of the discards for attempted choices even if the successful path is chosen by a rule depending on all those outputs. The subsets needed in (70) thus require no unpriced simultaneous success.

The change in the exponents (48), (50), apart from the stated $O(P)$ term, is at most
$$
                  O_{G_0}(h(32\alpha)L)+o(L). \tag{71}
$$
A set of blocks containing a linear number of changes due to compulsory assignments is harmless here only because $\alpha$ can be taken as small as needed **at fixed $G_0$**. We require its entire extra contribution to the number of untested blocks to be below $Mg^{-1/4}$, and its exponent through the whole tree to be smaller than any prescribed fixed fraction of the saving in (50). In a tested block the same local tests and accuracy as in (47) apply. The $P$ sites of the lower list are outside the tested interval except near its ends. There is no concentration condition on their distribution.


Here is the quantitative rate comparison. Start with a family of exponent within $\xi$ of $s_g$, passing to a subsequence realizing this lower bound up to $o(1)$. Choose $\xi>0$ arbitrarily small. There are finitely many levels in the tree. Perform the large versus negligible selection for $V$ while constructing it. If a disallowed node is encountered, mark it as a stopped path to be counted by inversion. At a node with several possible attempts for the flag use any successful one, counting roots with even one forbidden attempt in the error. A small $V$ need not be imposed as a hypothesis on a test output. The only role of its classification is in determining the branches and the negligible locations to omit. One may discard the small fixed fraction of ambiguous roots from the selection before doing the following estimates.

The saving for failure in $\lceil Mg^{-1/4}\rceil$ tested blocks is at least $c_7 Mg^{1/2}$ bits before the costs in (50). The crude inverse exponent to all nodes, including test costs, is
$$
           O\big(T(M\log g+P+\log^2 L)\big)
                   + O_{G_0}(h(32\alpha)L)+o(L).
$$
The main term is smaller than a fixed small fraction of the saving for $g$ sufficiently large. Choose $\alpha$ small and $\xi L$ smaller than another fixed fraction. Hence failure of the required tests, apart from the stated errors, removes a vanishing fraction of the near-maximizing roots, even though the rate used in the test was $s_g$. At each good node we have at most $O(Mg^{-1/4})$ failures and untested blocks. The constants for this comparison and the ensuing power saving can be fixed independently of $G_0$, since the terms depending on $G_0$ were made smaller than the prescribed allowances at each of its finitely many scales.

Use the same averaging argument as for (51). At every block remaining under test the emergence proof applies, since the one-child case has empty $V$ there, and both children elsewhere carry the recorded marker shifts. The $O(2^{K_0}Mg^{-1/4}\log g)$ account for spoiled local subtrees applies also to our varying excluded blocks. The three-step property just proved and the expectation bound give a path to $g_-$ with an aggregate $O(MTg^{-\delta_1})$ poor blocks. The path has fixed finite length and a linear number of mandatory witnesses remains with a common positive lower fraction on the selected roots. Inverting with (48) and (71) gives the rate inequality
$$
 s_g\le \max\left\{
   s_{g_-}+O\left(\frac{MTg^{-\delta_1/2}+TP}{L}\right),\
   E+O\left(\frac{T(M\log g+P)}{L}\right)\right\}. \tag{72}
$$
In this display ratios with $L$ denote their upper limits. Indeed if the second term does not already bound the near-maximizing input rate, the stopped paths take an exponentially small fraction. The remaining outputs in the first term qualify for its rate. To remove (71) and the near-maximizer error, for any desired positive tolerance choose a sufficiently close starting exponent, then thin to sufficiently small fixed $\alpha$ and make the finite tree selections. The lower fractions obtained may depend on that tolerance. The supremum over **all fixed positive fractions** at $g_-$ makes this legitimate. We require no uniform lower fraction as the tolerance tends to zero. This also explains why the final family is obtained by taking a fixed tolerance within the remaining strict margins.

Summing the first increments by dyadic scales as after (51), and taking the largest individual error increment, gives for any sufficiently large terminal cutoff $g_f$
$$
 s_{G_0}\le
 \max\{s_{g_f},E\}
 + O\big(\lambda_0 g_f^{-\delta_2}\big)
 + O\left(\limsup G_0P/L\right) , \tag{73}
$$
with an absolute $\delta_2>0$. A last fixation of the covering representatives may be included: the logarithmic price is $O(l\log g_f/g_f)+o(L)$ plus an arbitrarily small fraction of $L$ for a thinned set of witnesses. In the one-colour case the assigned starts can be a subset preserving the bounding gaps and compatibility with the chosen sites. In the mixed case retain the alternating landmarks with the covering. A cut at a phase boundary or across an exceptional strip is priced as a negligible omission. In taking the supremum the price of witness locations is arbitrarily small because only a positive fraction is required. The option of fixing the finite list is used **after** obtaining the required rate.

## Choice of scales and the extremal exponent

We now specialize the estimates and give the order of choices. Choose $0<\delta<c_2/4$ as in the ThreePower input, $1/2<r<1/(2-2\delta)$ and $\eta=(1-r(2-2\delta))/2>0$. Fix a terminal cutoff $g_*$ in (73) so large that the main loss on an upper interval is less than $10^{-6}$ of the length of that interval, leaving room for the lower assignments and fixation. Use the terminal tests with gap or radius at most a fixed multiple of $g_*$, choosing a corresponding large fixed $B$ for the mixed test. They need a bounded number $R_*$ of terminal steps. Take $\sigma>0$ as small as needed for those steps in the prefix version described below, also small relative to $\eta$ and the exponent of ThreePower. Choose a full-width cutoff $g_1$ so large that the loss in (73) and fixation applied on the whole width is less than $10^{-7}\sigma j$. Take $g_0$ sufficiently large after $g_1$ to make the lower-net costs through the upper comparison and terminal steps negligible compared with the allotted **fixed** fractions of $D$. In particular $g_0$ can be larger than any specified multiple of $g_1/\sigma$ and $(\log g_0)/g_0$ can be made arbitrarily small. Use the whole-width cap with this $g_0$ and choose $c$ with $4Ac<\eta/2$. This completes the choice of constants used in formulating (67). No terminal step on the main band requires time proportional to $g_0$.

At $J=\lfloor(2-2\delta)L\rfloor$ use the no-landmark mixed preparation from Theorem 19 up to a radius $g_1$, at loss less than $10^{-7}\sigma J$. It starts from all long inputs. This use of the original full mixed covering estimate requires no linear constraint on markers, no lower assignments and no positive witness besides coverage. It is the only use of scales growing with $N$ in this section. The estimate still applies because the short bound (67) is sufficient for all those tests. Now remove the power exceptions of ThreePower. There are still at least $N^{1-\eta/2}$ inputs, each with a linear number of disjoint exact pairs at distance three below $J$. Either linearly many changes of colour occur on a subfamily of this exponential size up to $2^{o(L)}$ factors, or we may suppose the number of changes is negligible. This dichotomy follows from item 1 after (68), or by subselection of a median. In the latter case cut at the colour changes. On each resulting piece the markers have maximum gaps at most $2g_1+2$ away from the cuts. Each distance-three pair inside a piece gives an actual wrong site. Only a negligible number of disjoint pairs cross the cuts. Thus we obtain II. This proves that the following supremum is at least $3\eta/2$:
$$
       \Lambda=\sup\limsup
            \frac{\log|\mathcal A_N|-ri}{L}, \tag{74}
$$
where $2cL\le i\le J$ and the families have either of the two initial witnesses. We can choose one type along a subsequence.

Take a near-maximizing sequence with width $j$, family size $Q$ and
$$
 \log Q\ \ge\ rj+(\Lambda-\kappa)L,\qquad
       0<\kappa<10^{-8}c\sigma .
$$
Pass to a further subsequence so $j/L\to x$ and $\log Q/L\to q_0$. Here $q_0$ is an exponent of a finite count, unrelated to the blocked-site parameter. By the whole-width cap $j>4cL$ eventually, and $Q\ge 2^{rj+\eta L}$. At any sequence of widths $i$ with $2cL\le i\le j$ the upper exponent of either type is bounded, in the notation of (68), by the upper limit of
$$
             \frac{\log Q-r(j-i)}{L}+\kappa . \tag{75}
$$
Take $D=\lceil\sigma j\rceil$, $n=j-D$ and $\lambda_0=\sigma x>0$. We first consider the rate of type I at these same widths $j$ and along the chosen sequence allowing further subsequences. If it is at least $q_0-\lambda_0/1000$, use the mixed case with that initial lower bound on the rate. Otherwise the one-colour case has rate at least $q_0$, and we may use the type I exception at rate at most $q_0-\lambda_0/1000$ in (72). The conventions regarding upper rates remain valid after passage to subsequences.

In the chosen case reduce on the whole width to $g_1$ by (73). In I the initial radius is $100g_0$. In II use the compatibility preparation with $4g_0+40$. The short errors have rate at most $x/2$ and the one-colour case has in addition the stated type I exception. The initial exponents exceed these error rates by much more than the total comparison loss. Obtain a family with loss less than $D/10000$ from $Q$ in II and less than $D/500$ in I. Fix the list if necessary within the same allowances.

The data below $n$ now have a negligible number of switches. Indeed in I a linear number of switches there would qualify at $n$ after trimming the endpoint. In II the piece count already has the required order. Discard these lower exceptions by (75) with $j-i=D$. In II only a negligible number of the free wrong sites from the list can lie below $n$, by the same exclusion. In I linear switching remains in the upper band. Retain the lower proper orientations, cutting at switches, with one marker near each point of a grid of spacing $\lfloor g_0/100\rfloor$ within the pieces. Omit bounded end strips and any negligible exceptional regions. We can require the two oscillating phases of this sparse list, the initial one and its simultaneous unit shift. This means we keep the first list, and on a first output we require its corresponding shifted list, not that both shifts be free initially. Select its locations and orientations at cost $O((j/g_0)\log g_0)+o(L)$, choosing the indicators of negligible exceptions and cuts separately. The lower lists on each piece have gaps at most $g_0/5$ apart from negligible omissions.

Apply (73) on $[n,j)$ with initial parameter at most $4g_1+40$, preserving that fixed lower list in its two phases. All lower wrong sites on physical inputs can be taken negligible by (75), since the lower witness is now present. This applies at intervening first outputs, including any needed in (70). Whole-width type I in the one-colour case is still a valid exclusion because the lower list and the upper list or its modified mixed witness give a covering of radius at most $100g_0$ with only negligible omissions. The new lower-list term in (73) is $O(g_1 j/(g_0L))$ and fits by the choice of $g_0$. In particular these exclusions have ample strict margins, also on the paths needed to test an extra erasure. Fix the resulting upper covering and a sufficiently small positive fraction of the linear witnesses. The new total loss can be kept below $D/2000$ in II (before the type I exclusions end) and below $D/100$ in I. In II the fixed wrong sites are compatible with the prescribed upper pairs. In I a linear number of changes is preserved by keeping explicitly the thinned alternating set. The switches and the wrong sites need no common fraction across the two applications of (73).

## Reset and the finite terminal budget

We have used the lower event at $n$ only at a cost much smaller than $rD-\kappa L$. Install the lower sparse list, erase the actual wrong zeroes below $n$, and impose the upper pairs and in II the selected wrong sites. Clear interference around the imposed sites as in the reset in Theorem 17. There are only negligibly many wrong zeroes to erase on the lower interval by (75). Within the upper band the number of imposed sites is $O(D/g_*)$ plus an arbitrarily small fixed fraction of $L$ and negligible boundary losses. This follows by the representative choice in (73). The actual first output carries the shifted lower list and so has negligibly many lower wrong zeroes. At the second output this gives the full lower proper parity except negligibly many sites, and the prescribed isolated upper positions survive. Interactions across all piece boundaries, including the join at $n$, affect only a negligible set. The total loss can be kept below $D/10$.

We justify paying for the terminal tests with this lower prefix. A loss $b$ means at least $Q2^{-b}$ physical inputs, up to factors $2^{o(L)}$. We always have the fixed lower orientation on pieces and all its proper sites free apart from negligible omissions. At a terminal step set
$$
         d=\lceil A_1(b+D+j/g_0+\kappa L)\rceil,\qquad i=j-d,
$$
where $A_1$ is a sufficiently large absolute constant. The following step has total loss bounded by
$$
                     b'\le C_8(b+D+j/g_0+\kappa L)+o(L). \tag{76}
$$
We choose $A_1$ to include the costs of fixing upper subsets and projections. If a bound rather than the exact loss is used, it is the same on every branch. With $R_*$ fixed, all such $d$ and $b'$ are at most $C_*D$ after enlarging $C_*$ independently of $\sigma,g_1,g_0,c$. This uses $j/g_0\le D$ and $\kappa L<D$. At the stage of choosing $\sigma$ require $C_*D<j/4$ and $C_*D<\eta L/10$, uniformly at $j\le 2L$ for large $L$. Thus $i\ge 2cL$. These choices also justify all short and boundary discards.

Here are the details of (76). Use the same two shortenings as in (6). In the first one eliminate all wrong sites through $j+25$ except the desired upper set. For the mixed test the pattern in $[n,j)$ is any specified separated marker union for that transport. For the other test it is the selected $A$ and the indicated proper positions. Fill the intervening strip $[i,n)$ on the lower proper parity subject to no two omissions at physical distance four (two steps along a parity track), separately on each usable piece. At a negligible number of missing sites or end margins remove a bounded neighbourhood from the strip requirement, keeping at least four physical columns as a margin at each exposed edge. The total number of strip choices remains at least
$$
                2^{(d-D)\log\varphi/2-o(L)} .
$$
Indeed the remaining intervals have total length $d-D-o(L)$, and filling a bounded margin on each uses only $o(L)$ bits. Prescribe a sparse lower grid below $i$ as in Theorem 19, omitting sites affected by the missing places or piece ends. It transmits at both first outputs and costs $O(j/g_0)+o(L)$ per edit. It supplies the lower event for (75) whenever there are linearly many actual wrong zeroes in that prefix.

The possible old masks of wrong sites below $j$ cost $O(D)+o(L)$ bits, with the upper part simply encoded literally. For the lower part use the full free lower parity apart from negligible exceptions. For each distinct lower wrong mask one input accepts at least $2^{n/2-o(L)}$ words with that mask and arbitrary available proper subset, setting the upper zeroes empty. These word families are disjoint, and the layer has at most $2^{j/2+o(L)}$ words by (67). This proves the claimed cost independently of the variation in the lower exceptions. The proper strip bits cost $(d-D)/2+o(L)$. Including upper data and shortening, the net first inverse cost is at most
$$
          \theta d+O(D+j/g_0)+o(L),\qquad
                            \theta=(1-\log\varphi)/2 .
$$
At the first output remove linear lower wrong sets via (75) at $i$. They are already excluded except negligibly on the dense strip by the distance-two argument of (8). This gives both the near-complete lower proper part at the **second output of this first edit** required for (69), and the absence, up to negligible exceptions, of lower wrong sites in the actual intermediate $Y$. The first output has its new proper strip free apart from negligible omissions, by the same double exclusion of neighbours as in (6). It has the required upper children and candidates. Fix the upper projection data for the current branch at cost $O(D)$.

Shorten $Y$ with the shifted lower grid, the new proper strip and the selected upper sites. In the wrong-site test these sites are the indicated compatible children and $V_A$, and in the mixed test they are the next prescribed markers. They are isolated outside negligible margins. The old lower wrong sites now cost $o(L)$, and the same entropy estimate applies. Remove linear lower wrong sets at the next first output by (75). The second successor of this second shortening restores the near-complete lower proper parity and preserves the selected upper sites, ready for the next step. Both removals fit because
$$
        b+2\theta d+O(D+j/g_0)+\kappa L+o(L)<rd
$$
with a strict fixed linear margin, by $2\theta<r$ and the choice of $A_1$. As in the previous proofs the error comparisons are made after accounting for the inverse counts. The exceptional margins and orientation changes can be held fixed on subfamilies or encoded by $2^{o(L)}$ choices, including at the transitions from one piece to the next. All the $o(L)$ losses are uniform in the sense required for the terminal tests. For example, on any proposed sequence of branches the slow threshold removal from (75) applies to **all** rows at that width carrying a qualifying grid, independent of the particular upper subset. If the needed uniform conclusion failed, a violating sequence of branches would give the same contradiction to (75). This proves (76).

We can therefore run the mixed or wrong-site terminal test at the upper cutoff. Both contradict (67). This proves (65) on the proposed argument. For $X=2^{j+1}$ from (65) we have
$$
        D(X)\ge 2^{\lfloor j/2\rfloor+\zeta L}.
$$
Since $j<2L$, any fixed $0<\epsilon<\zeta/2$ works in (66) for these unbounded cutoffs. $\square$

**Status and points for review.** This is a proposed power improvement for the true greedy walk. It is not a corollary of numerical growth or of an assertion about all legal schedules. The finite positive-fraction choices, the flag in (70), the two error terms in (72), and the simultaneous margins in (75)–(76) require close review. The case of negligible $V$ uses only that a negligible set of fixed blocks is affected. It does not assert the absence of all candidates. Nothing here gives a positive density, and no exponent close to one is inferred. The argument supplies a strictly positive but unspecified increment over $1/2$ at some scales.

# Exact closure under the consequences of one row

This is a separate structural result. It sharpens the conditional growth estimate in Hierarchy §§1–4 (in the earlier directory H, bundle/proofs). It does not use any of Theorems 15–20. We obtain both a larger language and an obstruction to improving its exponent by iterating the same implications.

**Theorem 21 (finite certificate).** Put $M_i=\{i,i+2\}$ and $T_r=\bigcup_{j=0}^{r-1}M_{7j}$. Start with the masks guaranteed recurrent by the marker construction of Hierarchy under the hypothesis that $T_r$ is recurrent for every $r$. Close the family under taking subsets and the following operation, arbitrarily many times. Realize one mask as the exact zero set in an arbitrarily late row. At any one time offset take all sites whose freedom is forced by the zeros of this row alone and the nonattack constraints. One can take any subset of the resulting sites, using the same offset for all of them.

The resulting family of finite masks is **exactly** the language of the 17-state automaton below. Its count in $I_k$ is $\Theta(\beta^k)$, with
$$
          1.5754438227789329<\beta<1.5754438227789330 .            \tag{77}
$$
In particular, under the stated recurrence hypothesis,
$$
            D(X)\gg X^{\log_2\beta},\qquad
                  \log_2\beta=0.65575831161\ldots               \tag{78}
$$
for all sufficiently large $X$. The former guaranteed exponent was $0.65367526\ldots$. The new exponent is also the limit of this method with these seeds. An argument using alternatives across different outputs, their common predecessors, or the order of occurrence of multiple words need not obey that limit. The hypothesis on $T_r$ has **not** been established here.

## The four operations and the automaton

For a fixed finite set $P$ of zeroes write $[a:b]_P=\{i:N_a(\{i\})\subseteq N_b(P)\}$, with all neighbourhoods clipped at zero. The four outputs at offsets $0,1,2,3$ are
$$
\begin{aligned}
 L_0(P)&=[1:1]_P\cap[2:2]_P,\\
 L_1(P)&=[1:2]_P\setminus N_2(P),\\
 L_2(P)&=[2:2]_P\setminus N_1(P),\\
 L_3(P)&=[1:2]_P\cap[2:1]_P.
\end{aligned}\tag{79}
$$
Indeed, the two neighbours before and after the central row at temporal distance one avoid $N_2(P)$, and those at distance two avoid $N_1(P)$. Testing all possible sources gives (79). For each failed test separately we can put just the offending source in the indicated other row, unless it is already in $P$. The remaining rows can be empty. This gives a legal local array preventing the asserted freedom. No greedy history is asserted for these separating arrays. At earlier offsets one can use a source further back than these four neighbours. At offset four or later there is likewise always an unconstrained earlier source. These observations justify the precise scope of the operation. In particular (79) does not give a list of the options simultaneously realizable by choosing the next row.

Read the columns in increasing order with letter 1 for a member of the mask, that is, a displayed zero. Start at state 0, reject on a dash and accept at every numbered state. Any number of trailing 0 letters may be supplied. The two parts of the table describe one machine.

| State | 0 | 1 | State | 0 | 1 |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 2 | 9 | 11 | – |
| 1 | 3 | 4 | 10 | 12 | 9 |
| 2 | 5 | – | 11 | 13 | 9 |
| 3 | 6 | 7 | 12 | 14 | – |
| 4 | 8 | – | 13 | 15 | 2 |
| 5 | 7 | 7 | 14 | 16 | 9 |
| 6 | 6 | 9 | 15 | 3 | 9 |
| 7 | 10 | – | 16 | 6 | 4 |
| 8 | 9 | 9 | | | |

For example the earlier test fails for $\{2,9,12\}$. Yet the old language contains $\{1,3,6,8,13,15\}$, whose first output contains all three desired sites. A two-stage example is
$$
\begin{aligned}
  \{1,3,6,8,13,15,20,22\}&\longrightarrow
           \{0,2,7,9,12,14,19,21\}\\
      &\longrightarrow\{3,8,15,18\},
\end{aligned}
$$
where each arrow takes a subset of $L_1$. The last mask fails the old test and cannot be obtained by just one such arrow from an old mask. Only the first 22 columns of such an input could affect it. A direct scan in the supplied test checks this statement. The new language still fails for $\{3,6,9\}$. Indeed the word 1,463 with just this mask is already present at index 596.

**Upper certificate.** Let $\mathcal B$ be the automaton language. A finite product checks its invariance under the four operations and deletion. Keep the two current states of the parent and output, the preceding eight letters of the parent, and the centre position $p$ of the next nine-letter window, beginning at $-4$ and saturated at 4. At each step read one admissible parent letter, complete the window and choose any legal output bit according to the test (79). At $p<0$ emit nothing. Otherwise the bit can always be 0, and may be 1 only if the corresponding test passes. For deletion just require the centre to carry a 1. Drop the oldest input bit and advance the centre. Negative columns are empty and the neighbourhoods of a tested position are clipped before inclusion is checked. No output rejection occurs in any reachable state. The respective product counts, including the initial states, are 511, 378, 529, 360 and 509. Zero continuation deals with the right edge. All these checks are in checks/closure.py.

## Lifting all accepted words from the old language

The more difficult direction is that the machine adds no inaccessible words. We give the invariant and the complete finite test for it. It is important to use the half-line. Replacing the first three states by an interior rule would, for example, change the answer at the first possible gaps of three.

Recall the earlier language. Each desired site $i$ needs a start among $i-3,i-1,i+1$ which is nonnegative. Ordered starts must have gaps at least seven across changes of parity. Choosing the first possible start greedily is exact, since a smaller start never tightens the constraint on the next one. This is the argument of Hierarchy §3. After the first occupied site $i$, the state $s$ is 2 if $i=0$, 1 if $i=1,2$, and 0 otherwise. At each successive gap $d$ between occupied sites replace it by
$$
 s'=\begin{cases}
       \max(0,s-d/2),&d\text{ even},\\
       \max(0,s+(7-d)/2),&d\text{ odd}.
     \end{cases}
$$
The old language requires $s\le2$. It contains the original separated marker sets too. For a marker at $a$ the two desired positions can use starts $a+1,a+1$, and the starts so obtained remain separated across colours.

For $m\ge2$ write $B_m$ for the words accepted by the displayed machine with $s\le m$ throughout. We have
$$
 \text{old language}=B_2,\qquad
 B_{m+1}\ \subseteq\ G(G(B_m)),\qquad
                G(\mathcal A)=\bigcup_{P\in\mathcal A}2^{L_1(P)} .
                                                               \tag{80}
$$
Here $2^S$ means the family of subsets. Every finite accepted word has some finite maximum $s$, so (80) proves the reverse inclusion by induction. At the left edge one application in place of two would fail, as the two-stage example shows.

Use a running signed integer $v$, initialized to $-8$ and set just after the first occupied site to $2s-1$. Thereafter on reading 0 or 1 respectively apply
$$
 u_0(v)=\max(-8,v-1),\qquad
 u_1(v)=\max(-1,\ v-1+7{\bf1}_{v\ {\rm odd}}).                  \tag{81}
$$
This is simply the gap formula evaluated one vacant position at a time. Values below $-8$ have the same continuation as $-8$ and can be dropped. For initialization make copies 17, 18 and 19 of states 0, 1 and 3. Their transitions are $(18,2),(19,4),(6,7)$, respectively. Start at 17, putting $v=-8$ on a 0 in any of these copies and $3,1,1$ respectively on a 1. All other states use (81), also when the first occupied site is at least 3. The cap for $B_m$ is $v\le2m-1$. The inclusion of the old language in the machine follows by a product of the cap-three counter and the table. There are 41 reachable states and no failure. The converse in the base case follows from the definition of $B_m$.

### Certificate for the induction step

The target word has cap $2m+1$. Its state records the automaton position, counter $x$ and distance $z=2m+1-x$ from its cap. Read a target prefix of length $n$. Simultaneously maintain a list of possible parent prefixes of length $n+6$ and intermediate prefixes of length $n+3$. Each item is a separate existence assertion for this **same** target prefix. All the intermediate ones must be in the first output of the parent, and every target one in the first output of the intermediate. No additional membership condition is imposed on the intermediate. It is harmless to discard choices with adjacent intermediate ones.

The key of a list item is the parent automaton state, its last six letters $U$, the last six intermediate letters $W$ (left padded with 0), and a parity bit. The numerical annotation $h$ gives the following precise assertion about the true parent counter $v$:
$$
           v\le x+h,\qquad v=-8\ \text{or}\ v\equiv x+h\pmod2 .
                                                               \tag{82}
$$
The parity bit is that of $x+h$. All parent prefixes have respected their own cap $2m-1$. We restrict $-12\le h\le12$. If two items agree on the key, the smaller $h$ suffices for both assertions. Dropping items is always safe for a lower certificate.

* Initialize by enumerating the first six parent letters with cap three, valid for every $m\ge2$. As the last three are read, emit the first three intermediate letters, testing membership in $L_1$ on their seven-letter windows. The first test uses the half-line rule. Set $x=-8$. The initialization gives 28 items.
* On a target letter $b$ with new counter $y$, try both parent letters, updating the parent machine. Compute the upper estimate $v'$ by applying (81) or its initialization to $x+h$. Omit the branch if $v'>x+z-2$ or $v'>y+12$. Otherwise use new annotation $v'-y$, rounded up if necessary to the smallest integer at least $-12$ of that same parity. The cap remains valid since $y\le x+z$. Rule (82) is preserved. Indeed each map is monotone on a parity and the saturated value $-8$ causes no problem on either letter. From $-8$ a 0 preserves saturation and a 1 gives the least possible updated value. For example, with a large negative estimate error it is **not** valid to round to a different parity.
* Append the new parent letter to $U$ and emit any permitted intermediate letter at its centre, three columns later than the current target site. Append that letter to $W$ and test the requested target letter at the new centre. At column zero omit the missing source on the left. Elsewhere, if $u$ denotes the seven-bit integer with the rightmost site least significant, a 1 can be emitted precisely if bits 1 and 5 are both clear, some bit in $\{0,4\}$ is set and some bit in $\{2,6\}$ is set. At zero only bit 1 and the first pair need testing. Retain the last six letters of each window. If the word ends now, the finite prefixes can be used as they are, since the windows tested contain all relevant sites.
* For a given target state we may discard a new list if a previously kept list makes only weaker assertions. Each key in the old list must then be present in the new one with an annotation no larger than before. We can continue the new prefix using the very same weaker invariant already checked. This argument copies no preimage between distinct target words.

To check all $m$ with finitely many states, store each of $x,z$ below 26 exactly, and otherwise by its representative 26 or 27 of the same parity. This suffices for every transition in the test. For a large $x$ the two values $x$ and $x+2$ at the bottom of its class cover retreat across the clipping point and staying above it. In this range the changes in the true target counter are either $-1$ or $+6$, and the parent upper update also has no floor effect since $x+h\ge14$. The special initial states are no longer in use there. A large $z$ changes by at worst $-6$, so its lowest four representatives, spaced by two, cover all resulting clipped states. The parent test with a large $z$ is automatic, since $v'\le x+18$ there, including initialization with $x=-8$. Thus it is safe to use 26 itself for that one test. Initial labels are covered by $2\le m\le52$ in the enumeration, because all larger ones have the same clipped $z=2m+9$. The search keeps all possible changes of the clipped pair independently, even if a particular prefix would preclude some of them.

The queue starting from these labels closes without an empty list. It keeps 7,415 lists across 3,137 target states and tests 14,378 outgoing cases. By induction on the target prefix, at least one kept list is valid for each actual prefix. A final list gives the two finite preimages required by (80). This proves the claimed generation, with no arbitrary bound on the number of rounds.

## Growth, independent checks and scope

Let $A$ count the two transitions between numbered states in the table, with both counted if they have the same destination. States 0 and 1 are transient, states 2 through 16 form one strongly connected class with a loop. The characteristic polynomial of $A$ is $t^4(t+1)$ times
$$
 t^{12}-2t^{11}+t^{10}-t^8+2t^7-3t^6+3t^4
              -6t^3+9t^2-12t+6 .
$$
For the positive vector $v=A^{220}{\bf1}$, the certificate bounds every ratio $(Av)_i/v_i$ strictly between the rational endpoints in (77). The Perron root of the accessible primitive class therefore satisfies (77). This also gives the count $\Theta(\beta^k)$ by Perron–Frobenius, and (78) by counting the accepted words at layer $\lfloor\log_2 X\rfloor-1$. The upper bound for the method counts masks on a full width, including any number of forced steps outside that width before restriction. Such restriction is just deletion followed by removal of trailing zero letters. No extra choices from high locations have been silently excluded.

An independent implementation in the same file uses direct sets of integer masks, the old first-possible-start rule and neighbourhood bit shifts. At width 19 the three counts for zero, one and two first-output steps are 6,079, 6,151 and 6,178. The last equals the machine count. At width 21 the counts are 15,026, 15,305 and 15,359. These finite language checks imply no recurrence.

Closure21.lean establishes the real greedy implications in (79), lifting by arbitrarily late exact rows, the two-stage relay, and parts of (82) including the signed rounding. The reachability products, the unbounded-cap certificate and the spectral calculation are executable integer proofs in Python. They are outside the kernel-checked part. In particular the 756 observations are not inputs to those proofs. $\square$


# Two successive free sets exceed the one-row limit

**Theorem 22 (joint outputs).** Assume $T_r$ is recurrent for all $r$. Then, with the same meaning of the implied constant as in (78),
$$
 D(X)\gg X^{\log_2\lambda},\qquad
 0.655759353972652<\log_2\lambda<0.655759353972653 .          \tag{83}
$$
This beats (78) by just over a millionth in the exponent. The point is a **strict** gain even over unlimited iteration of (79). There is also a result requiring only recurrence of $T_2$. At least one of $\{1,4,6,8\}$ and $\{2,5,7,9\}$ must then be recurrent. In particular at most three of the four exceptional pairs $03,14,25,05$ left by the two-marker argument in Hierarchy §2 can still fail.

**The low alternative.** The seed $\{1,6,8\}$ lies in the old two-run language, using the starts 0 and 7. Take it as an exact row. The next free set contains $5,7,9$. If the next row uses 2, the second claimed mask is free. Otherwise the second free set contains 4, since 3 and 5 are absent in the seed and 6 on the intervening row is excluded by 8 on the seed. It also contains every seed site. In general an isolated site of an exact row survives to the second free set, by legality at distance two in space on the intervening row. One of the alternatives holds arbitrarily late. Both listed masks fail the half-line machine.

## A coupling for the background

For interior words let $\mathcal A$ start at state 6 in the table of Theorem 21. This is the machine after three initial absent sites. It has 15 states. A finite accepted mask can be translated sufficiently far to the right to obtain a recurrent mask, under the hypothesis of (83). All computations in this section are on integer columns, with a fixed translation at the end. On the full line write $G(U)$ for $L_1(U)$, now acting on a set. A site lies in $G(U)$ exactly when neither of its distance-two neighbours is occupied, and each of the pairs of offsets $(-3,1)$ and $(-1,3)$ contains an occupied site.

Here is the useful simultaneous lifting fact. For every $S\in\mathcal A$ there exist finite $X,V$ such that
$$
     X\in\mathcal A,\qquad V\subseteq G(X),\qquad
                     S\subseteq X\cap G(V).                    \tag{84}
$$
Only a constant margin is needed. Thus the same background is available on the second output and after a relay through the first one. Individual surjectivity of two maps would not imply this.

We give an exhaustive finite proof, in checks/joint.py. Start the machine at 6, renumbering by breadth first search with 0 before 1. The initial state becomes 0. For every state a product with the initial state checks that an accepted continuation, or any of its submasks, is accepted from the initial state. This proves closure under taking factors and subsets. All accepted masks have isolated sites. Maintain a state of the machine reading $X$ and six previous bits each of $X,V$. On appending a bit of $X$ at $i$, append any bit of $V$ allowed at $i-3$ by the new seven-bit window of $X$. This determines whether the target may have a 1 at $i-6$. Both the oldest of the seven $X$ bits and the test for $G(V)$ must be positive. The target may always have a 0. Initialize both memories with zeros and take thirteen steps with no target ones. Keep all possible entries (207 at this point). Starting with this list and the initial target state, read any allowed target bit and take the union of possible successor entries, with the new target state. The search closes on 133 product states, testing 249 transitions. No list is empty. The surviving finite prefixes, padded on the right by zeros, witness (84), since no window is tested before it is complete. In the indexing just used the first target site is 7 and twelve further columns of initial padding suffice to work entirely away from the boundary. All data needed for a length-$n$ target use width $n+O(1)$.

## A local modification with two possible reports

Within $S$ mark every occurrence of the **exact** word on positions 1 through 27 with occupied sites
$$
 Q=\{1,3,6,8,18,20,25,27\}.
$$
Occurrences can overlap. Let $J$ be **any subset** of them. We shall construct two recurrent extensions of $S$. Together they report every selected occurrence, and report none of the others. In its own coordinates each report replaces $Q$ by one of the three patterns
$$
 P=Q\cup\{13\},\qquad
      A_{10}=P\cup\{10\},\quad A_{16}=P\cup\{16\},\quad A_{23}=P\cup\{23\}.
                                                               \tag{85}
$$
Here $P$ is the auxiliary input, the three $A$'s are the reports. Each report is outside $\mathcal A$. The following three submasks respectively already fail the machine:
$$
 \{10,13,18\},\quad \{8,13,16\},\quad \{3,8,13,20,23\}.           \tag{86}
$$

Take the lift (84). In $X$ replace the region $[1,27]$ of each selected occurrence by $P$ to form $X'$. The only possible changes are in $[10,23]$, by isolation and the eight sites already required. This substitution stays in $\mathcal A$. First remove the extra sites there to leave $Q$. For each of the nine possible states just before an accepted $Q$, the two words $Q,P$ have the same final state 1 in the renumbered machine. The other six starting states do not admit $Q$. Distinct occurrences overlap only at displacements 24 and 26, and the changed parts miss these overlaps. Thus the substitutions can be performed successively. Every site of $S$ belongs to $X'$. Also position $-2$ is absent at each selected occurrence, since $Q\cup\{-2\}$ fails the interior machine.

Realize $X'$ as an arbitrarily late exact row at $t$ and denote the next actual zero mask by $Y$. By taking an infinite subsequence, fix all bits of $Y$ relevant to the modifications. Let
$$
 U=\{0,2,7,9,17,19,24,26\},\qquad W=U\cup\{12,14\}.
$$
The first free set contains $U$ at every selected occurrence, by the test for $G(X')$. In particular the test at 0 uses the absence of $-2$, and the test at 26 uses the absence of 28. The second free set contains all of $X'$ by isolation.

* If 12 is absent in $Y$, then 10 is in the second free set. Its neighbours 9 and 11 are absent in $X'$, and a source at 8 in $Y$ is excluded by 6 in $X'$. Report $A_{10}$ on this second output.
* Otherwise, if 14 is absent in $Y$, then 16 is in the second free set. A source at 18 in $Y$ is excluded by 20 in $X'$. Report $A_{16}$ there.
* Otherwise $W$ is in the first free set, since both extra sites occur in $Y$. We will report $A_{23}$ via the relay.

Delete all unneeded sites of the second output to leave exactly $S$ and its assigned reports. This gives one recurrent word. In $V$ replace sites $[0,26]$ of each selected occurrence by $W$ for the last case, $U$ otherwise. Call the result $V'$. These replacements agree on any overlap, including displacements 24 and 26. The new sites are all free on the first output. Any retained outside site is still in $G(X')$, as the changed sites of $X$ are at distance at least four from it. Hence $V'$ is recurrent. It may now be realized as an **exact** row at arbitrarily late, possibly different, times.

In $G(V')$ we retain $S$ and obtain the remaining reports. Here are boundary details for that assertion. Relative positions $-1,27,29$ of $V$ were absent since $1,25,27$ lie in $G(V)$. They stay absent after neighbouring replacements. In particular starts of two occurrences cannot have displacement 27, which would give adjacent sites in $S$. Displacement 29 is impossible by the exclusion at $-2$ for the later occurrence. With these exclusions, even with arbitrary occupancies at $-2,28,30$, the $U$ replacement gives all of $Q$ and the $W$ replacement all of $A_{23}$. For a site of $S$ outside the pattern only $-3,-1,29$ need checking against this replacement. Position $-2$ was excluded above and 0 and 28 are impossible by isolation. For $-3$ the added 0 suffices on the right, and for $-1$ both 0 and 2 are present. For 29 the added 26 suffices on the left. The other required presences or absences are unchanged by this replacement. The checks apply successively, since replacements preserve the excluded positions at all other selected sites. These local tests and the overlaps are included in the finite certificate. Taking exactly $S$ and the assigned relay reports thus gives the second recurrent word. No simultaneity of different exact realizations has been assumed.

## Decoding and the strict improvement

Each resulting word determines its background $S$. To see this, search for the exact three report words. All genuine reports are still exact because the overlap portions are untouched. A spurious report would have the corresponding forbidden core (86). For each possible proper overlap of two reports the core of either misses the two sites changed by the other. Indeed every such overlap is at displacement 24 or 26 except $A_{23}$ followed by $A_{10}$ at displacement 17. In this last case the changed sites of the first word are 13 and 23 while the second core starts at 27. The second word changes positions 27 and 30 while the first core ends at 23. Thus even if several reports overlap a putative false report, its entire core would have been contained in $S$. This is impossible. Restore all exact reports to $Q$ to decode.

Suppose $S$ has $m$ marked occurrences. As $J$ varies, the ordered pair of words just produced determines $J$ by the union of the two report lists. Thus if $b(S)$ different recurrent words occur in the union of both outputs over all choices,
$$
                     b(S)^2\ge 2^m.                              \tag{87}
$$
This avoids a loss for predicting the distribution of the reports. By decoding, contributions from distinct backgrounds are disjoint.

To sum (87) give a weight $\sqrt2$ to each completed $Q$, including overlaps. In addition to the current state of $\mathcal A$ store the length $l$ of the longest suffix equal to a proper prefix of $Q$. On a letter append it to that prefix, count a possible completion and update $l$ by the same longest-suffix rule. There are 46 accessible states and 76 edges. If $M$ is the resulting weighted transition matrix then the weighted sum for length $n$ is $(M^n{\bf1})_0$. With $v=M^{260}{\bf1}$, the integer test in $\mathbb Z[\sqrt2]$ gives
$$
     1.5754449610528556<(Mv)_i/v_i<1.5754449610528557
$$
in every coordinate. Define $\lambda$ as the spectral radius. The lower bound in (83) can use any number strictly below the left endpoint here, or $\lambda$ itself by restricting to an accessible class attaining the spectral radius and comparing with its positive eigenvector. The logarithm bounds in (83) are verified by the first 34 terms for $2\operatorname{arctanh}((x-1)/(x+1))$ with geometric tail bound. The common translation and the leading bit cost only an absolute number of columns. Counting at the last full layer below $X$ proves (83). $\square$

The new exponent is conditional. In particular (87) does not show that the masks constituting its input are unconditionally recurrent. Joint22.lean proves the finite pigeonhole and common-row recurrence mechanism, the direct alternative at 10 and 16, the relay at 13 and 23, and the low alternative from its three-site seed. The lifting and editing checks, the decoding argument and the weighted growth bound are separate from that formalization.

# An explicit two-step bound on gaps

**Theorem 23 (recurrent masks, growing gaps).** Let $C_k$ and $H_k$ be as in Theorem 8. Choose $b$ disjoint nonempty integer intervals in $I_k$, omitting $u$ columns in total. Assign a proper parity on each interval, independently. Let $g\ge8$ be even. In each interval take a union of runs of its proper parity, each run having at least two sites spaced by two. Require both endpoints of the interval to belong to the union, with distance between consecutive sites at most $g$. Take a set $W$ of sites of opposite parity in the intervals. Suppose the union of **all** the runs and $W$ is recurrent. Then
$$
 |W| \ \le\ 2^{100g}\big(H_k+u+g(b+1)\big).                   \tag{88}
$$
In particular the cost in the gap is single exponential. No localization of the candidates of the next row is assumed. The single exponential order for one orientation is already in R2, round2/audit/Blocks and round2/rank/Drift. Here we give a different elementary two-step proof with an explicit coefficient and independent orientations. For comparison, in the compatible one-span case with $g=2L\ge20$ the prefactor in Drift (2) is $2^{550g}$, with a different end correction. In this case (91) below needs only $D=g$, hence $L_g\le 2^{11g}$ in front of $H_k+u+400g$. We do not claim a uniform improvement of all boundary terms. The alternative to the tower argument of Theorem 8 uses the two-output count of Saturation, deleting at most two possible locations per affected long gap. The short gaps require a separate calculation.

For example, with $b$ bounded, $u=0$, $C_k$ bounded by a fixed power of $k$ and $g\le(\log k)/200$, we obtain $|W|=O(\sqrt k\log k)$. Conversely $|W|\ge\gamma k$ gives
$$
 \log C_k\ \ge\ \gamma k\,2^{-100g}-1-u-g(b+1).
$$
This remains an effective restriction for gaps tending to infinity. It does not construct such masks. The coefficient 100 was chosen for simplicity.

## A transition on runs

Use the original intervals throughout. On each make an ideal list $P$ of proper sites in runs on the whole line, starting from the given list. Lists for different intervals are kept separately, even if a later expansion crosses an endpoint. After $l$ moves require only the sites of the list in the interval at distance at least $r_l=10(l+1)$ from both endpoints to be free simultaneously, together with a pool $W_l$ of free wrong sites within these margins. More precisely, "within" here means **at least** $r_l$ from both endpoints. We require recurrence of the union. The pool is compatible, meaning each member is at distance at least three from every ideal site of its own interval. The initialization from possibly incompatible data will be described last. Only $l\le6g$ is used. Even an interval too small to have an interior still carries its ideal list.

Take a subset $A$ of the pool. At an arbitrarily late exact realization put only the required proper sites and $A$ into $X$. Let $Y$ be the next actual row of zeros. Take $V_A$ to be its old-proper sites within the stricter margins $r_{l+1}$. As usual we fix the projections on an infinite subsequence separately for every $A$. The second output contains all of $A$ and all but
$$
        2|A|+2|V_A|+u+2b(r_{l+1}+3)
$$
of the proper sites, assigning any one parity on the omitted intervals. Indeed the only internal attacks on the proper positions there are from $A$ and $V_A$. We simply charge every site outside the tested interiors and the two further positions next to each margin. Each of the $b$ intervals can cost at most an extra half-site in counting its parity. Ignoring omitted columns entirely costs at most $u$ in that count. Thus for **any** subpool $U$ on which we use all the subsets,
$$
 \log\sum_{A\subseteq U}4^{-|A|-|V_A|}\ \le\ H,\qquad
                  H=H_k+u+200g(b+1).                           \tag{89}
$$
Here and below the branch using the second output has $l+1\le 6g$. The words counted at layer $k$ are disjoint by their exact wrong set. We have used the whole cost $u$ only once.

On the first output flip the proper parities. The new ideal list is
$$
                  P'=(P+\{-1,1\})\setminus N_2(A)               \tag{90}
$$
on the line of each interval, using its own selected points. Each site of $P$ has a mate at distance two. The pair supplies the children by the marker rule, except for hits from $A$. This is valid throughout the stricter margins, since the parent and mate lie within distance three. The new pool $V_A$ is compatible with $P'$. In fact $Y$ cannot hit any site at distance two from a parent, and every parent also has a mate. For a child and a neighbouring candidate in $V_A$, the candidate would coincide with the parent or be at distance two from it. Both are impossible.

**Gap calculation.** Measure a gap by the physical distance $d$ between the last site of one run and the first of the next. If $d=4$ the runs merge. No compatible point can occur there. For $d\ge6$ only the sites three from the endpoints inside the gap can obstruct the two inward children. A site one from the endpoint on the other side is incompatible. The internal children between consecutive parents cannot be hit either. We restrict $A$ as follows.

* Space the points at distance at least nine. Thus a run of length two cannot lose both outer children. Every run still gives at least two consecutive sites in the new parity.
* For every gap $d\ge8$ allow at most one of the two obstructing choices. They are distinct in these gaps. Each point can affect at most one gap, so these conflicts are a matching.

These requirements allow a **fixed subpool** of at least $1/18$ of the original size, every subset of which works. Use a largest residue class modulo nine, then keep at least half after removing one endpoint per conflict. All gaps and conflicts are measured on the ideal lists. An exterior hit can delay an endpoint of a finite list by one step of expansion. It cannot change an internal gap. The two extreme sites of each ideal list stay within $l$ of the corresponding original endpoints after $l$ steps.

If $d\ge8$, the new distance is $d-2$ with no hit and $d$ with a hit. For $d=6$ the sole centre blocks both sides, giving 8 instead of 4. In all cases a candidate of $V_A$ inside the span of an old list must lie at least four from both ends of a gap. This follows from the attack on the candidate parity by the old runs and their mates. The stricter margins exclude the two exterior regions and justify the same test using only real parents. Hence gaps of length at most six supply no candidates, and an eight supplies at most its centre.

## Paying for just the gaps which did not shrink

We prove by induction on the even bound $D\ge8$ for ideal gaps, whenever $l+D\le6g$, that
$$
                |W_l|\le L_D H,\qquad
          L_8=2^{28},\quad L_D=2^{22}L_{D-2}.                  \tag{91}
$$
A single run has no internal gaps. Put $U$ equal to the fixed thinned pool of the first edit.

**The short cycle.** If $D=8$, every eight after the first edit must have come from a hit, either on an eight or on a six. There are at most $|A|$ such gaps. Thus in a second edit from the pool $V_A$, whatever subset is selected, the next candidate count is at most $|A|$. Here we need only the second output of that edit and the old runs, so no thinning of $V_A$ is needed. By (89),
$$
 |V_A|\log(5/4)\le H+2|A|,\qquad |V_A|\le4H+8|A|.
$$
Use this in (89) for the first edit. We get
$$
             |U|\log(1+2^{-18})\le9H .
$$
Since $\log(1+x)\ge x/2$ for $0\le x\le1$, we obtain (91). The point of the second edit is that a six can become an eight repeatedly. Simply counting steps until all gaps disappear would not prove the base case.

**The long gaps.** If $D\ge10$, only a gap of length $D$ obstructed at the first edit can still have length $D$. Forbid in $V_A$ both possible obstructors for each of those surviving gaps, losing at most $2|A|$ candidates, wherever $V_A$ has landed. Thin the remaining pool as before to $U'$ with $18|U'|\ge |V_A|-2|A|$. For each subset of $U'$, all gaps after two steps are at most $D-2$. In particular a new eight is harmless. By induction the candidate count after this edit is at most $L_{D-2} H$. Apply (89) to get
$$
 |U'|\le4(1+2L_{D-2})H,\qquad
 |V_A|\le2|A|+72(1+2L_{D-2})H .
$$
Substitution for the first edit gives
$$
      |U|\log(1+2^{-6})\le (1+144(1+2L_{D-2}))H .
$$
As $|W_l|\le18|U|$, this proves (91). Note that the coefficient of $|A|$ in the bound on $|V_A|$ is **two**, independent of the induction constant. This is what avoids a tower of constants.

**Initialization.** Retain sites of $W$ at distance at least $20g$ from both endpoints in their own intervals. Choose one residue class modulo $20g$ of maximum remaining size. Call it $W_0$. Delete proper sites at distance one from its members and discard resulting singleton runs. Only sites within distance three of a chosen point can disappear, since every initial site had a mate. Near each deleted cluster there is a surviving site on each side within $g+4$, by the original gap bound, spacing and the endpoint margins. Thus neither endpoint is lost, and all gaps are at most $2g+8\le6g$. The initial pool is compatible. Apply (91) at $D=6g$ and use
$$
             |W|\le 40gb+20g|W_0| .
$$
The resulting bound is smaller than (88) for $g\ge8$. This proves the theorem. $\square$

The single-interval example of a fixed covering radius follows by taking the span of the markers and charging the remaining columns to $u$. In the preceding theorem, the bound is for **recurrent** masks, whereas in Theorem 20 the branch costs are paid at a finite time horizon. In particular (88) alone does not upgrade (66) to all $X$.

The arithmetic and geometry used in (91) have separate checks in Gap23.lean and checks/gap23.py. The formal file covers the obstruction count in a simultaneous list, the scalar transition, the short cycle, the two-step decrease and integer loss bounds. It does not formalize recurrence, the passage from an ideal list to an edited word, or the real logarithm estimates.

# An exact limit of a three-row length estimate

**Theorem 24.** Let $I$ be any interval of $m\ge1$ consecutive times in $[0,N)$, $N\ge2$, and $L=\log_2N$. On the genuine greedy trajectory,
$$
 \frac1m\sum_{t\in I}\ell_t\ \le\
 \frac{53795}{18708}L+
 O\left(\sqrt{L(1+\log(N/m))}+L/m\right).                            \tag{92}
$$
This replaces $685/237=2.890295\ldots$ in H/h26/Tensor by $2.8755078041\ldots$. The new rational coefficient is optimal for the particular local certificate below, including real-valued choices of all its coefficients. It is not asserted optimal for the sequence. Even at its exact optimum this method on its own does not reach coefficient 2. Thus it cannot by simple inversion prove the power improvement in Theorem 20. It gives a different, unconditional estimate for **every** long time interval.

We give both sides of the calculation. The mathematical input on moments is the earlier argument of Tensor §§1–2. We repeat the part needed for the connection to the certificate. No floating point test is used to establish (92) or optimality.

## The local inequalities

Use a seven-bit track of one parity and a target of five bits. An absent track has code 128. For ordinary codes put $t(a)=\lfloor a/2\rfloor$, $b_0(a)=a\bmod64$, $c(a)=t(a)\bmod32$, and put $t(128)=b_0(128)=128$. In the following formulas $a,b$ range independently over $0,\ldots,128$, $i=[a=128]$, $j=[b=128]$ and $e\in\{0,1\}$. In computing the five-bit code $f=f(a,b)$ the absent code has only zero bits. For $0\le r<5$ put
$$
     f_r=[a_r=a_{r+1}=b_r=b_{r+2}=0] .
$$
A set bit represents a displayed zero, except that in a free mask it represents an allowed site.

There are real variables $S,T,J,W,X,Y$ indexed as below and $D_{u,r}\le0$ when bit $r$ of $u$ is set. Use $W_{128}=0$. Maximize $h$ subject to
$$
\begin{aligned}
 &(1-i)h+W_a+(1-e)Y_f+T_a-T_b+J_{i,j}-J_{j,e}\\
 &\hspace{18mm} + S_{t(a),t(b),e}-S_{b_0(a),b_0(b),e}\ \le\ 0,
\end{aligned} \tag{93}
$$
$$
 -W_u+X_{c(u)}+\sum_{r:u_r=1}D_{u,r}
                  -\sum_{r:u_r=0}D_{u+2^r,r}\ \le\ 0\quad(0\le u<128).
                                                                         \tag{94}
$$
The letters $X,Y$ in this calculation denote coefficients only. For every nonempty lower ideal $D$ of subsets of five sites require
$$
 5\sum_{x\in D}\max_{\substack{v\in D\\x\subseteq v}}(-X_x-Y_v)
                              \ \le\ |D|\log |D| .                       \tag{95}
$$
The subscripts on $D_{u,r}$ distinguish a different set of variables from the ideal in (95).

The file checks/length24.json gives an integer numerator for every nonzero variable, with common denominator $Q=10759000000000000$. The field names one, space, time, lag, word, x, f and down give $h,S,T,J,W,X,Y,D_{u,r}$, respectively. All 33,282 inequalities (93), 128 inequalities (94) and 7,580 inequalities (95) hold. The checker enumerates the ideals by choosing their lower and upper slices recursively, the upper contained in the lower. It uses
$$
   \log n\ge \frac{\operatorname{bitlength}(n^{65536})-1}{65536}.
$$
Every residual is nonpositive using even this lower bound. The value is **exactly** $h=18708/53795$.

## From the local inequalities to lengths

Apply (93) to the zero tracks starting at columns $s-1,s-2$ at times $t-2,t-1$ and the five target columns $s,s+2,\ldots,s+8$ at $t$. Use the interior ending before the digit just below the leader. A track wholly to the right of that interior is absent. Omit a bounded number of starts at the boundaries of each of the three rows, including the leader and that extra digit. Then the formula for $f$ is the true rule for the target sites when present. We sum over the time interval and all starts through the common length bound $6+5L$ with bounded padding.

The $S$ terms cancel under spatial translation by two, the $T$ terms by a shift of one in both time and start. The $J$ terms cancel by shifting time and ignoring a bounded number of boundary starts per row. All these coefficients are fixed and bounded. Time endpoints cost $O(L)$. Relabel the old row as the current row. A seven-bit track starting at $s-1$ has central five-bit track starting at $s+1$. Shifting the starting column by one to align this with the free target costs $O(m)$ at boundaries. With $(u,v)$ ranging over all interior seven-site tracks and the free masks on their central five sites, we get
$$
       h\sum_{t\in I}\ell_t\ \le\
                 \sum(-W_u-Y_v)+O(m+L).                               \tag{96}
$$

For a fixed length $\ell=k+2$ let $\mathcal D_k$ be the lower ideal generated by all $F_t\cap I_k$ at that length among the first $N$ turns. Every element gives a visited word with leader at $k$, by the greedy shortening. Thus $\sum|\mathcal D_k|\le N$. An actual restriction to $I_k$ has multiplicity at most two at that length. Different lengths are counted separately.

For any ideal on the seven-site block, the sum of the $D_{u,r}$ terms with their signs in (94) is nonnegative. Internal edges cancel and at each boundary edge the surviving term is $-D_{u,r}$. Hence the function $X_{c(u)}-W_u$ has nonpositive average over every such ideal. The function $-X_x-Y_v$ has the five-site property (95). We can therefore bound the two parts of the sum in (96) by the moment argument, using separate tilings of sizes seven and five.

Here is that argument for clarity. On disjoint blocks of bounded size, let a bounded score $\beta(x,v)$, $x\subseteq v$, satisfy
$$
      |D|^{-1}\sum_{x\in D}\max_{v\supseteq x,\,v\in D}\beta(x,v)
                                    \le \lambda\log |D|
$$
for every nonempty block ideal, with $\lambda\ge0$. Use a fixed finite collection of scores. For any ideal $\mathcal D$ of $n$ blocks and any extension $x\subseteq v(x)\in\mathcal D$ the sum of $2^{\theta\sum\beta}$ over $x\in\mathcal D$ is at most
$$
                   |\mathcal D|^{1+\lambda\theta}2^{O(n\theta^2)}
                    \qquad(0<\theta\le1).                             \tag{97}
$$
For one block this follows by expansion at zero with a uniform second derivative bound. For the induction put $p=1+\lambda\theta$. Fix a last-block value $u$ and a threshold $a$ for its factor. In the other coordinates consider the lower ideal whose last-block fibre contains $u$ and allows an extension of $u$ with factor at least $a$. Both the original and the extended other coordinates of any contributing point lie in this ideal. Apply the induction bound there, padding unassigned extensions by the identity. Integrate over $a\ge0$ and sum over $u$. If a uniform point in $\mathcal D$ has last-block fibre $D$ with probability $\pi_D$, the relative size of this ideal, divided by $|\mathcal D|$, is the mixture with weights $\pi_D$ of the indicators of these two fibre tests divided by $|D|$. Convexity of the power $p$ bounds the power of that mixture by the mixture of the powers. Integration and summation now give the one-block estimate divided by $|D|^p$, as required.

Complete unobserved values by identity extensions and split the multiplicity two into two lists. Apply (97) on each length, sum the bounds and use convexity of the exponential on the selected $m$ times. The average score per time on one tiling is bounded by
$$
 \lambda L+O\big((1+\log(N/m))/\theta+\theta L\big).
$$
Length-one words and end effects cost $O(1+L/m)$ in the average. For each block size $s$ the starts split into $s$ disjoint tilings, one per residue of the start along each parity track, using both parities in each tiling. There are only boundedly many unused boundary sites per tiling. Use seven tilings with $\lambda=0$ and five with $\lambda=1/5$. Choosing $\theta=\min(1,\sqrt{(1+\log(N/m))/L})$ in (96) proves (92).

## Why no stronger coefficient follows from this program

The other half of the same certificate contains 255 nonzero entries, with denominator 376565. They specify nonnegative weights on triples $(a,b,e)$, on five-site ideals $D$, and on $(D,x,v)$ with $x\subseteq v$ in $D$. They obey the following finite identities, verified with integer arithmetic.

1. For the triples, the total mass on present $a$ is one. The two marginals of each difference term in (93) agree. The mass at each ordinary $a$ does not increase when any bit is added.
2. The ideal weights sum to one. Each used ideal has size a power of two. At fixed $D,x$, summing over $v$ gives the weight of $D$ divided by $|D|$.
3. The $x$ marginal is the law of $c(a)$ from the present first tracks. The $v$ marginal is the law of $f(a,b)$ on the triples with present target. The weighted mean of $\log |D|/5$ is $18708/53795$.

Take any feasible real coefficients. Averaging (93) leaves $h$ bounded by the mean of $-W_a$ on the ordinary tracks plus the mean of $-Y_f$ on the present targets. By (94) and the downward mass inequality the first mean is at most the mean of $-X_{c(a)}$. Recombine the two means using the third identity. By (95) and the uniform $x$ condition on each ideal the result is at most $18708/53795$. This proves optimality. $\square$

The weights need not extend to an infinite legal trajectory. They give a bound for exactly the stated system of local inequalities. A larger window, correlations linking the unused parity of the middle row, or information on the order of earlier visits can escape this limitation. The optimization is used only for discovery. The two rational certificates are checked independently of the optimizer.

# Two extra constraints on interior columns

**Theorem 25.** There is an absolute $\eta_0>0$ such that, with the notation of (92), for $m\ge N^{1-\eta_0}$ one has
$$
     \frac1m\sum_{t\in I}\ell_t
      \ \le\ \frac{1-h_1+h}{h}L
               +O\left(\sqrt{L(1+\log(N/m))}+L/m\right),              \tag{98}
$$
where $h=18708/53795$ and $h_1=347849/10^6$. The leading coefficient is less than $2.875266$. Moreover there are absolute positive $\gamma,\eta$ so that for all sufficiently large $N$ and every such interval of size $m\ge N^{1-\eta}$ at least $\gamma m$ choices satisfy
$$
                \ell_t\le 2.87482\,L < (23/8)L .                      \tag{99}
$$
The second conclusion does not follow by averaging (98). It uses the new price on a larger range of columns on intervals where few lengths fall short. In (99) we can insist at the same time on a linear number of distance-three pairs, by ThreePower with $\eta$ decreased. In particular at the finite horizon $N$, at least a constant times $N$ such mixed values occur below $N^{2.87482}$. This temporal assertion has a different purpose from the eventual count (66).

## Two inequalities for new free positions

In a band $[0,B)$ with $B=O(L)$ let $s$ count the turns of $I$ with $\ell_t<B+2$. Write
$$
      E=m\sqrt{L(1+\log(N/m))}+L+sL .
$$
We count placements over the turns of $I$ and the starts in the band, allowing a bounded margin. An omitted or added boundary column at either end costs $O(m)$, and a time endpoint costs $O(L)$. One may ignore all short turns and the two turns on either side at cost $O(sL)$. Equivalently assign an empty mask to a missing part of the window and pay the same error. All constants below are absolute.

We will use two elementary variations of the block moment estimate. For local counts, any bounded local score with nonpositive average over each lower ideal, using arbitrary extensions in the ideal, has sum at most $O(E)$, by (97) with $\lambda=0$ on disjoint tilings. Local means a fixed finite window, including unused positions, so all starts are covered by finitely many tilings. Truncating the last block or omitting boundary starts never affects the leading term.

* If a condition on an actual mask does not involve $r$ specified additional bits, requiring those bits to be absent in that mask reduces the count by a factor at most $2^r$ up to $O(E)$. In each ideal erase the indicated bits. Each result has at most $2^r$ preimages.
* The count of free copies of a specified set of $r$ sites is at most $2^r$ times its actual count up to $O(E)$. In each ideal adjoin all $r$ sites to the input whenever its extension contains them. This map also has at most $2^r$ preimages.

Both are upper bounds for the difference between the two counts with the indicated multiplier. They are not independence assumptions.

Set $S=\{2,4,6\}$ and use physical offsets from a variable start. For the actual seven-bit track $u$ on $-3,-1,\ldots,9$, let $b(u)$ indicate that its distance-two targets cover $N_1(S)$. Equivalently the four bits at indices 1 through 4 in the bitwise union of $u$ and $u$ shifted right by two are set. Let $c(v)$ indicate that the five-bit free track at $0,2,4,6,8$ contains $S$. Use $b(u)$ on one row and $c(v)$ on the next. If $b(u)=1$, request absence on the five current positions of $N_2(S)$. The preceding row already misses $N_1(S)$ by legality against $u$. This gives
$$
                      \sum b(u)\le32\sum c(v)+O(E).                   \tag{100}
$$
Now take four zeros at $0,2,4,6$ and let $T=\{-1,1,3,5,7\}$. If the seven sites of $N_2(T)$ are empty, all of $T$ is free on the next turn. Use each elementary bound once. With $r_j(u)$ denoting the presence of the initial $j$ bits of a track,
$$
                     \sum r_4(u)\le4096\sum r_5(u)+O(E).              \tag{101}
$$
All shifts of the starts and turns here are by bounded amounts. No inference from separate visits to a simultaneous visit is used.

## A verified improvement on the interior

Use (93)–(95) with new coefficients only on the interior band, and with all tracks present. To (93) add $-32g_1 c(f)$ and to (94) add
$$
          g_1 b(u)+g_2\big(r_4(u)-4096r_5(u)\big),
              \qquad g_1,g_2\le0.                                  \tag{102}
$$
In (102) and (100) the letters $b,c$ are the indicators just defined, with the original middle-five projection in (94) left unchanged. The new terms together have sum bounded **below** by $-O(E)$, by (100)–(101). The $D$ terms in (94) have the same lower bound in the sum as before. Thus the original cancellation is valid with the new coefficients and the stated error.

The certificate is checks/interior25.json. In addition to the earlier names use supply at 14 and grow at 5 for $g_1,g_2$. In units $1/10^{11}$ the integer verifier allows upper residuals of 10 in (93), 4096 in (94) and 10 for the **mean** in (95) after dividing by five. The actual maxima for this certificate, rounded upward in the last case, are 2, 1093 and 1. Subtracting $4500/10^{11}$ from its price leaves at least $h_1$. This covers all three errors, since (93) and (94) are used once per spatial start and the mean error in (95) is paid once per five-site block in each of five tilings. The checker verifies all 16,384 present triples of input codes and status, every seven-bit test and every five-site ideal. It also checks the physical indices of (100) and (101).

Use the original certificate above $B$. In each five-site tiling the scores from the two parts still satisfy the same condition with $\lambda=1/5$, after deducting the allowance on the interior. Use zero outside the tested blocks. For the seven-site tilings the corresponding bound is zero. Apply (97) **once per tiling across the two parts**, not once per part. Hence we obtain
$$
 h\sum_{t\in I}\ell_t + (h_1-h)mB \ \le\ mL+O(E).                   \tag{103}
$$
To account for short turns one can first sum (93) separately on the two parts. In the lower part use the present-track inequality away from the exceptional turns and restore the missing telescoping terms at cost $O(sL)$. In the upper part the absent codes are already included. Near the join discard a bounded number of starts. Every block score used in (97) can be taken on the actual available interior at its length, so the discarded short-turn terms needed for the non-telescoping estimates also cost $O(sL)$.

Take $B=\lfloor\log m-\sqrt L\rfloor$ with $m\ge N^{1-\eta_0}$, say $\eta_0=1/4$. Injectivity gives $s=O(m2^{-\sqrt L})$. The error from replacing $B$ by $L$ is absorbed in (98). This proves the first assertion.

For (99) take $B=\lfloor 2.87482 L\rfloor-1$. A turn counted by $s$ then has $\ell_t\le2.87482L$. The left side of (103) is at least $h_1 mB-hsB$. Since $2.87482 h_1>1$, choose $\eta>0$ small enough to absorb the square-root error with a strict positive margin when $m\ge N^{1-\eta}$. This forces $s\ge\gamma m$ for a fixed $\gamma>0$. Decrease $\eta$ below the exceptional exponent in ThreePower to obtain the simultaneous assertion. $\square$

The difference between (92) and (98) illustrates the precise scope of the optimality computation. The added inequalities use clearance on the opposite track and a subsequent actual choice. That information was missing from (93)–(95). Neither improvement is a bound on the number of holes at an individual late time.

# Charging whole histories of two ordered counters

This section is independent of Theorem 20. A large value alone could be a long string of ones. We show that in a particular alternating regime even a long *uninterrupted* stretch of large values is required. In every successive pair of these large values there must also be many actual high zeros, and both parities must occur there. The basic weighted estimate holds without any assumption of eventual alternation.

We use the middle-digit geometry from R2, specifically H/o26/counters §2 and H/o26/affinity §§1–6, where H denotes the earlier research directory identified after (3). The series in the application come from R2, round2/recurrence/Desync, building on H/o26/tail_order and H/o26/bridge. The additional steps are a common test on arbitrarily long upper parts, a charge for earlier failures of free positions, and a restriction to a final portion of the counter on which **all** the members of each series are marked.

## A weighted inequality on an arbitrary time interval

Fix an even $h\ge6$, $k\ge8$, $M=2^k$, $w=h+2k$, $r>w+8$, a parity $p$, its track $P$ and the other track $B$. In the middle window $[h,w)$ read numerical bits on $P$ from low to high as $u$, and on $B$ in another word as $v$. A one in either counter is an ordinary one, not a displayed zero. In a finite interval $I$ of $H$ consecutive time indices, take any set $T$ of times $t$ satisfying the following conditions.

1. $X_t$ is the zero set of a word of length $r$ whose zeros on $[w,r-1)$ are exactly $P$ there. In $[h,w+6)$, the free sets at $t,t+1,t+2$ are exactly $P,B,P$, respectively, restricted to this window.
2. The word at $t+1$ has length greater than $w+6$. The first counter satisfies $u>7M/8$. No condition on the low $h$ digits of either word is required.

Write $Y_t=X_{t+1}$ and $U_t=X_{t-1}$. On $J=[r-1,\infty)$ set
$$
 A_t=Y_t\cap J,\qquad B_t= N_1(U_t\cap J)\cap J,\qquad
 \mathcal C_t=\{S\subseteq J:A_t\subseteq S,\ S\cap B_t=\varnothing\}.
$$
These sets of tests are nonempty because of the legal play. No probabilistic model of the walk is involved. A test can be a single prescribed subset of $J$.

For an observed $a_{t+1}$ call $q'=\lfloor a_{t+1}/2^w\rfloor$ its high part and $s'=a_{t+1}\bmod 2^h$ its low part. For each distinct pair $(q',s')$ observed this way consider the $M-1$ words with these parts, numerical ones on $P$ in the middle window and $B$-index $0\le v'<M-1$. Let $D_I$ count distinct words in this catalogue visited at or before $\max I+1$ whose visit did **not** make every middle position on $B$ free. One word counts at most once, even if a large number of comparisons use it. These earlier visits need not be in the given interval.

**Theorem 26.** For every probability distribution $\nu$ of the tests (only finitely many coordinates matter) and $\epsilon_0=1/610$,
$$
 \sum_{t\in T}\nu(\mathcal C_t)
 \ \le\ 2^{25+h}M^{1-\epsilon_0}
       \left(2^h+\frac{16(H+D_I)}M\right).                         \tag{104}
$$
In particular an interval with many successes for one prescribed test either takes many turns or requires a large number of specific earlier failures. This assertion is for the true minimum rule.

**Proof.** At the $Y$ step every position on $B$ in $[h,r-1)$ is free and the other positions there are forbidden. Above the middle window this follows because the full upper run of $X_t$ attacks every $P$ position from $w+2$ through $r$ by distance two. The preceding row $U_t$ avoids the same positions, so it cannot attack the indicated $B$ positions by distance one. The margin in the hypotheses covers the lower join. In $J$ the attacks by $X_t$ are fixed for the whole family. A possible attack from position $r-2$ of $U_t$ is harmless for cross comparisons. If $r-2$ is in $P$ it is forbidden in $U_t$, and otherwise the target $r-1$ is forbidden in every $Y_t$.

Fix a test $S$. Among the times passing it, group by $s'$. Every observed upper part in a group is available at every other $Y$ step in the same group, with any middle index. Indeed $S$ excludes all the relevant distance-one attacks in $J$, the distance-two attacks there are the same, and the low part is unchanged. This works also for words shorter than the start of $J$, where positions absent from the representation carry no zeros. All relevant words extend above $w$. Consequently $q'$ is nondecreasing within this group. A later smaller high part would have given a smaller unused admissible number at the earlier visit.

For each fixed $q',s'$ refine by the low part of $a_t$. The first word has an already fixed high part. On this refined subsequence both middle counters are strictly increasing by the same comparison of earlier and later words. The pair $x=2^p u,\ y=v$ avoids for every $3\le j\le k$ the two simultaneous conditions
$$
 \{x/2^j\}\in(3/4,1),\qquad
 \{y/2^j\}\in(5/8,3/4)\cup(7/8,1).                                \tag{105}
$$
In fact the two consecutive one bits of $x$ and the two one bits two places apart of $y$ would remove all four attacks on the $B$ position in cell $j-2$ at $t+2$. Here cell $i$ consists of $h+2i,h+2i+1$. When $p=1$ the shift in $x$ uses the preceding and the current cell for the first two bits. At $j=k$ the hypothesis on $u$ implies $v\le7M/8$. Split at $x=M$ if necessary and subtract $M$ in the upper half. The open-interval estimate in H/o26/affinity (2) bounds each resulting list by $2^{24}M^{1-1/610}$. Thus a fixed $q',s'$ costs at most $2^{25+h}M^{1-\epsilon_0}$ times, including all possible low parts of the first word.

For every increase of $q'$ in the group take the last preceding occurrence of the old part and its index $v$. Every variant with $v<v'\le M-2$ is consumed before the increase. Otherwise it is a smaller available word there. There are at least $M/8-2\ge M/16$ such variants. If used before the old occurrence it must be counted by $D_I$, since the old word with smaller counter was still unused at that earlier time. In all other cases it is consumed between the two visits. For this fixed test the charges are disjoint over all increases and all $s'$, because the old pair $(q',s')$ is different each time. The time interval shifted by one has $H$ indices. This proves that the total number of distinct parts with their low labels is at most $2^h+16(H+D_I)/M$. Multiplication by the list bound and averaging over $S$ prove (104). A spent word can contribute in many different tests. The proof bounds the count separately for every test **before** averaging. $\square$


## Long alternating stretches and incompatible upper sets

**Corollary 26a.** Suppose for some even $h\ge6$ and some fixed $c$ that on every fixed $[h,v)$, eventually $F_t$ is exactly the parity $t+c$ there, with the time threshold allowed to depend on $v$. Fix either phase $p$. For all sufficiently large $k$ depending on $h$, then all sufficiently large $r$ depending on $k,h$ and the trajectory, put
$$
                d_0=\lfloor k/2440\rfloor .
$$
There is the following alternative for this phase.

* There are at least $2^{d_0}$ interruptions of its pure block, with a wrong low zero on the returning phase at the interruption, as defined below.
* There is a time interval of at least $2^{d_0}$ consecutive pairs $X_t,Y_t$ with the first words pure on $P$ of length exactly $r$ and the second words longer than $r+d_0$. On **every** pair in this interval
$$
     |A_t|+2|U_t\cap J|>d_0,\qquad
     (Y_t\cup U_t)\cap J\ \text{meets both parities}.                \tag{106}
$$
In particular this is a constraint on successive long words, since $U_t$ is the preceding long word except at the first pair. It implies more than $d_0/2$ actual zeros in the two tails counted with multiplicity.

If the phase is clean, meaning that on every fixed initial interval it eventually has no free sites outside $P$, only the second alternative is possible. The conclusion forces simultaneous mixing high in the two rows even though the hypothesis restricts what can happen on every fixed window. The location of this mixing goes to infinity. This does not give a new recurrent mask on a fixed window.

**Proof.** Let $x(u)$ have the specified high part of $X_t$ in Theorem 26, a full set of low $P$ zeros, the indicated $P$ index $u$ in the middle and no other zeros. All these words occur by the one-parity theorem. For fixed $k$ their visits are eventually in order of $u$ as $r$ increases, since all the middle positions on $P$ are free at each such visit. The phase is forced by the zeros at the lower end of the high run. Require that every word of length $r$ is visited, if at all, after stabilization on $[h,w+6)$, with its adjacent rows longer than $w+6$. This follows by injectivity and by increasing $r$ past the lengths in the finite exceptional prefix. Require in addition that all words of lengths equal to those of these adjacent rows also lie beyond that prefix. Indeed the adjacent lengths tend uniformly to infinity. These choices do not demand stabilization out to width $r$.

Between $x(7M/8+1)$ and $x(M-1)$ inclusive keep all pure $P$ steps with the specified high part, regardless of low part. There are at least $M/8-1$ and at most $2^h M$. They all have $u>7M/8$. Every smaller counter with arbitrary pure low part was already available at the first of these visits and was therefore used. Divide the kept visits into $R$ runs consecutive in this phase, with no gaps of more than two ordinary time steps inside a run. At the end of each nonfinal run call the gap an interruption if the next step of the same phase has a wrong low zero and has length at most $r$ with no wrong zero at or above $h$.

All but at most $2^h$ nonfinal ends are interruptions. For a run end with a later kept visit of the same low part, that later word is available two steps after the end. Its upper and lower zeros from the current word survive, since the current zeros are independent at distance one and the intervening row avoids their distance-two sources. The middle track is free by assumption. The later word cannot be taken on the intervening opposite phase. Hence the next word on this phase has length at most $r$ and upper part no larger than the prescribed one. Wrong zeros from $h$ up to $r-2$ are excluded by the hypothesis at the lower end and by the full preceding upper run elsewhere. If the word were pure, it could not be shorter than $r$, because $x(0)$ previously exhausted those pure words. Nor could its high part be smaller, since the given part is minimal among pure words of this length. It would have been kept, a contradiction. There is only one possible last visit of each low part. This proves the claim on interruptions.

Apply (104) separately to the $R$ runs with intervals extending from the first kept time to the last. Their total length is at most $2^{h+1}M$. In every application $D_I=0$. Each counted variant has a zero in the middle window since $v'<M-1$. Its length forces it outside the exceptional prefix by the additional choice of $r$. Its phase must therefore be the one with $B$ free, independently of when it was consumed.

Take three distributions in (104). First use independent fair bits on $J$, or just on the finite set of coordinates tested. The weight of a time failing the numerical inequality in (106) is at least $2^{-d_0}$. Next put equal mass on the two parity tracks restricted to $J$. A failure to meet both parities has weight at least $1/2$, since the distance-one attackers fall on the other track. Finally use independent fair bits on $[r-1,r+d_0-1)$ and choose nothing elsewhere. A word of length at most $r+d_0$ has all its high zeros in this interval, so its weight is at least $2^{-d_0}$ even if its predecessor is arbitrarily long.

The total number of bad pairs in the runs is consequently at most
$$
              O_h\big(2^{d_0}M^{1-1/610}(R+1)\big).                 \tag{107}
$$
If the first alternative fails then $R\le 2^{d_0}+2^h+1$. The last bound is $O_h(M2^{-2d_0})$. Deleting the bad pairs leaves $\gg M$ good pairs. Each deletion increases the number of runs by at most one. Some good run has length at least $2^{d_0}$ for sufficiently large $k$. This proves the corollary. $\square$

A further interpretation of (104) is possible within one run. At a fixed low part and for a fixed test $S$, the successful high parts are ordered. On fewer than $M/16$ turns, when $D_I=0$, only one high part can occur at that low part. Thus for different high parts the corresponding test cylinders are disjoint. Indeed, at the occurrence of the larger part, the smaller part still has an unused variant. Some high zero of that smaller part must be attacked by the row two steps before the choice of the larger one. Disjoint cylinders use an earlier-value comparison in addition to compatibility within each adjacent pair.

The affinity estimate gives a convenient explicit constant. The same proof works with the elementary open-interval saving $2^{-63}$ in H/o26/counters, replacing $1/610$ by that saving and $d_0$ by the floor of one fourth of that saving times $k$. No numerical conclusion is drawn at small widths. The short verification in checks/counters26.py checks finite cases of the test construction, the charges and the digital alignment, independently of the asymptotic inference.


**Corollary 26b (comparison of the two finishing times).** Take the two lists $x(u)$ with full low zeros of their own parity, as in Corollary 26a. For the phase whose $x(M-1)$ comes first, its final interval from $x(7M/8+1)$ to $x(M-1)$ contains $\gg_h M^{1+1/610}$ ordinary times and $\gg_h M^{1/610}$ interruptions. Each run contains at most $O_h(M^{1-1/610})$ visits of this list with the full low zeros. This is a quantitative refinement of the counter saving used in Desync.

Indeed keep for (104) just the visits to these particular $x(u)$ with $u>7M/8$. The opposite endpoint is still unconsumed before each following choice. Its high zeros are free there. So are its low zeros, since the current word has the full low $P$ run. This excludes every $P$ source in $U_t$ that could attack the low $B$ zeros. The only possible join with the middle window is covered by the fixed regime. Thus each following word has length at most $r$. The empty test works at all these visits and $D_I=0$. Apply (104) first to the entire interval, using $M/8-1$ successes, to get its lower length bound. Apply it separately to each run defined in Corollary 26a, which has at most $2^h M$ pairs, to get the upper count per run. Summation gives the stated number of interruptions after discarding the at most $2^h$ exceptional run ends. Only the marked **full-low** count in a run is bounded here. The other visits in that run need not have their low positions free for the same opposite endpoint. $\square$


# Necessary length jumps at positive density

Here is a test directly for density, with no assumption of cofinite recurrence in its first part. In this section the layer index $k$ grows. Use the four offsets $-2,-1,1,2$ and join them in this order as a path. Edges have temporal separations one, two, one. Let $a_t$ be in $[2^k,2^{k+1})$. All but finitely many layers have $t\ge2$ for every such visit.

**Theorem 27.** For some absolute $\eta>0$, except for $O(2^{(1-\eta)k})$ distinct central values in this layer, the following assertions hold simultaneously:
$$
 \begin{split}
 \min_{j\in\{-2,-1,1,2\}}\ell_{t+j}&>1.243\,k,\\
 \max(\ell_{t+i},\ell_{t+j})&>1.260\,k
                 \qquad\text{for each edge }ij .
 \end{split}                                                       \tag{108}
$$
In particular at least two of the four neighbours are longer than $1.260\,k$. This bound concerns all visits over infinite time. If $d>0$, the fraction of failures among visited values in the layer is exponentially small. If the upper density of central values satisfying (108) is zero, then $d=0$.

If $r<\infty$ there is, in every sufficiently high layer, a further family of $\gg\varphi^k$ visited central values, $\varphi=(1+\sqrt5)/2$, such that
$$
      \min(\ell_{t-1},\ell_{t+1})>1.694\,k,\qquad
      \max(\ell_{t-1},\ell_{t+1})>1.740\,k .                       \tag{109}
$$
The implicit constant here may depend on the finite hole set. More precisely the family before excluding an exponentially small fraction can be taken to be the words having a one at every hole and having no two additional ones at distance four in the lower $k$ bits. For the latter family the lower $k$ bits of both neighbours are confined to a bounded list. Their high parts, considered as a pair, are constrained by distance one.

## The low projections of neighbours

Number the lower $k$ digits of a central integer and let $W$ be the set of its numerical ones. For $s=1,2$ put
$$
          L_s=\{i\in I_k:i-s,i+s\in W\}
$$
away from the boundary, adding all sites within distance $s$ of either boundary. Any neighbouring zero mask $Y$ restricted to $I_k$ with attack distance $s$ is included in $L_s$. Use $s=2$ at offsets $\pm1$, and $s=1$ at offsets $\pm2$. Thus
$$
                |N_s(Y)\cap I_k|\le |N_s(L_s)\cap I_k| .
$$
For a uniformly random central integer and an interior site $i$ the event on the right, membership in $N_s(L_s)$, requires a one at $i$ and at least one of $i-2s,i+2s$. Its probability is $3/8$. The bounded number of boundary sites costs $O(1)$. For any fixed $\delta>0$ the right side is at most $(3/8+\delta)k$ simultaneously for $s=1,2$, except on $O(2^{(1-\eta_\delta)k})$ integers. This follows by splitting the tested sites by residue modulo ten and applying the elementary exponential bound for independent indicators within each class. Uniform digits are used to count all integers in the layer. The walk itself is not assumed to be random.

We bound the number of possible $Y$ by recording the size of their neighbourhood, retaining correlations between adjacent attacks. Split the positions into the $2s$ chains modulo $2s$. Each successive pair on one chain contributes its midpoint to $N_s(Y)$ exactly if at least one endpoint belongs to $Y$. These midpoints are distinct. With $z=43/100$ the matrix and its largest eigenvalue are
$$
       T=\begin{pmatrix}1&z\\ z&z\end{pmatrix},\qquad
       \Lambda_z=\frac{1+z+\sqrt{(1-z)^2+4z^2}}2 .
$$
Multiplying successive transition weights and summing gives $O(\Lambda_z^k)$ on these chains. Every $Y$ under consideration contributes at least $z^{(3/8+\delta)k}$. Hence the number of possible low masks at each offset is at most $O(2^{\beta k})$, with
$$
      \beta=\log\Lambda_z-(3/8+\delta)\log z < 0.75631
                    \qquad(\delta=10^{-5}).                        \tag{110}
$$
In particular below length $k+m$ inclusive there are $O((k+m)2^{\beta k+m})$ possible neighbours. Length is included to avoid conflating an absent leading stretch with a stretch of numerical ones. At a fixed offset different central visits have different neighbours. This proves the individual estimate of (108).

## Using the pairs of upper parts

Use the weight lemma in H/t26/PairedPressure §2, originating in the matching bound of the public power paper. For distance $s'=1$ or $2$ on $m$ positions it provides positive weights $W_{s'}(V)$ over masks with sum $O(Q^m)$, $Q<1.914606$, and with $W_{s'}(V) W_{s'}(V')\ge1$ for any compatible pair. Here $Q$ is unrelated to the blocked-site parameter. Only this static lemma is used, not a short-pair estimate containing a time horizon. Briefly, on each residue chain modulo $2s'$ cluster occupied sites whose successive chain indices differ by at most two. A cluster of span $a$ inclusive has Fibonacci count $f_a$ with $f_1=f_2=1$ and weight $1/\sqrt{f_a}$. A gap of $b$ empty sites carries $\sqrt{f_{b-1}}$, padding the ends by four empty sites. The opposite clusters lie on the interior links of the gaps, so their Fibonacci products are bounded by the gap factors after squaring. The chain sum has exponential rate given by $x(\sum_{a\ge1}\sqrt{f_a}x^a)^2=1$ at $x=1/Q$. This explains the two properties used below.

Suppose both lengths at a specified edge are at most $k+m$. Project the two zero masks to $[k,k+m)$, without shifting them relative to each other. Compatibility persists. Each fixed upper mask occurs at most $O((k+m)2^{\beta k})$ times on either side by (110) and injectivity. Sum the two weights on the endpoints, using their sum at least two on each edge. The number of such pairs for nonexceptional central words is at most
$$
                        O((k+m)2^{\beta k} Q^m).                   \tag{111}
$$
Since $0.75631+0.260\log(1.914606)<1$, this proves the second estimate of (108). The conclusion at positive density uses $D(2^{k+1})-D(2^k)=(d+o(1))2^k$.

Finally if $r<\infty$, take a cofinite recurrent mask with fixed holes $H$. Prescribe ones there and choose any additional set of ones outside $H$ with no two at distance four. The four chains modulo four give $\asymp_H\varphi^k$ choices by the ordinary Fibonacci recursion, even after excluding $H$. Every such word occurs by (1) and the cofinite mask criterion. An interior free site for either neighbour at distance one in time requires two central ones at distance four, so it must be within two of a hole. There are at most $2|H|+O(1)$ possible low zero positions in either neighbour. Repeat the one-word and two-word estimates with a constant in place of $2^{\beta k}$, and use
$$
               0.694<\log\varphi,\qquad
               0.740\log(1.914606)<\log\varphi.
$$
This proves (109). $\square$

The result gives an obstruction to synchronized **short** neighbours. It does not bound the number of times long neighbours can occur. In particular it cannot be reversed to prove a positive density. The numerical comparisons are certified by rational powers in checks/jumps27.py.


## A finite obstruction on a prefix

Write $J_k(T)$ for the number of central visits in layer $k$ at times $1\le t<T$ with (109). Count only pairs whose two outer times are at most $T$. For the exact greedy path suppose $a_T\ge 2^{k+1}$ and $b=|I_k\setminus F_T|$. The same argument gives the simultaneous tradeoff
$$
     \varphi^k\,2^{-b}
           \ \le\ J_k(T)+C(k+1)2^{2b+0.694k}                      \tag{112}
$$
with an absolute constant $C$. Start with all sets of additional ones having no difference four. There are at least $\varphi^k$ by the four chain recurrences. Remove the $b$ blocked coordinates from each set and prescribe ones on those coordinates regardless. The loss is at most $2^b$. All resulting central values are smaller than $a_T$ and allowed at $T$, hence already used. No assumption of later recurrence is needed. There are at most $2b+4$ possible positions for low zeros of either neighbour, and the same weight calculation applies since $0.740\log(1.914606)<0.694$. This proves (112) with all errors included.

For example, if $b\le k/20000$, then for all sufficiently large $k$ the count $J_k(T)$ is at least $\varphi^k2^{-b-1}$ since $\log\varphi>0.69424$. If $J_k(\infty)=\sup_T J_k(T)$ is $o(2^{0.69418 k})$ on unbounded widths, it follows that $b_k>k/20000$ on these widths eventually, so $r=\infty$. In the other direction, the hypothesis $r<\infty$ would force $J_k(\infty)\gg\varphi^k$ on **every** large width. At present there is no corresponding upper estimate for the actual history. The tests (108) and (112) have different strengths and apply to different sets of centres.

## Related mechanisms

The [OEIS entry](https://oeis.org/A397519) and [Scott Shannon's table](https://oeis.org/A397519/b397519.txt) specify the sequence. The [project repository](https://github.com/rkvrkvrkv/a397519-binary-knight) gives the public baseline. The [public problem page](https://lefttosolve.com/p/oeis-a397519) records the conjecture. See also the [public work of Mo Hui](https://github.com/mohui666/math/blob/main/preprints/en/A397519Knight.tex) on bit tests and first witnesses.

Three comparisons guided the investigation.

1. J. C. Lagarias, E. M. Rains and N. J. A. Sloane, [The EKG Sequence](https://arxiv.org/abs/math/0204011). Exhaustion of smaller compatible values is a useful engine in this greedy permutation problem. For the knight the compatible classes point in the opposite direction under zero-set inclusion. We can shorten a word to force many earlier occurrences but cannot infer a return to the same full free set.
2. D. L. Applegate et al., [The Yellowstone Permutation](https://arxiv.org/abs/1501.01669). A greedy rule with two preceding terms also admits a permutation proof there. A divisibility witness can persist through an arithmetic subsequence. Here every site has several possible attackers, and there is no corresponding single persistent divisor. The gaps calculation uses a choice among many actual sites instead.
3. D. Kwietniak, [Topological entropy and distributional chaos in hereditary shifts](https://doi.org/10.3934/dcds.2013.33.2451). The hereditary-set viewpoint motivates the compactness argument. Spatial shift invariance of the knight's recurrent family has not been shown. In particular a generic entropy result for a subshift cannot supply (1).

