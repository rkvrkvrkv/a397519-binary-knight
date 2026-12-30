---
title: "The cost of a single neighbour"
subtitle: "A397519 · R3 · Supplement to Theorem 27"
author: "Kirill Romashov project · Analysis by ChatGPT"
date: "30 December 2026 · Unrefereed working paper"
toc: false
---

# Sharp exponent for one projection

The assertion concerns one static projection. Its sharpness makes no optimality claim about the full greedy trajectory. The exact numerical check is distributed separately. This supplement improves (108) in the main manuscript. It uses no recurrence hypothesis. All logarithms are binary. Put $f_1=f_2=1$, $f_{i+2}=f_i+f_{i+1}$ and define
$$
 A=\sum_{g\ge1}2^{-g-4} f_g\log f_g,\qquad
 B=\sum_{g\ge1}2^{-g-3}\log f_g,\qquad
 \Delta=A-B .
$$
We have $0.24923844625<\Delta<0.24923844626$.

**Theorem 28.** Fix any $\epsilon>0$. With at most $O(2^{(1-\eta)k})$ exceptional central values in $[2^k,2^{k+1})$, for some $\eta>0$, every visit of a central value at time $t$ satisfies the following inequalities. Use the four offsets $-2,-1,1,2$ and join successive offsets in this list by edges.
$$
\begin{aligned}
 \ell_{t+j}&>(1+\Delta-\epsilon)k
                     &&\text{for all four offsets},\\
 \max(\ell_{t+i},\ell_{t+j})&>1.26598\,k
                     &&\text{for every edge }ij .
\end{aligned} \tag{113}
$$
In particular the first coefficient can be taken to be $1.24923$. Here $\ell$ denotes binary length. When the visited set has positive natural density, the exceptional fraction among the visits to the layer is exponentially small.

The coefficient $1+\Delta$ is sharp if we use only compatibility with one central word and injectivity at one offset. More precisely, for each fixed attack distance $s\in\{1,2\}$ there is an injective assignment of compatible neighbours of length at most $(1+\Delta+\epsilon)k$ to all but an exponentially small fraction of the $2^k$ central words, for all large $k$. This sharpness statement is for a static assignment. It asserts no realization in a legal walk. No optimality claim is made for the second inequality.

## The distribution on allowable masks

For the uniformly chosen central word mark the sites of numerical ones on $[0,k)$. They form a string $w$ of $k$ independent fair bits. Split the positions into the $2s$ chains modulo $2s$ in their natural order. Each internal low zero of a possible neighbour is represented by an edge on a chain. Its endpoints are the two positions at distance $s$ from the zero. Both must be marked. At most $2s$ boundary positions are left out. Let $L(w)$ consist of every edge with both endpoints marked. A neighbour thus uses some $y\subseteq L(w)$. For an edge set $y$, let $D(y)$ be its union of endpoints. Write $D_*=D(L(w))$.

For a feasible endpoint set $D$ write $R(D)$ for the number of $w$ with $D_*=D$ and $H(D)$ for the number of edge sets $y$ with $D(y)=D$. There are two product formulae.

* Mark all of $D$. Its immediate exterior neighbours must be unmarked. The remaining vertices can be marked in any independent set. Each remaining path of length $a$ vertices contributes $f_{a+2}$ to $R$. In particular an interior gap of $g\ge1$ vertices between runs of $D$ contributes $f_g$, also valid at $g=1$.
* Every run of $i\ge2$ vertices of $D$ must have its end edges selected. No two consecutive edges can be omitted. This gives $f_{i-1}$ choices for $H$ on that run, including $i=2,3$.

If $D\subseteq D'$ are feasible, then $R(D)\ge R(D')$ by inclusion of the residual vertex sets. Also $H(D)\le H(D')$. Indeed add all edges internal to $D'$ which are not internal to $D$. This covers all new vertices and keeps the original edge choices recoverable by restriction. Every possible endpoint set arises in both counts by taking precisely its vertices marked.

Define a probability distribution on all edge sets by
$$
                 p(y)=2^{-k}R(D(y))/H(D(y)).
$$
The sum is one by grouping over $D$. The two monotonicities imply **simultaneously for all possible neighbours** of the chosen word
$$
              p(y)\ \ge\ 2^{-k}R(D_*)/H(D_*).                   \tag{114}
$$

## Exponential concentration without a sampling hypothesis on the walk

An interior gap of $g$ starts at a specified position with probability $2^{-g-4} f_g$. It needs two marked vertices immediately before and two immediately after. The gap itself must have its extreme vertices unmarked and no adjacent marked pair. A complete run of $i\ge2$ marked vertices with both adjacent vertices unmarked starts with probability $2^{-i-2}$. These give respectively $A$ and $B$ as limiting means per vertex of $\log R$ and $\log H$.

Here are details controlling both boundaries and concentration. The expected lengths of the two end gaps of each chain are bounded uniformly, since absence of adjacent marked vertices for $a$ sites has probability at most $(3/4)^{\lfloor a/2\rfloor}$. End runs have geometric tails. Every term in the logarithms is bounded by the associated length plus two. For complete gaps and runs, the number of possible starts divided by $k$ tends to one for any fixed length, after summing over the chains. The absolutely summable bounds from the displayed probabilities justify taking the limit.

Changing one bit of $w$ modifies $D_*$ only at three consecutive vertices of one chain. The residual independent set domain changes at most five vertices. Adding a possible vertex multiplies the independent set count by at most two, by deleting that vertex. Thus $\log R$ changes by at most five. For $\log H$ use $i\log\varphi-4\le\log f_{i-1}\le i\log\varphi$ for $i\ge2$, where $\varphi=(1+\sqrt5)/2$. At most five old and five new runs meet the modified triple or its two immediate neighbours. The unchanged runs cancel and the difference in total covered length is at most three. Hence 44 is a uniform bound. The bounded differences inequality now gives, for any fixed $\tau>0$, outside a proportion $O_\tau(2^{-c_\tau k})$,
$$
       \big|\log R(D_*)-Ak\big|\le\tau k,\qquad
       \big|\log H(D_*)-Bk\big|\le\tau k .                        \tag{115}
$$
All randomness here counts central integers in a complete layer.

## Proof of both bounds and sharpness

By (114)–(115) all projected neighbour masks of the good central words together number at most $2^{(1-\Delta+2\tau)k}$, times a fixed boundary factor. As in (111), for lengths through $k+m$ include the length and the high bits. A shorter word causes no problem because the omitted leading positions are distinguished by its length. At a fixed offset different visits have different neighbours. Hence the number of short neighbours at this offset is at most
$$
             O((k+m)2^{(1-\Delta+2\tau)k+m}).
$$
Take $m=\lfloor(\Delta-\epsilon)k\rfloor$, reducing $\epsilon$ first if necessary, and $2\tau<\epsilon$. For a pair replace $2^m$ by $Q^m$ exactly as in (111), using the compatible-pair weights of PairedPressure and $Q<1.914606$. The strict inequality $0.26598\log(1.914606)<\Delta$ permits sufficiently small $\tau$ for that bound too. A finite union proves (113).

Conversely keep every $D$ satisfying (115). Its $R(D)$ central words all accept each of the $H(D)$ edge sets with this endpoint set. These are disjoint lists across different $D$. Use a high binary label of $m=\lceil(\Delta+2\tau)k\rceil$ digits. Since $H(D)2^m\ge R(D)$, assign different pairs of an edge set and a label to all words of this group. Put ones at every undescribed low position, leave a buffer of $s+1$ ones starting at position $k$, and precede the high label by a leading one. No high zero attacks a displayed central zero. The length is $k+m+s+2$, which suffices for $2\tau<\epsilon$ at large $k$. This proves the claimed sharpness. $\square$

## Verification and scope

The script optimal28.py uses outward-rounded repeated squaring for logarithms. For both series the discarded tail after 200 terms is bounded by $\sum_{g>200}g(13/16)^g$ since $f_g\le(13/8)^g$. It checks the integer products on 131,070 binary vertex strings, the monotonicities on 458,753 edge additions and the probability comparison on 832,039 direct submask pairs. The result is a written argument with finite checks. No Lean proof is claimed for this supplement.

