# Disjoint swaps in Petrov's problem for residues $+3$ and $-3$

**26 December 2026 · Working paper · Not peer reviewed**

Kirill Romashov set the research question and directed the project. ChatGPT developed the proof, code and exposition.

**Abstract.** Suppose $n$ people hold $k$ balls each, with $n$ balls of each of $k$ colors. We prove that a single round of disjoint swaps can give each person one ball of each color whenever $k\equiv\pm3\pmod n$. We reduce the problem to a binary matrix with three ones in each row and column. In a lexicographically maximal realization the column heights follow a walk on five states. Its asymmetries are oriented triangles. We remove them by induction from right to left. The computer-assisted part of the proof consists of 18 fixed games on at most five columns, independently of $n$ and $k$. The accompanying certificate has 113 move records.

## 1. Statement and background

Each ball is a distinct object, even when several balls have the same owner and color. Let $E$ be the set of balls. Write $u(e)$ for the owner and $v(e)$ for the color of $e$. With $[n]=\{1,\ldots,n\}$, the assertion $P(n,k)$ asks for an involution $\iota$ of $E$ such that

$$
e\longmapsto \bigl(u(\iota(e)),v(e)\bigr)
$$

is a bijection onto $[n]\times[k]$, for every distribution with the prescribed counts. A transposition swaps two balls and a fixed point leaves a ball in place. The initial multiplicity of every owner–color pair is part of the input.

**Theorem.** For all positive integers $n,k$, the assertion $P(n,k)$ holds if $k\equiv 3$ or $-3\pmod n$. It also holds if $n\equiv 3$ or $-3\pmod k$.

Indeed $P(n,k)$ and $P(k,n)$ are equivalent. Interchange the endpoint maps $u,v$, apply the bijection above to $\iota(e)$, and interchange the two output coordinates. This gives the required bijection with the same involution.

[Petrov's original question](https://mathoverflow.net/questions/325477/resolution-of-multiple-edges) uses the opposite convention for $n$ and $k$. We follow [Bogdanov, Petrov, Sadovnichiy and Ushakov, Conjecture 1](https://arxiv.org/pdf/2603.18253). Their Theorem 3 covers $k=mn+\varepsilon$ for $|\varepsilon|\le2$, and §3.3.2 treats the remaining case for six owners. Our argument uses their auxiliary-label approach and the path switches from the earlier project manuscript listed at the end. The steps that give a uniform bound here are the five-state reduction in §§3–4 and the induction in §§5–7. We make no claim of priority.

## 2. Realizations and switches

### 2.1. Balanced assignments

Choose a nearest multiple $mn$ of $n$ to $k$ and write $k=mn+sd$, where $d\ge0$ and $s\in\{1,-1\}$. Assign each ball an auxiliary label from $[n]$. We want each color to see every label exactly once, with the counts of different labels at any owner differing by at most one.

To obtain such an assignment, view the balls as edges of a bipartite multigraph on owners and colors. Split the edges of each owner into groups of $n$ and at most one smaller group. Replace the owner by one vertex per group. Pad the two sides with isolated vertices to make their sizes equal. The total degree deficits from $n$ are then equal on the two sides, so adding edges between deficient vertices gives an $n$-regular bipartite multigraph. Parallel edges are allowed. Every positive-degree regular bipartite multigraph has a perfect matching by Hall's theorem, since the edges out of a set of left vertices need at least as many right endpoints as there are vertices in that set. Removing perfect matchings successively gives a proper edge coloring by $n$ labels. Retain the labels on the original balls. Every full group and every color sees each label once, and a smaller group sees each label at most once.

Let $M_{ij}$ count balls with owner $i$ and label $j$. The balance just proved and the row and column sums $k$ give

$$
M_{ij}=m+sR_{ij},\qquad R_{ij}\in\{0,1\},\qquad
\sum_j R_{ij}=\sum_j R_{ji}=d.
$$

We call $R$ **realizable** if it comes from any such balanced assignment. The groups used to prove existence impose no further restriction. We may number owners and labels independently.

If $R$ is symmetric, then so is $M$. For $i<j$ pair the balls counted by $M_{ij}$ bijectively with those counted by $M_{ji}$ and swap each pair. Leave the diagonal balls fixed. Every ball with label $j$ arrives at owner $j$, who therefore receives every color exactly once. All changes of auxiliary labels in the argument take place before this single round of physical swaps.

For completeness, when $d=0$ the zero matrix works, and when $d=1$ independent numbering makes $R$ the identity. For $d=2$ the bipartite incidence graph of $R$ is a union of even cycles. In a cycle number rows $r_i$ and columns $c_i$ cyclically so that $r_i$ meets $c_i,c_{i-1}$. Identify index $j$ on the column side with $c_{-j}$. Adjacency now depends only on whether $i+j$ is $0$ or $1$ modulo the number of rows in the cycle. This gives symmetry on each component. These arguments cover $n<6$. Henceforth $n\ge6$ and $d=3$. Either choice at a tie works.

### 2.2. The pairing quantifier

**Switching lemma.** In any current realization and for any two columns $i,j$, let $X$ be the rows with bits $10$ and $Y$ those with bits $01$ in these columns. There is a bijection $X\to Y$ such that, for every subset of its pairs, interchanging the two bits at both endpoints of each selected pair gives another realization.

For each color draw a directed edge from the owner of its ball labeled $i$ to the owner of its ball labeled $j$. Reverse all edges if $s=-1$. At every owner the outdegree minus the indegree is $R_{ri}-R_{rj}$, where $r$ is its row. Pair incoming with outgoing edges at each vertex until the smaller side is exhausted. This decomposes the edges into closed trails and directed trails from $X$ to $Y$, one starting at each row of $X$ and one ending at each row of $Y$. Swap the two labels within each color whose edge lies on a chosen trail. The contributions at intermediate vertices cancel. At each selected endpoint the bits switch, for either sign of $s$. Each color still sees every label once, and all counts have the required form. This proves the lemma.

We may select which columns to compare. The realization supplies a pairing, and we may then select a pair to switch. We never assume that an arbitrarily prescribed pair can be switched. The pairing may change after every step.

### 2.3. Maximality and the suffix

Fix the greatest realizable $R$ in row-major lexicographic order, reading each row from left to right with $1>0$. Include all independent permutations of rows and columns in this maximization. Its rows are nonincreasing. For columns $i<j$, each $01$ row has an earlier $10$ partner, since otherwise switching these two rows would increase $R$. Thus the column heights, defined as the numbers of ones in any prefix of rows, are nonincreasing from left to right.

Within a block of equal heights the next row takes an initial segment. It also takes the first column of height less than three. Otherwise a later row using this column would be larger, since all preceding columns are already full.

**Suffix lemma.** Fix an exact prefix of $R$. In every realization having this prefix, write a column as the set of its supporting rows in the remaining suffix. Its size $3-h$, where $h$ is its height, is its residual degree. For two columns with residual degrees $l\le r$, discard their common rows in the suffix. The remaining rows of the first column admit an injection into the remaining rows of the second, with every subset of the matched pairs switchable while keeping the prefix fixed.

For $l<r$ the first column is to the left. For $l=r$ we may take the left column first as the required injection is then bijective. In the full pairing every $01$ row of the prefix must have an earlier $10$ partner. Otherwise a switch would exceed the original $R$ inside its unchanged prefix. This accounts for all the prefix $01$ rows and leaves every suffix $10$ row paired in the suffix. The switching lemma gives the claim. In particular we may exchange the entire suffixes of two columns of equal height.

This argument uses no maximality of a modified suffix. Below, any claimed improvement is compared with the original $R$.

## 3. Why only five states occur

The state of a prefix is $(p,q)$, the numbers of columns of heights two and one, respectively. Call these columns partial. A column of height zero is free. We claim that the states are confined to

$$
O=(0,0),\quad A=(0,3),\quad B=(2,2),\quad C=(3,0),\quad D=(1,1).
$$

The empty prefix has state $O$. Taking initial segments of blocks, including the first unfilled column, gives the following possibilities. From $O$ we get $A$, from $C$ we get $B,D,O$, and from $D$ we get $A,D$. From $A$ we get $B,C$ if at least two partial columns are used. From $B$ under that same condition we get $A,B,C,D$. The only possible exit is to $(1,4)$ from $A$ or $B$, by taking the first partial column and two free ones. We exclude both exits below.

In each argument, fix the prefix just before the alleged exit. Unless further restrictions are specified, range over **all** realizations with that prefix. Use sets of suffix rows to denote the columns. Any suffix row can be brought to the front of the suffix.

### 3.1. Exit from $A$

There are three columns of residual degree two. Their six occurrences must lie in six distinct rows. Otherwise a row meeting two of the columns could be made to meet the first one as well as another, by permuting the three suffixes. Putting this row next beats the alleged exit. Call the six rows marked.

A free column $H$ contains at most one marked row. If it contains two, choose one of the three partial columns containing neither. In its injection into $H$, exactly one exclusive row of $H$ is unmatched, by the difference of residual degrees. Switching a matched one of the two rows would give it a second mark.

In the bipartite incidence graph of suffix rows and free columns, marked rows have degree two and all other vertices have degree three. No component has just one marked row, by summing degrees on the two sides modulo three. Across all the realizations under consideration take a shortest path between distinct marked rows $u,v$, measuring length by its number of columns. It has length at least two. Let $H$ be its first column and $q$ the next row, which is unmarked.

Take a partial column containing neither $u$ nor $v$. When paired with $H$, it must leave $u$ unmatched, to avoid a second mark. Thus $q$ is matched. Switching that pair marks $q$, leaves $v$ marked and preserves the rest of the path from $q$ to $v$. This contradicts minimality.

### 3.2. Exit from $B$

Let $I,J$ be the two columns of residual degree one, in order, and $V,W$ the two of residual degree two. The row in $I$ cannot meet any of $J,V,W$, since that row would improve on the alleged exit. Exchanging the suffixes of $I,J$ gives the same restriction on the row in $J$. Write $I=\{x\},J=\{y\}$, with $x\ne y$. If $V=W$, switching the matched pair between $I$ and $V$ brings a row of $W$ into $I$. Hence $|V\cap W|\le1$.

Suppose first that $V,W$ are disjoint in every realization with the fixed prefix. Mark the six distinct rows in $I,J,V,W$. As before the component containing $x$ in the free-column graph has another marked row. Minimize, over all these realizations, the distance from the current row $x$ in $I$ to another marked row $u$. Let $H$ be the last column and $q$ its preceding row. Choose one of $V,W$ not containing $u$. In its pairing with $H$, the row $u$ must be unmatched. Otherwise $y$ acquires a second mark or $V,W$ come to intersect. The row $q$ is unmarked or is $x$ itself, so it is exclusive to $H$ and must have a partner. Moving $q$ into the chosen column gives a shorter path from $x$ to a mark or a forbidden second mark at $x$.

Thus some realization has

$$
I=\{x\},\quad J=\{y\},\quad V=\{v,z\},\quad W=\{w,z\}
$$

with $x,y,v,w,z$ distinct. We call $x,y,v,w$ the single rows of this configuration. They can be permuted freely among their four positions without changing $z$ or the free columns. Indeed, in $I,V$ the partner of $x$ must be $v$, since bringing $z$ into $I$ leaves it in $W$. The same holds for the other three choices from $I,J$ and $V,W$. Together with the exchange of $I,J$ these are enough transpositions.

No free column contains two single rows. Place them at $I,J$ and compare the free column with $V$. At most one of the two rows can be unmatched, and switching the other produces a forbidden intersection. This conclusion holds afresh whenever we obtain a configuration of the displayed form.

### 3.3. Two free columns meeting in a row

**Lemma.** Suppose two free columns are $H=\{x,a,b\}$ and $F=\{y,a,c\}$. Then $a,b,c$ are distinct, outside $\{x,y,v,w,z\}$, and every other free column contains at most one member of

$$
\{x,y,v,w,b,c\}.
$$

**Proof.** None of $a,b,c$ can be a single row. Since $z$ occurs in $V,W$, it has just one free occurrence, so $a\ne z$.

In the pairing of $V$ with $H$, the row $v$ has a partner. It cannot be $x$, by the restriction on $I$. If it were $a$, the switch would make $a$ a single row and leave $a,y$ together in $F$. Thus the partner is $b$. In particular $b\ne z$, since a common row is excluded. Also $b\ne c$, since otherwise this forced switch makes $b,y$ single rows together in $F$. The symmetric argument gives $c\ne z$.

If a third column contains $b$ and one of the original single rows, choose the assignment of the two names $v,w$ so that this single row is not $v$. After the forced switch of $v,b$, the third column contains two single rows. The argument for $c$ is the same.

Finally suppose a third column contains $b,c$. Switch $v,b$, so now $H=\{x,a,v\}$ and $V=\{b,z\}$. In the pairing of $W$ with $F$, the row $w$ cannot have partner $y$ because of $J$, or $a$ because of the pair $x,a$ in the new $H$. Switch $w,c$. Both $b,c$ are now single rows in the third column, a contradiction. $\square$

### 3.4. Descent when $V,W$ intersect

Fix $I,J,V,W$ in the displayed configuration of §3.2. We will fix further free columns two at a time. Call the remaining free columns working columns. We maintain a nonempty family of all realizations with the specified prefix and fixed columns, and a set $K$ of rows, initially $\{x,y,v,w\}$. The following assertions hold throughout that family.

1. Every working column contains at most one occurrence from $K$. Call such a column marked if it contains one.
2. Each of $x,y,v,w$ has at least one working occurrence.
3. Each suffix row outside $K$ has working degree one or three. If $T$ is the number of these rows of degree one and $S$ the total number of working occurrences from $K$, then $S-2T=6$.

Initially $S=8$ and $T=1$, the degree-one row being $z$. Degrees are determined by the fixed data.

We can permute the $K$ occurrences arbitrarily among marked columns. In a pair of marked columns with different $K$ rows, these two rows must be matched together. Otherwise one switch puts both into the same column while preserving the fixed data, contradicting assertion 1. This gives all transpositions of unlike occurrences.

Delete the rows of $K$ from the working incidence graph. Marked columns have degree two, all other columns degree three. In each component the number of marked columns plus the number of degree-one rows is divisible by three, by equating the two degree sums. In particular a component with only one marked column needs at least one degree-one row. Since $S>T$, at least two marked columns lie in some component.

Over all current realizations choose a shortest chain $H_0,\ldots,H_l$ between distinct marked columns, in which consecutive columns share a row outside $K$. Internal columns are unmarked. Suppose $l\ge2$. Choose $p\in H_0\cap H_1$ and $q\in H_1\cap H_2$. They are distinct, since otherwise $H_1$ could be skipped. No two marked columns yet share a row outside $K$. Thus at most three marked columns meet the three rows of $H_1$. As $S\ge6$, even after excluding both endpoints we can choose a marked column $L$ disjoint from $H_1$. In the full pairing of $H_1,L$, at most one of $p,q$ is paired with the $K$ row of $L$. Move the other to $L$. No $K$ occurrence changes. Moving $p$ joins $H_0$ directly to $L$, and moving $q$ gives the shorter chain $L,H_2,\ldots,H_l$. Both are impossible. Hence $l=1$.

The two columns just found have the form $\{\alpha,a,b\},\{\beta,a,c\}$ with $\alpha,\beta\in K$ and $a,b,c\notin K$. Temporarily assign $x,y$ to their marked positions, which works even if $\alpha=\beta$. By §3.3, $b\ne c$. Reserve one occurrence of each of $x,y,v,w$, and choose any two of the at least $S-4\ge2$ other occurrences for the pair of columns. Assign them there and fix both columns in full. Enlarge $K$ by $b,c$.

To prove assertion 1 for every realization with the new fixed data, temporarily view any such realization at the preceding stage. The earlier restrictions still hold, so we may assign $x,y$ to the pair. If another working column contains both $b,c$, §3.3 is violated. If it contains one of $b,c$ and an old $K$ occurrence, assign $v$ to that occurrence at the same time as assigning $x,y$ to the pair. This again violates §3.3. These temporary reassignments are only used to obtain a contradiction at the preceding stage. Assertion 2 holds by the reservation.

The shared row $a$ had degree three and now has degree one. Let $t$ of $b,c$ have had degree one, allowing either to be the shared row of a previously fixed pair. Each of the other $2-t$ rows contributes two new working occurrences to the enlarged $K$. Consequently

$$
S'=S-2+2(2-t),\qquad T'=T+1-t,\qquad S'-2T'=6.
$$

All three assertions persist, with two fewer working columns. This is impossible by finite descent. It excludes the exit from $B$ and proves the five-state claim by induction.

## 4. The band and the positions of the triangles

### 4.1. Allowed steps

We first exclude $B\to D$. This step would take both columns of height two and the first of height one. The step into $B$ comes from $A,B$ or $C$. In each case fix the prefix before the two rows in question.

* In $ABD$ the old columns of height one are $I<J<V$. The rows are $\{I,J,U\}$ and $\{I,J,V\}$ with $U>V$ new. The second row is larger.
* In $BBD$ the old columns $I<J$ have height two and $V<W$ height one. The rows are $\{I,V,U\}$ and $\{J,V,W\}$ with $U>W$ new. Exchange the suffixes of $I,J$ and put $\{I,V,W\}$ first. This is an improvement.
* In $CBD$ the old columns $I<J<K$ have height two. The rows are $\{I,U,V\}$ and $\{J,K,U\}$ with $K<U<V$. Exchange the suffixes of $I,J$ and put $\{I,K,U\}$ first, again an improvement.

Before row $i$, counted from one, state $(p,q)$ means that exactly $i-1-(2p+q)/3$ columns are full, by counting the $3(i-1)$ ones. Next come the $p$ columns of height two and the $q$ columns of height one. Enumerating the choices of initial segments from these blocks and the free block gives the table. An offset $a$ means a one in column $i+a$.

| Step | Offsets |
|---|---|
| $O\to A$ | $0,1,2$ |
| $A\to B$ | $-1,0,2$ |
| $A\to C$ | $-1,0,1$ |
| $B\to A$ | $-2,-1,2$ |
| $B\to B$ | $-2,0,2$ |
| $B\to C$ | $-2,0,1$ |
| $C\to B$ | $-2,1,2$ |
| $C\to D$ | $-2,-1,1$ |
| $C\to O$ | $-2,-1,0$ |
| $D\to A$ | $-1,1,2$ |
| $D\to D$ | $-1,0,1$ |

There is one further prohibition. In $CBA$, let $x<y<z$ be the height-two columns at $C$. The rows must be $\{x,u,v\}$ and $\{y,z,w\}$ for three new columns $u,v,w$. Exchanging the suffixes of $x,y$ and putting $\{x,z,w\}$ first improves the matrix because $z<u$. Thus $CBA$ cannot occur.

### 4.2. Asymmetry has a specific form

Let $s_i$ be the state just after row $i$, with $s_0=s_n=O$. Set $e_i=1$ for a $C\to B$ step at row $i$, $e_i=-1$ for $B\to A$, and $e_i=0$ otherwise. Call a row with a nonzero sign a center. The table implies, for indices in range,

$$
R_{i,i+2}-R_{i+2,i}=-e_{i+1},\qquad
R_{i,i+1}-R_{i+1,i}=e_i+e_{i+1}.
$$

Indeed $R_{i,i+2}$ indicates $s_i\in\{A,B\}$, and $R_{i+2,i}$ indicates $s_{i+1}\in\{B,C\}$. Subtraction gives the first formula. For the second, sum $R_{ab}-R_{ba}$ over $a\le i<b$. The sum is zero by equality of the row and column sums, and the only other possible terms are the two distance-two differences just computed. At either end the missing term corresponds to a zero sign. All entries farther than two from the diagonal vanish.

The step list and the prohibition of $CBA$ rule out consecutive centers. For each center $t$ the diagonal bits at $t-1,t,t+1$ are $1,0,1$, by inspecting the steps immediately before and after its step. The formulas show that every asymmetry belongs to an oriented triangle on $t-1,t,t+1$. Distinct triangles have no common edge and can share only an endpoint.

Group a positive center and a negative center two positions later into one block. This is exactly the state word $CBBA$. No center belongs to two such pairs. All other centers form single blocks. The main interval of a block is the union of its triangles, of length three or five.

## 5. Symmetrization from right to left

### 5.1. Induction invariant

Process blocks from right to left. Each completed step will preserve realizability and change entries only in a square indexed by the main interval and possibly some indices farther right. All other entries return to their previous values at the end of the step. The processed part is symmetric, and the oriented triangles of the unprocessed blocks remain intact. The main interval of the next block can meet the nearest processed interval in only its rightmost vertex, so the only possible change already made **within** that next interval is at its rightmost diagonal entry.

Use the language of a loop for a diagonal one and of an edge for two symmetric ones. The following information will be passed to the left. For a just completed block starting at $a$, either there is a loop at $a$, or there is an edge $a,b$ with $b=a+1$. For blocks starting with a positive center we require a little more in the second case. Within the symmetric part on indices at least $a$, the neighbors of $a,b$ must be $\{b,h\}$ and $\{a,f\}$, respectively, with $h>b$, $f\ge b$, and at least one of

$$
f=b,\qquad f=h,\qquad R'_{ff}=1,\qquad R'_{fh}=1. \tag{1}
$$

Here $R'$ denotes the current matrix. Each of $a,b$ has one incidence from earlier rows, as the column descriptions below show. A single negative center only has to supply the loop or the edge. A single positive block cannot immediately precede such a block with a shared endpoint, because we grouped that pair into $CBBA$.

In the following cases use **local indices** starting at $0$ for the vertex just before the first center of the current block. Its first center thus has index $1$. The symbols $P,Q$ denote earlier rows, possibly equal. Before local row $0$, columns $0,1$ have one occurrence each. For a positive center the step at row $0$ ends in $C$ and starts in $A$ or $B$. For a negative center it ends in $B$ and starts in $A$ or $B$, since $CBA$ is excluded. The full-column count in §4.1 gives the asserted heights in both cases. Call the two occurrences $P,Q$ in column order. Then $P\le Q$ by monotonicity of heights at every prefix. The rows up through local row $1$ are unchanged by earlier steps of the right-to-left induction.

### 5.2. Single negative center

Columns $0,1$ are

$$
\{P,0,1\},\qquad \{Q,2,3\}.
$$

Indeed the step at row $1$ is $B\to A$, and the next two steps use column $1$. The two displayed columns are untouched even if the loop at $2$ has changed. When $P<Q$, the row $Q$ must be paired with $P$, the only earlier exclusive row on the other side. Any other partner would give an improvement at $Q$. When $P=Q$ the common row is discarded. Thus $2$ is paired with $0$ or $1$. Switch this pair. The triangle becomes symmetric. If $0$ was switched it loses its loop and gains the edge $0,1$. Otherwise it keeps its loop. This suffices for the induction.

### 5.3. Single positive center with a loop at $2$

Columns $1,2$ are

$$
\{Q,0,3\},\qquad \{1,2,H\},\quad H>2.
$$

The step after $C\to B$ is $B\to B$ or $B\to C$, which gives these incidences. A processed block could have changed $H$. When $H=3$ discard that common row. Otherwise $3$ cannot be paired with $1$ or $2$. Such a switch would improve row $1$ or $2$ in column $1$. All earlier rows and the entries farther left in that row still agree with the original maximum, even if the processed part starts at $2$. Hence $3$ must be paired with $H$. In either case $0$ is paired with $1$ or $2$. Switch that pair. This makes the triangle symmetric and keeps the loop at $0$.

### 5.4. A block $CBBA$

The main interval is now $0,\ldots,4$. In the descriptions of finite games we give earlier row $P$ the code $5$, and $Q$ the code $5$ or $6$ according as $P=Q$ or $P<Q$. The codes $7,8,9$ name distinct outside rows farther right, as needed. These codes are labels for the games, independent of the actual row numbers.

The five columns are

$$
\{P,0,2\},\quad \{Q,0,3\},\quad
\{1,2,3\},\quad \{1,4,7\},\quad T.
$$

To check this, the steps at rows $1,2,3$ are $C\to B$, $B\to B$, $B\to A$. The next step starts at $A$ and uses $3,4$. Column $3$ then needs one more occurrence and receives it in the next row, coded $7$. No processed block can change column $3$. In column $4$ the incidence at $2$ is unchanged. If the loop at $4$ survives there is one more incidence, in row $7$ or another later row. If it was removed, a processed block started at $4$ and left an edge to its immediate successor, row $7$. Hence the possibilities are

| Game type | $T$ |
|---|---|
| 0 | $\{2,4,7\}$ |
| 1 | $\{2,4,8\}$ |
| 2 | $\{2,7,9\}$ |

### 5.5. A single positive center without a loop at $2$

The right-hand block must start at $2$ and have its first center at $3$. This center must be positive by the grouping rule. Thus the original steps at $2,3$ were $B\to C\to B$. Columns $0,1$ still equal $\{P,0,2\},\{Q,0,3\}$. Within the processed part, vertices $2,3$ have neighbors $\{3,h\},\{2,f\}$ with $h>3$, $f\ge3$ and (1) for $b=3$.

If $f=3$, take the square on $0,1,2,3$. Columns $2,3$ are $\{1,3,7\}$ and $\{1,2,3\}$, with $7$ coding $h$. This is type 8.

If $f>3$, include $f$ as a fifth vertex with local code $4$. It need not immediately follow $3$. Column $3$ equals $\{1,2,4\}$. The other two columns are given below. In the last three rows of the table $7$ codes $h$. All additional outside names are farther right than $3$.

| Type | Column $2$ | Column $4$ | Condition |
|---|---|---|---|
| 3 | $\{1,3,4\}$ | $\{2,3,4\}$ | $h=f$ with a loop at $f$ |
| 4 | $\{1,3,4\}$ | $\{2,3,7\}$ | $h=f$ without a loop at $f$ |
| 5 | $\{1,3,7\}$ | $\{3,4,7\}$ | $h\ne f$, both a loop at $f$ and an edge $f,h$ |
| 6 | $\{1,3,7\}$ | $\{3,7,8\}$ | $h\ne f$, an edge $f,h$ only |
| 7 | $\{1,3,7\}$ | $\{3,4,8\}$ | $h\ne f$, a loop at $f$ only |

The table follows by symmetry of the processed part and its column sums. In particular, there is no incidence from a row earlier than $2$ to the vertex $f>3$, since these earlier rows still agree with the original band. Condition (1) exhausts the cases.

## 6. The finite lemma

**Lemma.** For each of the nine types in §§5.4–5.5 and each of the two choices for $Q$, a finite sequence of switches and column permutations either gives a strict improvement over the original maximum or makes the selected square symmetric, restoring all entries outside it and satisfying the left boundary condition of §5.1.

The precise finite test and the certificate proving the lemma follow. We first show why its stopping conditions suffice in the full matrix.

### 6.1. Boards and moves

A board consists of the full supports of the selected columns, using the local row names. There are five columns except in type 8, which has four. Every one in these columns appears in the descriptions in §5. Thus rows without names have no incidence in the selected columns. They keep this property during all moves because we permute only the selected columns and a switch preserves every row sum on those columns. Their absence from the board loses no pairing possibilities.

We can put the selected columns in any order in their selected positions. For any two of them with supports $U,V$, the exclusive sets $X=U\setminus V$ and $Y=V\setminus U$ have equal size. A move specifies the two columns. For **every** bijection $X\to Y$ the proof must exhibit **some** matched pair whose switch reaches an earlier proved board or a successful ending. This quantifier order allows the actual bijection to depend on the entire realization, including everything outside the board.

### 6.2. Successful ending by symmetry

In some order of the selected columns, require exact agreement with their original supports on all rows outside the selected square. On its own indices the square must be symmetric. Require a loop at $0$ for types 0, 1 and 8. For the other types, in the absence of this loop require the edge $0,1$ and condition (1) with $a=0,b=1$.

These tests involve only the board. Indeed columns $0,1$ each have exactly one earlier incidence restored and two internal incidences. When $0$ has no loop and is adjacent to $1$, the remaining neighbor of $0$ is $h$ and that of $1$ is $f$, both internal. No unselected column has changed. The test therefore proves the required statement about the full matrix.

### 6.3. Successful ending by lexicographic improvement

For each ordering of the columns, compare first the strings of selected bits in rows $5,6,0,1$, in that order, with the corresponding strings of the initial board. When $P=Q$, name $6$ is an all-zero placeholder. The actual earlier rows occur in the indicated order. All intervening entries outside these strings up to the end of row $1$ are unchanged from the original maximum. Thus a strict gain here suffices, and if the strings agree we may continue.

By the table, in the original matrix all columns to the left of local $0$ are full by the end of row $1$. They have not been changed. Consequently any two distinct subsequent rows may be placed at $2,3$ without losing at an earlier column. Compare their first four local bits with the following reference words from the **original** maximum.

| Types | Row $2$ | Row $3$ |
|---|---|---|
| 0–2 | $1010$ | $0110$ |
| 3–8 | $1011$ | $0100$ |

For types 0–2, the steps at $2,3$ were $B\to B\to A$. Row $2$ had its third one at $4$, and row $3$ immediately after $4$. If the new first word is $1010$, the remaining one in that row is to the right of $3$. We can bring it to $4$ by permuting columns right of $3$, since the rows through $1$ are zero there. This makes the whole first row of the comparison agree. A strict increase in the second four-bit word therefore suffices. In the case of equality of both words it also suffices that the two rows already have ones at $4$. Row $2$ then agrees in full and row $3$ wins at $4$.

For types 3–8 the original steps at $2,3$ were $B\to C\to B$. The first reference word already contains three ones. Equality with it determines the entire row, so a strictly larger pair of four-bit words suffices. The position of an optional fifth selected column farther to the right does not affect this comparison.

The decoder takes the two largest row strings among the names $2,3,4,7,8,9$, using the fifth bit as a tie breaker when present. The only comparisons it accepts are the sufficient tests just proved. A nonexistent name has an all-zero string. Such a name cannot furnish the first strict gain, and if the first word already wins we need only that row. The selected columns always occur in the order of their positions for these comparisons, including when the fifth one is separated from the first four.

### 6.4. Certificate and verification

The file [local.cert](local.cert) gives one block for each of the 18 initial boards. Its header `game t L` specifies type $t$ and the code $L\in\{5,6\}$ for $Q$. A column $U$ is encoded by the integer $\sum_{i\in U}2^i$. Each record contains the nondecreasing list of column masks followed by two distinct zero-based column indices. Column permutations are free and the row names remain fixed throughout the game.

The independent decoder [local_check.py](local_check.py) constructs the roots from §5. It checks that every record has the correct number of columns, three incidences per column and exactly the original row sums. It processes the records of each block in their given order. For the two specified columns it checks every permutation of the exclusive rows on the second side against a fixed ordering of the first side. For each it tries the individual matched switches. A result qualifies if its sorted masks occur earlier in that block or some ordering meets §6.2 or §6.3. The decoder accepts a block only if its initial board has been proved or is already terminal.

Induction over the records proves that the actual pairing at each step permits a successful choice, with strict descent in the record index whenever another move is needed. Inspection of the certificate by the decoder gives 18 games, 113 records and 550 bijections. Type 8 with $P=Q$ is terminal initially. This proves the finite lemma. $\square$

## 7. Completion of the proof

Start at the rightmost block. Its right endpoint still has its original loop. For an arbitrary subsequent block the only effect on its main interval thus far can be the diagonal change described in §5.1. A single negative block uses §5.2. A single positive block uses §5.3 or §5.5 according to its right loop. A paired block always uses §5.4. The cases using the finite lemma must end by symmetry since a strict improvement over $R$ is impossible.

Each operation fixes the triangle or the pair of triangles in the main interval. It leaves the boundary information needed by the next step. To verify the induction across a gap, recall that all original asymmetries are edges of the listed triangles. Thus any intervening indices already agree symmetrically wherever they are outside unprocessed triangles. To verify the induction at a shared endpoint, the two intervals have no common edge and the earlier interval can lose only the loop at that endpoint. If extra vertices from the processed part were included, all incidences from the selected square to its exterior have been restored, and all interior ones are symmetric. This also preserves the symmetry already obtained farther right.

There are finitely many blocks. When none remain the entire matrix is symmetric. Section 2.1 now supplies the required disjoint physical swaps, and §1 supplies the transposed assertion. $\square$

## 8. Reproduction and scope of formal verification

### Certificate

Run the following from the directory containing this manuscript. The finite lemma needs only Python 3.10 or later, the standard library, the decoder and the supplied certificate.

~~~sh
python3 -B local_check.py local.cert
~~~

Expected output

~~~text
PASS games, moves, pairings 18 113 550
~~~

To regenerate the certificate from scratch with [local.cpp](local.cpp) and run additional checks, use a C++17 compiler and a POSIX shell.

~~~sh
set -eu
tmp=$(mktemp -d)
g++ -std=c++17 -O3 local.cpp -o "$tmp/local"
"$tmp/local" > "$tmp/generated.cert"
cmp "$tmp/generated.cert" local.cert
python3 -B connector.py
python3 -B band_test.py 16
~~~

The comparison is byte for byte. The other checks have the following scope.

* [connector.py](connector.py) checks 68 instances of the local obstruction in §3.3, including possible name coincidences and a third column. The counts at minimum search depths zero, one and two are 34, 33 and 1. A control configuration without the proposed obstruction has no forced win through depth three.
* [band_test.py](band_test.py) tests rejection of six damaged certificates, enumerates the raw transitions and checks the short forbidden words. It constructs all 61,094 walks from $O$ back to $O$ of lengths 1 through 16 in the table, omitting $CBA$. It tests the two difference formulas and the right-to-left induction with representatives of the different boundary outcomes. There are 456,592 completed branches and all 18 games occur. The proof for unbounded length is the induction above.

### Lean

The files in [formal](formal/) use Lean 4.19.0 and its standard library. Check the supplied proofs from this directory with

~~~sh
set -eu
tmp=$(mktemp -d)
cd formal
export LEAN_PATH="$tmp"
lean --version
lean -j1 -o "$tmp/Ribbon.olean" Ribbon.lean
for file in Game*.lean CubicDescent.lean
do
    lean -j1 "$file"
done
~~~

[Ribbon.lean](formal/Ribbon.lean) defines the boards, the initial supports and the terminal predicates. Each game file proves a theorem named `start` ruling out a losing family containing its initial board. A losing family would be closed under column permutations, avoid both kinds of terminal board, and admit a matching for the first two columns all of whose individual switches remain in the family. Closure under permutations makes this a condition on every pair of columns.

The Lean proofs handle the universal pairing quantifier by a counting argument. For exclusive sets $X,Y$, take $A\subseteq X$ and $B\subseteq Y$ with $|A|>|Y\setminus B|$. Every injection $X\to Y$ uses some pair in $A\times B$. The lemmas `injection_count` and `rectangle` justify this step. Each move supplies such a rectangle and proves success for every pair in it. The Lean files use ordinary proofs and `decide`. They contain no proof placeholders. The optional translator [ribbon_gen.py](formal/ribbon_gen.py) searches for the rectangles and generates the game files from the certificate. Checking the Lean proofs does not run the translator.

[CubicDescent.lean](formal/CubicDescent.lean) verifies the component count, arithmetic invariant and strong induction of §3.4. Its step hypothesis is explicit. With $u=2-t$ and $m$ the number of working columns, the combinatorial construction gives

$$
m=m'+2,\qquad S'+2=S+2u,\qquad T'+2=T+1+u.
$$

The theorem `CubicDescent.descent` rules out the initial data $S=8,T=1$ under that hypothesis. The graph construction supplying the step, the interpretation of the local boards in the full matrix, the global induction and the translation to physical swaps are proved in the text. The formal verification covers only the indicated parts.

## References

1. Fedor Petrov. [Resolution of multiple edges](https://mathoverflow.net/questions/325477/resolution-of-multiple-edges). MathOverflow, question 325477, 2019.
2. Ilya I. Bogdanov, Fedor Petrov, Anton Sadovnichiy and Fedor Ushakov. [Biregular bipartite multigraphs and matchings in tensor products of bipartite graphs](https://arxiv.org/abs/2603.18253). [Full text](https://arxiv.org/pdf/2603.18253), 2026. See Conjecture 1, Remark 1.1, Theorem 3 and §3.3.
3. Kirill Romashov research project. [Disjoint swaps with ten participants and further cases of Petrov's conjecture](https://romashov-math.ruezhik.chatgpt.site/Petrov-Swaps.pdf). Working manuscript, 13 December 2026, §§1–2. The auxiliary-label and switching arguments used here are given in full in §2 above.


