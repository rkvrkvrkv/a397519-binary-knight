# Petrov’s balls conjecture for up to twelve participants

**Kirill Romashov research project**  
Working paper 1.0 · 26 December 2026 · Combinatorics

**Abstract.** Suppose each of $n$ participants holds $k$ balls, with exactly $n$ balls of each of $k$ colours. We give a computer-assisted proof that a single round of disjoint swaps suffices to give everyone one ball of every colour whenever $\min(n,k)\le12$. At $n=12$, the last cases in this project were $k$ congruent to $5$ or $7$ modulo $12$. We force three identical rows in an auxiliary binary matrix by a cut argument that also applies to unequal row degrees. The resulting finite proof has 4,218 roots. It covers every pairing of path endpoints allowed by the reduction. The companion archive contains the supporting lemmas, source code and exact checks.

Kirill Romashov initiated and directed the project. OpenAI’s ChatGPT developed the mathematical arguments, programs and text. This manuscript has not been peer reviewed.

## 1. The result

Write $P(n,k)$ for the assertion in the abstract, quantified over **all** initial distributions. Each ball may be swapped at most once. Petrov posed the question in 2019 [1]. We follow the convention for $n,k$ of Bogdanov, Petrov, Sadovnichiy and Ushakov [2]. Their Conjecture 1 retains every multiplicity. Their Remark 4.1 reports the bound nine. Our ten-participant result [3] used the same exception-matrix framework. The general conjecture remains open.

**Theorem 1.** For every positive integer $k$, both $P(12,k)$ and $P(k,12)$ hold. Together with the smaller cases verified in the companion archive, this gives $P(n,k)$ for all positive integers with $\min(n,k)\le12$.

Our main new reduction concerns the two outstanding residues in our earlier calculations at twelve. It allows unequal row degrees.

**Theorem 2.** Let $h\in\{5,7\}$. In a bipartite multigraph the twelve left vertices have degrees $12q_i+h$ and every right vertex has degree twelve. One can label the edges with twelve labels such that

1. each right vertex sees each label exactly once,
2. left vertex $i$ sees each label $q_i$ or $q_i+1$ times,
3. three left vertices have identical sets of labels of higher multiplicity.

In the original problem the left vertices are owners, the right vertices are colours and the edges are balls. Labels are provisional destinations. When $q_i=q$ for all $i$, the matrix of label counts is $qJ+R$ for $h=5$ and $(q+1)J-R$ for $h=7$, where $J$ is the all-ones matrix and $R$ has five ones in every row and column. Taking complements in the latter case preserves the three equal rows.

Sections 2–8 prove Theorem 2. The key is that each obstruction to a prescribed triple gives a cut of small capacity. When many rows have large degree, we rule out covering every triple by such cuts. With fewer large rows, it suffices to examine a bounded number of columns. Section 9 explains how the triple gives Theorem 1. The supporting files specified there form part of the proof.

## 2. A two-palette cut criterion

Let $A_{ic}$ count edges from $i$ to $c$. Write $a_c(T)=\sum_{i\in T}A_{ic}$, $q(T)=\sum_{i\in T}q_i$ and $t=|T|$. Define
$$
 f(T)=\sum_c \min(h,a_c(T))-h q(T)-(h-5)t.
$$
The truncated sums have diminishing increments, so $f$ is submodular. Thus $f(X)+f(Y)\ge f(X\cap Y)+f(X\cup Y)$. Also $f(\varnothing)=0$ and $f([12])=25$.

**Lemma 1.** A prescribed triple $W$ works in Theorem 2 if and only if every $T$ satisfies
$$
                        f(T)\ge5|T\cap W|.                       \tag{1}
$$

**Proof.** Reserve a palette of $h$ labels for the higher multiplicities in $W$. Exactly $h$ edges of each column must go to this palette. Row $i$ must contribute between $h q_i+h-5+5[i\in W]$ and $h q_i+h$. These bounds allow both palettes to have multiplicities between $q_i$ and $q_i+1$ at $i$.

Use a network from the source through columns and rows to the sink. Column-to-row capacities are $A_{ic}$, with the preceding bounds at column inputs and row outputs. The integral flow criterion with lower bounds gives two inequalities for each $T$. The sum of the lower bounds on $T$ is at most $\sum_c\min(h,a_c(T))$. The sum of the upper bounds is at least $\sum_c(h-a_c(T^c))_+$, where $x_+=\max(x,0)$. These follow by adding an unrestricted return arc and choosing the tighter side of the cut separately for each column. The upper-bound inequalities follow from the fractional choice of $h/12$ of each edge. The lower-bound inequalities are (1).

Within a palette of size $b$, split each row into groups of $b$ edges and at most one smaller group. Complete the resulting bipartite graph of maximum degree $b$ to a $b$-regular one using dummy vertices and edges, then use Hall’s theorem to remove $b$ perfect matchings. Their labels have the required multiplicities. Conversely any such labelling gives the first-palette flow. $\square$

Concentrating the loads $a_c(T)$ into twelves and at most one remainder cannot increase the sum of truncations. Both choices of $h$ give the following lower bounds for $f(T)$ in order of $t=0,\ldots,12$,
$$
        0,\ 5,\ 5,\ 8,\ 10,\ 11,\ 15,\ 15,\ 19,\ 20,\ 22,\ 25,\ 25.       \tag{2}
$$
Indeed the expression is $h\lfloor ht/12\rfloor+\min(h,ht\bmod12)-(h-5)t$. If (1) fails, then either $w=|W\cap T|=2$ and $t=2,3$, or $w=3$ and $t=3,4,5$. Call such a violating $T$ an obstruction.

**Reduction.** A row is heavy if $q_i>0$ and light otherwise. We can arrange that every heavy row has entries at most five, apart from at most one six. If $A_{ic}\ge7$, delete column $c$ and use its $12-A_{ic}$ other balls to replace that many balls of row $i$ in the other columns, retaining the owners of the transferred balls. There is enough room. The degree of row $i$ drops by twelve. If two columns together contain at least twelve balls from a heavy row $i$, we may also merge them after removing twelve of its balls.

For $i\notin T$ in the first operation, at most five balls move and the increase in the truncations is at most the deleted summand. In the second operation use subadditivity of truncation. For $i\in T$, apply the same estimates to the complement at threshold $12-h$, using
$$
 \min(h,x)=x-(12-h)+\min(12-h,12-x).
$$
The linear terms in the sum change by $-h$, cancelling the change in $-hq(T)$. Thus $f$ never increases. By Lemma 1 a triple for the reduced instance works for the original one. Each step removes a column. Write $D_0$ for the heavy rows after reduction and $H=|D_0|$.

## 3. The cost of an obstruction

Let $m(T)$ be the minimum cut capacity in the underlying bipartite graph when the rows on one side are precisely $T$ and columns are free. Thus
$$
          m(T)=\sum_c \min(a_c(T),12-a_c(T)).
$$
The function is symmetric and submodular by concavity of the individual summands as functions of $a_c(T)$. Applying submodularity to $X,Y^c$ gives
$$
       m(X)+m(Y)\ge m(X\setminus Y)+m(Y\setminus X).           \tag{3}
$$
After reduction, $m(\{i\})=12q_i+h\ge17$ for a heavy row and $5\le m(\{i\})\le7$ for a light one. Comparing the column loads with their nearest multiples of twelve also gives $m(T)\ge\operatorname{dist}(ht,12\mathbb Z)$.

For an obstruction let $C=\{c:a_c(T)\ge h\}$ and $|C|=q(T)+j$. Let $a$ count balls from $T$ outside $C$ and $b$ balls from other rows inside $C$. Then
$$
      0\le a\le 5w-1+(h-5)t-hj,\quad
      0\le b=a+12j-ht,\quad m(T)\le a+b.                    \tag{4}
$$
Substituting the possible integers $j$ gives the table. Entries list $(j,a_{\max},b_{\max})$.

| $w$ | $t$ | $h=5$ | $h=7$ | Bound on $m(T)$ |
|---|---|---|---|---|
| 2 | 2 | $(1,4,6)$ | $(1,6,4)$ | 10 |
| 2 | 3 | $(1,4,1)$ | $(2,1,4)$ | 5 |
| 3 | 3 | $(1,9,6),(2,4,13)$ | $(1,13,4),(2,6,9)$ | 17 |
| 3 | 4 | $(1,9,1),(2,4,8)$ | $(2,8,4),(3,1,9)$ | 12 |
| 3 | 5 | $(2,4,3)$ | $(3,3,4)$ | 7 |

Remove all light rows outside $W$ from the cut side at a cost of at most seven per row. We may also forget some heavy rows, leaving their side free. If the remaining trace $B$ has size $u$ and retains $w$ members of $W$, its cut cost is at most
$$
 C(2,u)=12-7(u-2),\qquad C(3,u)=21-7(u-3),\qquad w\le u\le2w-1.        \tag{5}
$$
Take the maximum over $t\ge u$ in the table after adding $7(t-u)$. This allows even for forgotten vertices that cost nothing.

**Mixed pairs.** We cannot have $f(T)\le9$ on one heavy and one or two light rows. For $h=5$ the heavy row alone gives at least $7q_i+4\ge11$ and light rows cannot decrease the value. For $h=7$ with one light row, the heavy row has at least $12q_i+7-5(q_i+1)-1=7q_i+1>6$ balls outside the $q_i+1$ columns of $C$. With two light rows it has at least $7q_i-4>1$ outside $q_i+2$ columns. Both contradict (4).

Mark a light row if together with two heavy rows it forms a set $T$ with $f(T)\le9$. At most one light row can be marked by a fixed heavy pair. Let $Q$ be the sum of the two $q_i$, so $Q\ge2$.

- For $h=5$ the pair has at least $12Q+10-10(Q+1)-2=2Q-2\ge2$ balls outside $Q+1$ columns. Hence the marked row has at least three inside $C$. Two such rows cannot use the same $C$ since $b\le1$. If the sets differ, a column in the first but not the second has at least eleven balls from the first triple, hence at least six from the heavy pair. This violates $a\le4$ for the second triple.
- For $h=7$ the marked row has at least six balls in $C$, whereas $b\le4$. Distinct sets $C$ are also impossible. In any column of the first $C$ the heavy pair has at least $12Q+14-1-10(Q+1)-2=2Q+1$ balls, since the other $Q+1$ columns of $C$ contain at most $10(Q+1)+2$ of its balls. This exceeds the permitted loss of one for the second triple.

Distinct marked rows use disjoint heavy pairs. If two pairs shared exactly one heavy row, the intersection would cost at least 17 by the singleton bound, yet the sum of the cut costs is at most ten, contradicting submodularity. Thus at most $\lfloor H/2\rfloor$ rows are marked.

When $H=4$ also exclude light rows $y$ with $f(D_0\cup\{y\})\le14$. There are at most four. If their number is $l\ge2$, then
$$
   7l\ \ge\sum_y m(D_0\cup\{y\})
       \ge(l-2)m(D_0)+\sum_y m(\{y\})\ge4(l-2)+5l.
$$
For the middle inequality use Lemma 2 below, identifying $D_0$ as one terminal of radius $l-2$ and taking the distinguished light rows to have radius one. Identify the remaining rows with a terminal of radius zero, adding an isolated zero terminal if needed. Each of the $l$ cuts has weight one. Distances between light terminals are two, their distances to $D_0$ are $l-1$ and their distances to zero are one. The distance from $D_0$ to zero is $l$.

## 4. A metric certificate

**Lemma 2.** In an undirected capacitated graph with nonnegative capacities, designate terminals including terminal zero. Vertices always required to be on the same side may first be identified. Assume that separating terminal $i$ from the others costs at least $p_i$. For cuts $B_j$ with weights $\lambda_j\ge0$, let $d(x,y)$ be the total weight separating $x,y$. If $\rho_i\ge0$, $\rho_0=0$ and $\rho_i+\rho_k\le d(i,k)$ for distinct terminals, then
$$
          \sum_j\lambda_j\,\operatorname{cost}(B_j)
                        \ge \sum_i p_i\rho_i.                 \tag{6}
$$

**Proof.** Put $g_i(x)=(\rho_i-d(x,i))_+$ on all vertices. The open balls of radii $\rho_i$ are disjoint by the triangle inequality. Each edge $xy$ satisfies $\sum_i|g_i(x)-g_i(y)|\le d(x,y)$. For endpoints in different balls use $\rho_i+\rho_k\le d(i,x)+d(x,y)+d(y,k)$. In all other cases use the Lipschitz bound for distance. The capacity-weighted sum of $d(x,y)$ over edges is the left side of (6). Every level set $\{x:g_i(x)>s\}$ for $0<s<\rho_i$ separates $i$ from the other terminals. Integrating their costs proves the bound. $\square$

**Retaining seven or eight heavy rows.** For $H\ge7$, identify all light rows with zero or add an isolated zero if there are none. For the current heavy terminals let $\mu(S)$ be the minimum cut cost with trace $S$ on them and zero outside. Forgotten heavy rows and all columns are free. Submodularity and (3) pass to $\mu$ by applying each inequality to two minimizing cuts. Initially all singleton costs are at least 17.

While more than eight nonzero terminals remain, forget one or two so as to preserve this property. Forgetting $i$ changes the cost of $v$ to the smaller of $\mu(\{v\})$ and $\mu(\{v,i\})$. We may therefore forget any $i$ in no pair costing less than 17. Otherwise the pairs costing less than 17 form a perfect matching, since two overlapping pairs would contradict (3). Choose a matched pair $P$ of largest cost and forget its two endpoints. For every remaining matched pair $\{v,w\}$, apply (3) to $P\cup\{v\}$ and $\{v,w\}$, giving
$$
 \mu(P\cup\{v\})\ge\mu(P)+\mu(\{w\})-\mu(\{v,w\})\ge17.
$$
A pair of $v$ with one member of $P$ also costs at least 17. This covers all placements of the forgotten vertices. Repeat until seven or eight remain.


**Four finite problems.** Superscripts in brackets denote repetitions of singleton lower bounds $p_i$.

| Case | Bounds on terminals | Triples to test | File |
|---|---|---|---|
| $H=4$ | $17^{[4]},5^{[2]}$ | at least two heavy | 4.cert |
| $H=5$ | $17^{[5]},5^{[2]}$ | at least two heavy | 5.cert |
| $H=6$ or seven retained | $17^{[6]},5^{[1]}$ | all | 6.cert |
| eight retained | $17^{[8]}$ | all | 8.cert |

For $H=4,5$ take all heavy rows and two light rows that are neither marked nor excluded at the end of Section 3. There are enough since $8-2-4=2$ and $7-2=5$. For $H=6$ add any light row. In these three cases identify all other rows with zero. With seven heavy terminals retained, weaken the last bound to five.

Suppose each tested triple $W$ has an obstruction. By (5) there is a trace $B$ with $|B\cap W|\ge w$, $w=2,3$, costing at most $C(w,|B|)$. For $H=4,5$ remove **all** light rows outside $W$ from the cut side, even distinguished ones. If the trace contains a light row, it belongs to $W$, it is the only light row there, and $w=3$. Indeed $w=2$ would give a mixed pair or a marked row as in Section 3. For $H=4$ a trace of size five could then only come from $D_0\cup\{y\}$, excluded in choosing $y$. Thus in both problems traces containing a light row have size at most $H$.

**Verification.** The checker in `12/dense/metric_check.py` reconstructs the cut lists. A node has some chosen traces with their $w$ values. A record starting with 0 specifies a tested triple still uncovered. The checker enumerates all possible covering traces with two reductions.

1. Two traces are incompatible if their combined upper bound is below the singleton lower bound for their intersection, or below the sum of the singleton lower bounds for the two differences. This follows by submodularity and (3), taking zero as the bound for any size other than one.
2. Permuting terminals while preserving $p$, the current triple and each previous trace preserves the constraints. For fixed $w$, retain one representative per list of counts in the classes of terminals with identical attributes. For problems 4 and 5, $p$ determines which rows are heavy.

A node with no continuations closes. A record starting with 1 gives nonnegative integer cut weights in selection order and terminal radii. The checker tests every distance constraint of (6) and the strict inequality $\sum\lambda_j C_j<\sum p_i\rho_i$. This contradicts (6) for any actual cuts having these traces. Induction from the leaves rules out a system of obstructions. Feasibility of arbitrary trace lists as distributions is never assumed.

| File | Nodes | Weighted leaves |
|---|---:|---:|
| 4.cert | 283 | 211 |
| 5.cert | 1,178 | 949 |
| 6.cert | 13,203 | 11,836 |
| 8.cert | 14,606 | 13,205 |

The checker also requires the end of the file. Linear programming is used only to discover weights. This proves Theorem 2 for $H\ge4$.

## 5. The remaining cases

For $h=5$ and $H\le3$ see Appendix A. With no heavy rows it suffices to find three light rows with coordinate sums at most five. Otherwise keep the columns where the heavy rows together have fewer than five balls. Submodularity reduces the problem to choosing one or two light rows. Appendix A explains why 96 profiles suffice.

For $h=7$, $H=0$ consider the five complementary labels. The triple $W$ must supply no balls to these labels. By the flow criterion we need precisely
$$
      \sum_{i\notin W}\min(5,A_i(C))\ge5|C|,\qquad A_i(C)=\sum_{c\in C}A_{ic}
$$
for each set of colours $C$. If the three largest column loads of $W$ have partial sums at most $7,12,17$, concentration gives the inequalities. Appendix B shows that in the absence of such a triple only 85 tables remain after sorting rows and columns. Each has at least 80 triples passing all 127 nonempty tests.

Through the end of Section 8 take $h=7$ and $1\le H\le3$. Two light rows are compatible if their coordinate sums are at most seven and, after adding any third light row, their total in any two columns is below twenty. By (4) this exactly excludes obstructions using only light rows for the pair. Three light rows have 21 balls. The additional obstruction occurs exactly when at least twenty of them lie in two colours. Appendix C gives a compatible pair among any eight light rows, allowing the third row to be outside the eight.

## 6. Minimizing over light rows

For a set of rows $B$, put
$$
     F(B)=\min_{Z\subseteq L_0} f(B\cup Z),\qquad L_0=[12]\setminus D_0 .
$$
Submodularity passes to $F$ by applying it to two minimizing extensions. Adding a light row cannot decrease $F$ and increases it by at most five. Indeed the change of $f$ for such a row is the gain in truncations minus two.

Write the chosen triple as heavy rows $U$ and light rows $Y$. An equivalent form of (1) is
$$
           F(S\cup Y)\ge5(|S\cap U|+|Y|)\quad(S\subseteq D_0).         \tag{7}
$$
Necessity follows by minimization. For sufficiency, remove from $Y$ the rows missing from the set under test, losing at most five per row. Other light rows are already accounted for by the minimum. Put
$$
   r=F(D_0),\qquad \Delta(Y)=F(D_0\cup Y)-r .
$$
For $S\subseteq D_0$ submodularity gives $F(S\cup Y)\ge F(S)+\Delta(Y)$.

A heavy row $i$ has $F(\{i\})\ge10$. On its own $f(\{i\})=5q_i+5$. For one or two added light rows use Section 3, and for more use (2). A heavy pair $P$ has $F(P)\ge8$. If any light row is added, apply (2). Otherwise $f(P)\le7$ would force $j=1$ by $a\le7+4-7j$, $b=a+12j-14$. Yet at least $12Q+14-10(Q+1)-2=2Q+2>4$ balls remain outside $Q+1$ columns, $Q=q(P)$.

**Lemma 3.** Among the three pairs of three heavy rows at most one satisfies $F(P)\le12$.

**Proof.** If $f(P\cup Z)\le12$ with $Z$ light, then $s=|Z|\le3$ by (2). Substitute 12 for $5w-1$ in (4) with $h=7$ and $t=2+s$. This yields
$$
 a\le16+2s-7j,\qquad 0\le b\le2+5(j-s).
$$
Hence $j\ge s$ by integrality, so
$$
              m(P\cup Z)\le a+b\le18-3s-2j\le18-5s.
$$
On the other hand $m(\{i\}\cup Z)\ge19-5s$ for each heavy $i$. Consider a cut with $q_i+j$ columns on the side of $\{i\}\cup Z$. If $j<s$, the volume difference is at least $7(1+s)-12j\ge19-5s$. If $j\ge s$, row $i$ alone has at least $12q_i+7-5(q_i+j)-1\ge13-5j$ balls outside the selected columns. Twice the external count for the selected rows plus $12j-7(1+s)$ is the cut cost. It is at least
$$
                   2(13-5j)+12j-7(1+s)=19-7s+2j\ge19-5s.
$$
If two distinct pairs have such extensions, each set difference contains one heavy row and at most as many light rows as the corresponding extension. The two lower bounds for the differences then exceed the two upper bounds for the extensions by at least two in total, contradicting (3). $\square$


**Selecting heavy rows for $H=2,3$.** We have $F(\{y\})=5$ for a light row and $F(Y)=10$ for a compatible pair by Section 5.

- If $r\ge15$ and $H=2$, take both heavy rows and any light row. For $H=3$ take all three heavy rows unless some pair $P$ has $F(P)\le9$. Then every other pair $Q$ satisfies $F(Q)\ge r+10-9\ge16$ by submodularity. Take one such $Q$ and an unmarked light row $y$. We have $F(P\cup\{y\})\ge10$ by (2) for four or more rows and by choice of $y$ for three. This proves (7).
- For $r=13,14$, the sum of singleton increments $\Delta$ is at least $\Delta(L_0)=25-r\ge11$. With at most ten light rows some increment is at least two. Take this light row and a heavy pair with $F(P)\ge13$. For $H=2$ take the unique pair, and for $H=3$ use Lemma 3. Every other pair has left side in (7) at least $8+2$.
- For $r=11,12$ either of two conditions suffices. If a light row has increment at least $15-r$, take it and a heavy pair with $F(P)\ge r$ as above. Alternatively, if a compatible light pair $Y$ satisfies $\Delta(Y)\ge5$, take it and a heavy row outside the only possible heavy pair with $F(P)<10$. Every $S$ containing the chosen row has $F(S)\ge10$, and all other nonempty $S$ have $F(S)\ge8$. This gives (7).
- For $r\le10$ it suffices to find a compatible light pair $Y$ with $\Delta(Y)\ge15-r$. Take a heavy row outside the only possible heavy pair with $F(P)<r$. Then $F(S)\ge r$ for each $S$ containing this row, enough for (7).

**One heavy row $i$.** If $q_i\ge2$, take $i$ and any compatible pair guaranteed by Appendix C. Section 3 and compatibility exclude obstructions meeting two chosen rows. For three chosen rows the heavy row alone contributes at least $7q_i+6-5j$ outside $C$ in (4). This gives at least $15,10,5$ for $j=1,2,3$ respectively, exceeding the corresponding bounds on $a$. If $q_i=1$ we have $f(\{i\})=r=10$. We need a compatible pair $Y$ with $r+\Delta(Y)\ge15$.

## 7. Reduction to at most eight columns

For $H=2,3$ and $r\le12$ let $T_0\supseteq D_0$ be the largest set with $f(T_0)=r$. It exists since minimizers are closed under union. Write $I=[12]\setminus T_0$, $l=|I|$. For $Y\subseteq I$ we can insist on including $T_0$ in the minimization of $F(D_0\cup Y)$. For any extension $T$ we have $f(T\cap T_0)\ge r$, hence $f(T\cup T_0)\le f(T)$. When $H=1$ and $q_i=1$, take $T_0=\{i\}$, $l=11$ without requiring maximality.

For $U\subseteq I$ we have
$$
          f([12]\setminus U)=25+2|U|-\sum_c(a_c(U)-5)_+ .
$$
Retain the $m$ active columns, those with $D_c=a_c(I)-5>0$, in nonincreasing order of $D_c$. Put $s=\sum D_c$. Then
$$
   1\le D_c\le7,\qquad r=25+2l-s,\qquad 5m+s\le7l.                 \tag{8}
$$
With $\lambda(S)=f(T_0\cup S)-r$ we obtain
$$
 \lambda(S)=\sum_{c=1}^m\min(D_c,a_c(S))-2|S|,\qquad
 \Delta(Y)=\min_{Y\subseteq S\subseteq I}\lambda(S).             \tag{9}
$$
For $H=2,3$, every nonempty $S$ satisfies $\lambda(S)>0$ by maximality of $T_0$.

By (2), $l\ge7$. If $l=7$ then $r\ge11$ and any singleton $Y$ has $r+\Delta(Y)\ge15$ by (2), since the extension contains at least six rows. For $l=8$ and $r\le10$ the same argument works for any compatible pair in $I$, which exists by Appendix C. Two finite tests remain.

**Test I.** For $l=9,10$ with $r\le10$, or $l=11$ with $r=10$, seek a compatible pair $Y$ with $r+\Delta(Y)\ge15$. At $l=9$ we have $r\ge8$, at $l=10$ we may use $r\ge5$. At $l=11$ the table has eight columns in total. The heavy row has entries at most six, so all eight columns are active, $D_c=7-A_{ic}$, $s=37$, with at most one unit entry in $D$.

**Test II.** For $8\le l\le10$ and $r=11,12$ seek a light row with $\Delta\ge15-r$ or a compatible pair with $\Delta\ge5$. Here the strict positivity in (9) is available.

In both tests allow arbitrary nonnegative integer rows on active columns of total at most seven. Column sums are exactly $5+D_c$. The omitted coordinates need not be enumerated.

- For $l<10$ require the largest active pair load to be at most seven, the largest two together at most twelve, and the remaining active load outside a largest active column to be at least two. The last condition ensures that one active and one hidden column together contain at most twelve of the fourteen balls. Two hidden columns contain at most ten. Thus no third light row can bring the total to twenty.
- For $l\ge10$ all light rows belong to $I$. Hidden columns have total light load at most five each. A violation involving twenty balls thus requires two active columns. After the coordinate test of seven, the pair must supply at least thirteen in those two columns. There can be only one such two-column set, since the total is fourteen. A violation requires $D_c+D_d\ge10$ and a third row supplying the difference up to twenty. Test for its presence.


## 8. Proof of the finite tests

**Profile enumeration.** Generate each nonincreasing list $D$ with terms from one to seven satisfying (8) and Section 7. The column ranges follow from $s/7\le m\le(7l-s)/5$. Possible row vectors of sum at most seven number at most $\binom{15}{7}=6435$. A counterexample must meet the column totals and admit evidence against each candidate pair or singleton already selected.

A node stores chosen rows, allowed remaining row types, residual column sums and the number $z$ of rows still to come. A type exceeding any residual is forbidden. If the total residual $R$ exceeds $7z$, stop this branch. Each remaining row has sum at least $R-7(z-1)$.

We use sets of types of which at least one must appear. Examples are types of sum at least the average remaining sum, analogous sets in each column, and the witness sets below. Branch on a shortest such list. For each member in turn, place it next and forbid only the earlier members of this list in the subsequent search. This partitions completions by the first type present in the chosen ordering. Repeated rows remain legal. The order of rows is immaterial, so the search loses no completion. A counterexample would stop the program with an error.

**Test I, `paired.cpp`.** Consider a pair $Y$ satisfying the sufficient compatibility tests or still vulnerable to a third row reaching twenty. Let $y_c=a_c(Y)$ and $g=\sum\min(D_c,y_c)$. In the absence of a violating third row, failure of the pair requires an extension $S=Y\cup X$ in (9) with
$$
      \sum_c\min((D_c-y_c)_+,a_c(X))\le 18-r+2|X|-g.          \tag{10}
$$
Since $f(T_0\cup S)\le14$, (2) gives $|X|\le l-9$. If $g<19-r$ take $X=\varnothing$. For $g\ge s-24$ there is no solution to (10), as $18-r+2(l-9)=s-25$. This allows advance exclusion of pairs of types for which a compatibility violation is also impossible.

Otherwise $|X|=1$ or $2$ and the budget on the right is at most three. Check witnesses among rows already chosen. If one of two witness rows is known, subtract its truncated contribution from the budget and replace the residual thresholds by the positive parts of their differences. If both are still to come, each alone must fit the budget for two. Given thresholds $e_c\ge0$ and budget $b\le3$, a future row $u$ satisfies $\sum\min(e_c,u_c)\le b$ exactly when some $P\subseteq\{c:e_c>0\}$ satisfies
$$
    \sum_{c\in P}e_c+\sum_{c\notin P,\ e_c>0}u_c\le b .
$$
Take the saturated positive thresholds as $P$. There can be at most three. Function `extend` enumerates these sets. Take the union of possible witness types over all cases, including types of a third row violating compatibility. Unless there is a witness already, at least one type in this union is compulsory. An empty union closes the node.

**Test II, `core.cpp`.** For a set $C$ of active columns put $u_i(C)=\sum_{c\in C}A_{ic}$ and
$$
 w(C)=\sum_{c\notin C}D_c-\sum_{i\in I}(2-u_i(C))_+ .
$$
The exact dual expression for (9) is
$$
 \Delta(Y)=\min_C\left(w(C)+\sum_{i\in Y}(u_i(C)-2)_+\right).     \tag{11}
$$
Choose the load in each term of the minimum in (9) on $C$ and the threshold on its complement. Then optimize independently over the inclusion of each optional row.

By strict positivity of $\lambda$ on nonempty sets, each row has at least three balls in active columns. For the full $C$, $w(C)=0$. Otherwise $w(C)\ge1$ because either the minimizing set of rows is nonempty or the sum of omitted thresholds is positive. Eliminate rows already violating these conditions on their own.

For a partial set of rows let $p$ denote $w$ with deductions only for chosen rows. Let $b$ be $7z$ minus the residual on $C$. Then
$$
         p-2\lfloor b/7\rfloor-((b\bmod7)-5)_+\le w(C)\le p.
$$
Indeed the remaining deficit $\sum(2-u_i(C))_+$ is the sum of $(v_i-5)_+$ with $v_i=7-u_i(C)$ and $\sum v_i=b$. Concentrating into sevens and one remainder maximizes this convex sum. Discard $C$ with lower bound above four. Tighten other bounds with the known inequalities on $w$.

Failure of a chosen singleton requires a value in (11) at most $14-r$. For a compatible pair it requires a value at most four. Check possible $C$ including the known contributions. If the upper bound already suffices there is no new constraint. If $p$ still needs to decrease by $d>0$, some future row has $u_i(C)\le1$. When $6d>b$, one must even have $u_i(C)=0$, since otherwise a unit decrease uses at least six units of $b$. Take the union over viable $C$ and possible compatibility failures. The same branching rule applies. At full depth the bounds are exact.

**Enumeration counts.** A dash means that the test does not apply.

| $l$ | $m$ | Profiles I | Nodes I | Profiles II | Nodes II |
|---:|---:|---:|---:|---:|---:|
| 8 | 5 | — | — | 17 | 4,967 |
| 9 | 5 | 4 | 6,922 | 8 | 106,959 |
| 9 | 6 | 22 | 34,834 | 60 | 171,523 |
| 10 | 5 | 1 | 10,144 | 3 | 481,126 |
| 10 | 6 | 41 | 12,025,399 | 40 | 17,150,002 |
| 10 | 7 | 61 | 405,047 | 144 | 29,524,182 |
| 11 | 8 | 110 | 140,448,602 | — | — |

Neither test finds a counterexample. An alternative implementation `paired_alt.cpp` verifies all 239 profiles of Test I in 1,381,868 nodes by minimizing over columns. For Test II, `core_alt.cpp` uses a different bound on completions and generates the profiles independently. It covers the same 272 profiles in 10,045,351 nodes. Files `paired.cert` and `core.cert` record per-profile counts. Here the proof requires rerunning the integer searches. Merely reading the counts would be insufficient.

This completes the proof of Theorem 2. $\square$


## 9. From three equal rows to swaps

The supporting lemmas and certificate formats referred to below are included under `previous/` in the archive. They predate Theorem 2. Earlier lists of open cases describe that stage of the work. The present verification regenerates its own starting states.

**Reduction.** Give the labels in Section 1 the names of the participants. If independent permutations of the rows and columns make $R$ symmetric, the destination matrix is symmetric too. Pair the balls with destinations $i\to j$ and $j\to i$ bijectively and leave the diagonal balls fixed. Every colour sees each destination once. Transposition is valid as well. If $u(e)$ and $v(e)$ denote the owner and colour of ball $e$, a solution is an involution $\iota$ making $e\mapsto(u(\iota(e)),v(e))$ bijective. Replace $e$ by $\iota(e)$ and exchange coordinates to solve the transposed problem.

**Allowed switches.** Fix any admissible labelling and two label columns $i,j$. For each colour draw an arc from the owner of the ball labelled $i$ to the owner of the ball labelled $j$. For the minus sign in Section 1 reverse all arcs. The outdegree minus indegree at $x$ is $R_{xi}-R_{xj}$. Match incoming and outgoing arcs locally until one side runs out. The resulting cycles and open trails pair the rows with bits $10$ with those having $01$. Choose any subset of these trails. Interchange the two labels on each colour traversed by a chosen trail. Internal changes cancel, and the two bits at each endpoint are interchanged. The labelling remains admissible.

Fix such a bijection for **each** pair of columns at the same labelling. Switches on disjoint column pairs may be made jointly because they use distinct balls. Bijections involving changed columns may change, whereas those on untouched columns may be kept. These operations only change labels.

**Why the list of roots suffices.** In a putative counterexample choose the largest $R$ in row-major lexicographic order, $1>0$, over all admissible labellings and independent permutations. The first row has mask $3968=111110000000_2$. By Theorem 2 we can start with three such rows, so the maximum starts this way. The multiplicity $a$ of this row is at most five. If $a=5$, a block of order seven remains, whose complement has degree two. A degree-two bipartite matrix can be symmetrized componentwise. On a cycle number the rows and columns so that row $i$ has ones in $i,i+1$ modulo the part size. Rename column $j$ as $-j$. The condition for an entry to be one now depends only on the sum of its indices.

For $a=3,4$ let $t$ count the ones of the next row outside the first five columns. It is minimal over labellings preserving the first $a$ rows, since a closer row could be placed next and its ones moved left within each column group. Parts 1 and 2 of the theorem in `Double.md` give $t\le a$ and exclude equality for $a=4$. The corollary in `TwoMissing.md` excludes equality for $a=3$. The prefix $3968,3968,3968,3680,3608$ is excluded by `Seven.md`, which uses a separate check of 925 states of order seven including 812 transitions.

Rows in every prefix are nonincreasing. In any column pair every $01$ must be matched to an earlier $10$, since a switch would otherwise increase the matrix. Column heights after each row are thus nonincreasing from left to right. The function `generate` enumerates these continuations, excluding overflow and failure to reach five. It discards a prefix if a permutation increases it or if, for some column pair, **every** injection of $01$ rows into earlier $10$ rows allows a subset of switches increasing it after permutations. At full length, symmetrizability is another exit. Call each remaining matrix a root.

**Why the certificate covers all pairings.** For a fixed root the records exclude successive states from the labellings of this counterexample. There are three exits. One can exceed the root, symmetrize the matrix, or reach an already excluded state. To test the first exit we can compare heights as in Section 2 of `Twelve5.md`. When a prefix agrees with the root, any two columns of equal height have all their upper differences paired within the prefix. Switching all lower differences interchanges just the lower parts. Thus the next row can be sorted within equal-height groups while preserving earlier rows. If the respective counts of ones in these groups agree with the root, continue. A first strict increase contradicts maximality.

A simple record checks all bijections of one column pair. A joint record gives conjunctions of events. An event means that a specified row set is a union of whole pairs of a bijection. The checker verifies an exit for each recorded conjunction, then verifies that every tuple of bijections satisfies at least one conjunction. It builds each domain from all permutations, deletes incompatible values and branches exhaustively on the remainder. For a further move on changed columns it again considers all required new bijections. The detailed rules and the proofs of the reductions are in Sections 3–5 and 7 of `decode.md` and Sections 2–3 of `Twelve5.md`. These sections and `Double.md`, `TwoMissing.md` and `Seven.md` form part of this proof.

The checker accepts only if each independently generated root is covered exactly once. No exceptions are allowed. There were 5,072 full candidates before the last comparison, 4,938 canonical matrices and 77 symmetrizable ones among the latter. The injection tests left **4,218 roots**. All were excluded. The joint checks processed 516,415 prohibitions and 1,659,444 local bijections counted with repetitions across states. The latter count measures local domain sizes. Coverage of tuples follows from the domain argument.

**Other residues and smaller sizes.** At distance at most two from a multiple of twelve use the labelling in Section 1 of `decode.md` and the trivial degree-zero and degree-one cases or the degree-two argument above. For distance three use the general theorem of `previous/three/README.md` [4]. For four use Theorem 2 of `decode.md` with `Petrov-12-4.txt`. For six use `Frontier.md` with `Half.md` and `TripleRows.md`. The cases through eleven are treated in `decode.md` with the same general result for distance three. From the archive root, `bash 12/replay.sh all` reruns the computational parts of these arguments. This proves Theorem 1. $\square$


# Appendix A. Residue five with at most three heavy rows

Use the notation of Section 2 after reduction, with $h=5$, $D=D_0$ and $L=12-H$. We have $f(\{i\})\ge7q_i+4\ge11$ for heavy $i$. Adding a light row increases $f$ by between zero and five. With $Y=W\setminus D$, it therefore suffices to check
$$
 f(S\cup Y)\ge5(|S\cap W|+|Y|)\quad(S\subseteq D).                  \tag{A1}
$$
Remove missing members of $Y$ at a cost of at most five each. Additional light rows do not decrease the left side.

In this appendix two light rows are compatible when their coordinate sums are at most five, equivalently $f(\{i,j\})=10$. Any ten light rows contain a compatible pair. If they are binary, any pair works. Otherwise choose a row with an entry at least two. An entry $x>0$ conflicts with at most $\lfloor(12-x)/(6-x)\rfloor$ rows at that coordinate. For partitions $5,41,32,311,221,2111$ of five the sums of these bounds are $7,6,5,7,6,8$, all below nine.

For $H>0$ put $r=f(D)$. Call the $m$ columns with $b_c=a_c(D)<5$ visible. Sums involving $b_c$ below are over these columns. Then
$$
 r=25-5m+\sum_c b_c,\qquad
 \sum_c(12-b_c)=25+7m-r\le5L.                                  \tag{A2}
$$
For light rows $Y$ the gain is $\Delta(Y)=f(D\cup Y)-r=\sum_c\min(5-b_c,a_c(Y))$. Submodularity gives $f(S\cup Y)\ge f(S)+\Delta(Y)$ for $S\subseteq D$.

For a visible column set $p=5-b_c$. Its light entries sum to $7+p$ and each is at most five. Concentrating them into fives and one remainder minimizes their sum after truncation at $p$. For $p=1,2,3,4,5$ the minima are $2,4,6,9,12$. Hence
$$
                 \sum_{i\notin D}\Delta(\{i\})\ge2(25-r).                \tag{A3}
$$
For $H=2,3$ and $12\le r\le14$ some light row thus gains at least three.

Every heavy pair $P$ satisfies $f(P)\ge7$. Indeed, let $Q=q(P)\ge2$, let $Q+j$ count columns with $a_c(P)\ge5$, and let $b$ count balls of $P$ elsewhere. Then $f(P)=5j+b$. If $j\ge2$ we are done. Otherwise the pair has at most $10(Q+j)+2$ balls on the saturated columns, so
$$
 f(P)\ge5j+12Q+10-10(Q+j)-2=2Q+8-5j\ge7.
$$
If $f(P)\le9$ then $j=1$ and $b\le4$. The other rows together have only $2+b\le6$ balls on those $Q+1$ saturated columns.

**One heavy row.** If $q_i\ge2$ then $r\ge18$. Take this row and a compatible light pair. Otherwise there are six colours and $r=11$ or 12 according as the heavy row does or does not have a six. When $r=11$, $m\le5$. Always $m\ge3$ by (A2). The pair test below suffices.

**Two heavy rows.** For $r\ge15$ take both heavy rows and any light row. For $12\le r\le14$ choose the light row by (A3). Singleton heavy sets in (A1) have value at least eleven. For $7\le r\le11$ we have $j\ge1$ in the heavy-pair bound since $j\le0$ would imply $r\ge12$. Thus $m\le4$ and (A2) gives $m\ge3$. Take either heavy row and a pair passing the test below.

**Three heavy rows.** Let $X$ be the largest value of $f$ on a heavy pair. The sum for any two distinct pairs is at least $r+11$ by submodularity, so $2X\ge r+11$.

If $r\ge15$ and all heavy pairs have value at least ten, take $D$. If a pair has value below ten, both other pairs have value at least $r+11-9\ge17$. Choose a light row with all five balls outside the saturated columns of the deficient pair. Such a row exists since nine light rows share at most six balls there. Adding it to the deficient pair increases the value by at least $5-b$, giving at least $5+b+5-b=10$. Take this light row, one member of the deficient pair and the third heavy row. The bounds just obtained give (A1).

For $12\le r\le14$ we have $X\ge12$. Take a maximizing pair and a light row with gain at least three by (A3). This row gains at least three on every heavy pair, giving fifteen on the chosen pair and at least ten on the others.

For $r\le11$ at most one pair has value below $r$, since otherwise $r+11\le2(r-1)$. Choose a heavy row outside that pair if it exists. Every subset of $D$ containing the chosen row has value at least $r$. A compatible pair with $\Delta\ge15-r$ now suffices. For a heavy pair missing the chosen row we have $7+\Delta\ge11$. By (A2), $3\le m\le4$ and $r\ge8$, since $m=3$ gives $r\ge10$ and $m=4$ gives $r\ge25+28-45=8$.

**The finite pair test.** Retain the visible columns and merge all others into one. The $L$ rows have sum five and column sums $12-b_c$ followed by $5L-\sum_c(12-b_c)$. In the following ranges subject to (A2) and $0\le b_c\le4$, the search always finds a pair with visible loads $z_c$ satisfying
$$
 z_c\le5,\qquad \sum_c z_c\ge5,\qquad r+\sum_c\min(5-b_c,z_c)\ge15 .
$$
The first two conditions give compatibility even on the merged column and hence after splitting it back.

| $H$ | $m$ | $r$ | Additional constraint |
|---|---|---|---|
| 1 | 3–6 | 11–12 | $m=6$ requires $r=12$ |
| 2 | 3–4 | 7–11 | |
| 3 | 3–4 | 8–11 | |

When $H=0$ we have five colours. Instead seek three rows with all coordinate sums at most five, which give (A1) directly.

Order the visible columns by nondecreasing $b_c$ and the rows lexicographically in nondecreasing order with repetitions. The first row may be taken nondecreasing within each group of equal $b_c$, by minimizing that first row over the allowed permutations. For $H=0$ all five columns form one group and the merged column is zero.

Enumerate nonnegative row vectors of sum five at least as large as the last row in this order. Reject a vector exceeding a residual or completing a good pair, or a good triple when $H=0$. Also reject if the first coordinate times the number of unfilled rows including the present row exceeds the residual of column one, since future first coordinates cannot decrease. Thus every counterexample would reach length $L$.

| $H$ | Profiles | Prefixes including empty | Reaching $L$ |
|---|---:|---:|---:|
| 0 | 1 | 5,393,736 | 0 |
| 1 | 49 | 372,529 | 0 |
| 2 | 24 | 270,789 | 0 |
| 3 | 22 | 34,126 | 0 |

The programs `tri5.cpp` and `tri5_check.py` independently generate the profiles and rows. The latter intersects permitted row sets for triples and recomputes residual capacity for pairs. The certificate compares counts at each depth for each profile. $\square$


# Appendix B. Residue seven with no heavy rows

Consider a $12\times7$ table with row sums seven and column sums twelve. We must choose five balls per colour, at most five per owner, avoiding a triple $W$ of owners. The two palettes then work as in Section 2.

A source supplies five units to each colour, which sends flow along edges of capacities $A_{ic}$ to owners outside $W$, each with capacity five to the sink. For colours $C$ on the source side the minimum cut has value
$$
      5(7-|C|)+\sum_{i\notin W}\min(5,A_i(C)).
$$
Hence a flow of 35 exists exactly under the inequalities in Section 5.

Write $p,q,r$ for the three largest column loads in $W$, in descending order. It suffices that
$$
              p\le7,\qquad p+q\le12,\qquad p+q+r\le17.              \tag{B1}
$$
Indeed, for $y=\sum_{i\notin W}A_i(C)$ the sum of truncations is at least $5\lfloor y/7\rfloor+\min(5,y\bmod7)$ by concentrating into sevens. For $|C|=1,2,3$ the lower bounds on $y$ are $5,12,19$. For $|C|=4,5,6,7$ we have $y\ge12|C|-21$, giving truncation bounds $20,29,37,45$. These suffice in every case.

**The 85 exceptions to (B1).** The following search in `tri70.cpp` leaves 85 sorted tables without a triple fulfilling (B1), allowing possible repetitions up to permutations. On each, direct testing finds at least 80 triples fulfilling the exact flow inequalities. This last number is asserted only for the 85 tables.

1. Sort rows and columns lexicographically in nonincreasing order. Every orbit has such a representative, for example a row-major lexicographic maximum. Each next row ranges over $\binom{13}{6}=1716$ weak compositions of seven into seven labelled columns.
2. With $a$ rows fixed, restrict every future row by the ordering, the residual capacities and the requirement that together with any two fixed rows it must fail (B1). On inserting a row only new pairs need attention. Forbidden masks depend only on coordinate sums of the two rows.
3. For the immediate next row, ensure column order. If adjacent column prefixes coincide, the new left entry must be at least the right one. After the first difference the order is fixed.
4. For residual $b>0$ in a column, some future row has an entry at least $\lceil b/(12-a)\rceil$ there. Cut the branch if no such type exists. In the first column the next row already needs this bound by row order.
5. At depth twelve all capacities are filled since total capacity equals 84. Test all $\binom{12}{3}$ triples against all 127 nonempty colour sets.

The counts at depths zero through twelve are
$$
\begin{gathered}
1,\ 15,\ 1298,\ 97977,\ 4160503,\ 40210382,\ 36644403,\\
6077188,\ 369691,\ 15822,\ 1834,\ 671,\ 85.
\end{gathered}
$$
Each certificate record gives the twelve rows, one admissible triple mask and the number of admissible triples. The Python checker `tri70_check.py --all` tests margins, order, failure of (B1) for every triple, and all 18,700 networks using augmenting paths. Exhaustiveness of the list comes from the enumeration. $\square$

# Appendix C. Eight light rows

Consider nonnegative integer rows of sum seven in a table whose column sums are at most twelve. Recall that compatibility requires pair loads at most seven in each column and, on adding **any** third light row, total load at most nineteen on any two columns.

**Lemma.** Among any eight light rows there is a compatible pair, even allowing the third row to be outside the eight.

**Proof.** First suppose we have four pure rows, each supported on a single colour. Their four colours are distinct. At most five balls in each colour remain elsewhere. If all six pairs are incompatible, each pair has a witness supplying at least six balls in its two colours. Both main colours are needed to reach twenty. One witness cannot serve two disjoint pairs. If it serves two pairs with a common colour $a$, it supplies at least $6+6-7=5$ in $a$, hence exactly five, and one in each of the other two colours. The third pair containing $a$ has no witness, since the remaining supply of $a$ is exhausted and this witness does not work. Thus if all pairs fail we need distinct witnesses, requiring $6\cdot6=36$ balls in four colours with only $4\cdot5=20$ available.

Next suppose there are five rows of type $6+1$. Say that each points to its singleton colour. Two rows with distinct main colours are compatible when neither points to the main colour of the other. The largest coordinate of their sum is six and the two largest sum to twelve. If the five main colours are distinct, five pointers cannot cover ten pairs. Otherwise a main colour repeats twice and is exhausted. There are at least three main colours by capacity. Either of the two repeated-colour rows fails to point to at least one of the other main colours, and a reverse pointer is impossible.

Now let $x$ in the eight have largest entry at most five. A first kind of conflict violates the coordinate condition with $x$. An entry $a>0$ of $x$ permits at most
$$
   \left\lfloor\frac{12-a}{8-a}\right\rfloor
$$
such conflicts, one for $1\le a\le3$ and two for $a=4,5$. For seven ones, only pure rows can conflict, so if all seven do, the first case applies.

For a violation of the second condition the two columns must contain at least six balls of $x$. Two further light rows supply at least thirteen together and at least six each. At most eighteen balls in the columns remain outside $x$, so after these two rows at most five are available. Thus each eligible column pair contributes at most two conflicts.

For $5+2$, $4+3$, $4+2+1$ and $3+3+1$ there is only one eligible pair of columns and at most four conflicts of the first kind, hence at most six altogether. For $5+1+1$ on colours $a,b,c$, the colour $a$ gives at most two conflicts of the first kind. Charge to $b$ both its first-kind conflicts and those from the columns $a,b$. There are at most two in total. Indeed if a two-column violation occurs, all rows apart from $x$ and its two witnesses have together at most five balls there. A pure row of colour $b$, the only possible first-kind conflict at $b$, must itself be one of the two witnesses if it exists. The same holds for $c$, again giving at most six conflicts in all.

For the other partitions with maximum at most five there is no second-kind conflict and at most six first-kind conflicts. Indeed, apart from seven ones, there are at most six parts and at most four if one part is at least four. Thus $x$ has a partner among the other seven unless four pure rows were already found. If there is no such $x$, the eight contain four pure rows or five rows of type $6+1$. $\square$

For light rows alone, compatibility of $i,j$ is equivalent to $f(T)\ge10$ on every light set containing both. For two rows this is the coordinate test. For three, at least sixteen of the 21 balls must survive truncation at seven. One column loses at most five and three lossy columns require at least 24 balls. A loss of at least six therefore occurs exactly when two columns hold at least twenty. For four or more rows use (2).

## References

[1] F. Petrov. [Resolution of multiple edges](https://mathoverflow.net/questions/325477/resolution-of-multiple-edges). MathOverflow, question 325477, 2019. The original question uses the opposite convention for $n$ and $k$.

[2] I. I. Bogdanov, F. Petrov, A. Sadovnichiy and F. Ushakov. [On biregular multigraphs and matchings in tensor products of bipartite graphs](https://arxiv.org/html/2603.18253v2). arXiv:2603.18253v2, 6 November 2026. Conjecture 1 and Remark 4.1.

[3] Kirill Romashov research project. [Disjoint swaps with ten participants and further cases of Petrov’s conjecture](https://romashov-math.ruezhik.chatgpt.site/petrov/). Working paper, 13 December 2026.

[4] Kirill Romashov research project. [Disjoint swaps in Petrov’s problem for residues $+3$ and $-3$](https://romashov-math.ruezhik.chatgpt.site/combinatorics/Petrov-Three.pdf). Working paper, 26 December 2026.

**Version 1.0 and verification files.** [Paper, supporting lemmas and executable checks](https://romashov-math.ruezhik.chatgpt.site/petrov/12/v1/). Sections 2–8 and Appendices A–C contain the triple argument. Section 9 uses the auxiliary proofs distributed with this version, several of which are in Russian.

