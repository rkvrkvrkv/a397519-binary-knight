# The exact number of infinite seeds for transitive matching codes in class G′

**26 December 2026 · Working paper · Not peer reviewed**

Kirill Romashov set the research question and directed the project. ChatGPT developed the proof, code and exposition.

## Abstract

A code at length $n$ consists of one orbit of a pair of words. A permutation acts on the two words simultaneously, the group is transitive on positions, and either projected word must determine the pair. How many infinite words of pairs must we keep if, at each length, the seed must be a literal prefix of one of them? We require a vanishing rate loss against the best transitive orbit at that length.

For the family G′ of [R, §28a] we give an exact finite algorithm. When a finite list exists, two seeds have separate roles. The remaining cost is a partition minimum over finitely many widths. A test using a greatest common divisor and sums of binomial coefficients decides which widths can share a seed. It applies to arbitrary mixtures of even and odd widths. Periodic seeds attain the minimum, and adding any of the optional edges in the family leaves it unchanged.

## 1. Model and scope

Let $G=(X,Y,E)$ be a finite bipartite graph. A length-$n$ message is a distinct pair $(x,y)\in X^n\times Y^n$ with $(x_i,y_i)\in E$ for each $i$. Equivalently it is an element of $E^n$. A matching is a set of messages on which both projections are injective. Symbols and blocks inside a message may repeat. Duplicating a pair adds no message.

For $z=(x,y)$ and $H\le S_n$, use the same coordinate permutation on both tapes. The orbit $Hz$ has size $|H|/|H_z|$ and is a matching exactly when $H_x=H_y$. Indeed, equality of two projected words reduces by an inverse permutation to membership in the corresponding stabilizer. We require $H$ to act transitively on the $n$ positions. We use one orbit at each length. The group may depend on the length and on the seed, with no nesting constraint.

Write $M_n$ for the largest matching size and $\tau_n$ for the largest rate $n^{-1}\log |Hz|$ of a matching orbit under these rules. All logarithms are to base two. Put $R_n=n^{-1}\log M_n$ and $C=\lim_n R_n$. The limit follows from concatenation. A finite list $z^{(1)},\ldots,z^{(k)}\in E^{\mathbb N}$ works if for every $n$ we can choose one index $j(n)$ and a position-transitive group $H_n$ so that the orbit of the **first $n$ symbols** of $z^{(j(n))}$ is a matching of rate $\tau_n-o(1)$ as $n\to\infty$ through all integers. Set $N(G)$ equal to the least such $k$, or $\infty$ if no finite list works.

Ahlswede and Cai [AC, p. 551, §VIII.A, Problem 2] ask for explicit capacity-achieving matchings and ask whether a permutation orbit can supply them. Their question imposes neither position transitivity nor a fixed list of infinite seeds. We study these additional constraints, using the length-dependent transitive optimum as benchmark. In our family $\tau_n$ tends to a value strictly below capacity along the primes. Example 2 and formulas (7.4)–(7.5) on the same page of [AC] describe the unrestricted matching sizes and capacity of a star example.

**Class G′.** Fix $d\ge1$ and $L\ge2$. Each tape has $d$ centers indexed by colors $c\in\{1,\ldots,d\}$ and $dL$ leaves $(c,b)$ with label $b\in\{0,\ldots,L-1\}$. Each leaf is joined to the center of its own color on the other tape. Any further edges incident to a center are allowed. There are no edges between leaves. Write $\Sigma$ for the mandatory edges. A symbol $(A,c,b)$ has its leaf on the left, and $(B,c,b)$ has its leaf on the right.

**Relation to the earlier paper.** Theorem G′ of [R, §§28a–28c] characterized finiteness, gave the upper bound $t+1$ with $t$ defined below, and proved $N(G)=2$ when $L\mid d$. The minimum was asked for in [R, §57]. We resolve that question in class G′. We give the needed rate and rigidity arguments in the appendix, so the proof can be read without [R]. The general minimum for arbitrary finite bipartite graphs is outside the result.

## 2. Algorithm and main theorem

For an integer width $a\ge1$ set

$$
 F_a(L)=\sum_{i=0}^a\binom ai L^{\min(i,a-i)},\qquad
 A_a=\frac{a d^{a-1}F_a(L)}{2}.
$$

Let $t$ be the least positive integer with $L\mid d^t$, or $\infty$ if none exists. For finite $t$ form the exceptional set

$$
 \mathcal B=\{a\in\mathbb Z:2\le a\le t,\ L\nmid a d^{a-1}\}.
$$

For a nonempty $S\subseteq\mathcal B$ compute

$$
 T=\gcd_{a\in S} A_a,\qquad T=qL+p,\qquad 0\le p<L .
$$

Call $S$ **admissible** if it passes all of the following tests.

1. Require $T\ge L$.
2. If $S$ contains any even width, require $q\ge p$.
3. For each even $a=2r\ge4$ in $S$ compute

$$
 D=\frac{A_a}{L+1},\qquad
 Z=\frac{A_a}{T}q-D=\frac{D(q-p)}{T},\qquad
 Q_m(h)=\sum_{j=0}^{\min(m,h)}\binom mj p^{m-j}(L-p)^j.
$$

With $x_+=\max(x,0)$, require

$$
 d^a\sum_{m=r+1}^{a}\binom am
       \sum_{h=0}^{m-1}\big(L^{a-m}-Q_m(h)\big)_+
 \ \le\ d(L-p)Z . \tag{1}
$$

All arithmetic is integral. Let $\chi(\mathcal B)$ be the minimum number of nonempty admissible parts in a partition of $\mathcal B$, with $\chi(\varnothing)=0$.

**Theorem 1.** For every graph of class G′,

$$
 \boxed{N(G)=
 \begin{cases}
 \infty,&t=\infty,\\
 2+\chi(\mathcal B),&t<\infty.
 \end{cases}}
 \tag{2}
$$

Every singleton part is admissible. Whenever the minimum is finite, periodic words on $\Sigma$ attain it.

For example, $d=6,L=96$ gives $t=5$ and $\mathcal B=\{2,3,5\}$. The values $A_2,A_3,A_5$ are $1164,31212,600313680$. The widths 3 and 5 share a seed since their gcd is $108$. The gcd for 2 and 3 is only $12$. Thus $N(G)=4$. The partition problem must allow nonconsecutive widths.

## 3. Widths, covers and frequencies

A matching of width $a$ will also be called a table, its messages being its rows. For rows on $\Sigma$, either projection determines the orientation and color at every position. Fix an orientation word with $i$ letters $A$ and fix a color word. The two sets of possible projections have sizes $L^i,L^{a-i}$. Every pairing is allowed, so we can saturate the smaller set.

For the reverse inequality, take all left words with at most $a/2$ leaves and all right words with strictly fewer than $a/2$ leaves. They cover every edge of the graph on word pairs, since a pair has at most $a$ leaves altogether. This cover has the same size as the construction, even in the presence of optional edges. Thus, as in [R, §28a],

$$
 M_a=d^a F_a(L),\qquad aM_a=2dA_a,\qquad
 C=\log(2d)+\tfrac12\log L . \tag{3}
$$

The central term gives the lower bound for the limit, and $F_a(L)\le 2^a L^{a/2}$ gives the upper bound. In fact $R_a<C$ for each finite $a$. Also $R_b<R_a$ whenever $b$ is a proper divisor of $a$. Indeed $F_{u+v}>F_u F_v$ for positive $u,v$ by concatenating orientation words. The size of the smaller class of positions in the concatenation is at least the sum of the two smaller sizes, strictly so for opposite constant words.

Every maximum table uses every vertex of the cover exactly once, and every row meets it at just one endpoint. This holds also with the tapes interchanged. In particular each leaf on either tape occurs at all widths $a\ge2$. For $a=2r$ all words with at most $r$ leaves on either tape occur. They account for exactly

$$
 a d^{a-1}\sum_{j=0}^{r-1}\binom{2r-1}{j}L^j
       =\frac{A_a}{L+1}=D \tag{4}
$$

occurrences of each particular leaf on that tape, by first specifying its position. The identity follows from Pascal's rule, which gives $F_{2r}(L)=(1+L)F_{2r-1}(L)$. Pairing terms at odd widths also shows that $F_a(L)/2$ is an integer congruent to $1$ modulo $L$ at every width.

Let $\mathcal E_a$ denote the finite set of edge laws obtained by counting symbols over all $aM_a$ positions of a maximum table and dividing by $aM_a$. A leaf frequency is the corresponding marginal probability on its tape. Uniform leaf frequencies $1/(2dL)$ can occur only if

$$
                         L\mid a d^{a-1}, \tag{5}
$$

by integrality and the congruence above.

As $a\to\infty$, all leaf frequencies tend uniformly over $\mathcal E_a$ to $1/(2dL)$. Indeed, for a uniformly chosen row either projected word has entropy $\log M_a$. By subadditivity and concavity, the entropy of a uniformly chosen coordinate on each tape is at least $R_a$. If the probabilities of a leaf are $u,v$, then $u+v\le1$ and

$$
 R_a\le H_X\le 1+\log d+u\log L,\qquad
 R_a\le H_Y\le 1+\log d+v\log L.
$$

By (3), both $u,v$ tend to $1/2$. In any limit law, both conditional distributions on leaves must attain their maximum entropy $\log(dL)$, by the equality conditions in the displayed bounds. Compactness gives the uniform assertion.

## 4. Why the tests are necessary

Assume $t<\infty$, so that $d\ge2$ and every prime divisor of $L$ divides $d$. For $a\le t$ we have $L\ge 2^t\ge 2^a$. Indeed some prime $\ell\mid L$ satisfies $v_\ell(L)>(t-1)v_\ell(d)$, giving $v_\ell(L)\ge t$.

Fix a nonempty $S\subseteq\mathcal B$. The remainder $p$ is nonzero by (5) and the definition of $\mathcal B$, since $L\nmid A_a$ for every $a\in S$. Every prime divisor of $L$ divides all the $A_a$ and hence divides both $p$ and $L-p$. In particular

$$
                            2\le p\le L-2. \tag{6}
$$

Suppose maximum tables of these widths have the same leaf frequencies. They may use optional edges. By the gcd identity for the integers $aM_a=2dA_a$, each common frequency can be written $z/(2dT)$ with integral $z$. Each $z$ is positive, and their sum over the $2dL$ leaves is at most $2dT$. This gives $T\ge L$. Some $z\le q$, and at any even width (4) forces $(A_a/T)q\ge D$, equivalently $q\ge p$.

For an even $a=2r\ge4$, select a tape on which the sum of $z$ is at most $dT$. Call the $dp$ leaves with largest $z$ frequent, breaking ties arbitrarily. Call the other $d(L-p)$ leaves rare. The rare sum is at most $d(L-p)q$. Otherwise at least one rare leaf would have $z\ge q+1$, so every frequent one would as well, contradicting the sum bound $dT$. After accounting for all words with at most $r$ leaves, the remaining number of rare occurrences is therefore at most

$$
                   d(L-p)((A_a/T)q-D)=d(L-p)Z.
$$

On the opposite tape every word with $i<r$ leaves must occur. Its partner on the selected tape has strictly more than $r$ leaves, by the tight cover, and at most $a-i$ leaves. The latter inequality allows pairs using center-to-center edges.

For any $h\ge0$ the number of words on the selected tape with $m$ leaves and at most $h$ rare ones is $d^a\binom am Q_m(h)$. This count needs only the sizes $dp$ and $d(L-p)$, regardless of how the leaves are distributed among colors. The numbers $Q_m(h)$ are nondecreasing in $m$ by appending one fixed frequent label to a word on $L$ labels. Thus the positive differences $L^{a-m}-Q_m(h)$ for $m>r$ form an initial interval ending at some $m_0$, possibly empty. If nonempty, all words on the opposite tape with $a-m_0\le i<r$ leaves require distinct partners having between $r+1$ and $m_0$ leaves. Subtracting the available partners with at most $h$ rare leaves shows that at least

$$
                 d^a\sum_{m=r+1}^a\binom am (L^{a-m}-Q_m(h))_+
$$

partners have more than $h$ rare leaves. For the empty interval this bound is zero. Sum over $0\le h<a$. A partner with $j$ rare leaves is counted $j$ times, and for $h\ge m$ the displayed summand vanishes. This proves (1). In particular the singleton sets pass the tests, since each width has a maximum table.

## 5. How one periodic word serves a width

We say that an infinite word *serves* width $a$ if, on its prefixes of length $n=ak$, matching orbits of rate at least $R_a-o(1)$ exist as $k\to\infty$. The group must be transitive on positions.

**Lemma 2.** Let a maximum table on $\Sigma$ have row count vectors $v_1,\ldots,v_{M_a}\in\mathbb Z^\Sigma$ and edge law $P$. Assume that the differences $v_i-v_j$ generate the full lattice of integer vectors of coordinate sum zero. Suppose also that either the table is closed under cyclic shifts of its columns, or the set of projected rows on each tape has trivial stabilizer under cyclic shifts. Every periodic word of law $P$ serves $a$.

**Proof.** Start with multiplicities summing to $k$ and differing by at most one. The resulting symbol counts and those of the literal prefix both differ from $akP$ by bounded amounts. Their difference belongs to a fixed finite subset of the lattice. Each possible discrepancy can thus be corrected by a bounded number of row replacements, using the lattice hypothesis. For large $k$ the resulting multiplicities $c_i=k/M_a+O(1)$ are all positive. Row permutations alone give

$$
             \log\frac{k!}{\prod_i c_i!}
                     =k\log M_a-O_{G,a}(\log k)
$$

by Stirling's formula. In the cyclically closed case allow independent cyclic shifts of each row as in [R, §28c]. Every resulting row is still decoded by either projection. In the other case add **one common cyclic shift of all rows**. Since every row occurs, the projected support identifies that shift on either tape. Undoing it recovers the original table of possible rows, again giving unique decoding. Both groups act transitively on the $ak$ positions. The corrected array and the literal prefix have identical symbol counts. A bijection of their coordinates conjugates the group onto the prescribed prefix. This proves the lemma.

### 5.1. Building the tables

We use only mandatory symbols. For each orientation word and color word with a strict minority of $i$ positions, use all $L^i$ assignments of the minority labels. Match them bijectively to any $L^i$ distinct words of labels on the majority positions. In a tie use any bijection of the two sets of label words. A homogeneous orientation word has one row for each color word. Each such construction is a maximum matching by §3. Taken over the whole table, each fixed orientation and color has $A_a$ slots, by color symmetry of the number of rows and exchange of orientations. Of these, $H=a d^{a-1}$ slots occur in homogeneous rows.

We will use three ways of obtaining the lattice in Lemma 2. Write $e_s$ for the unit vector of symbol $s$. Once all differences $e_s-e_t$ within each orientation are available, comparing two rows whose numbers of $A$ positions differ by one generates a difference across orientations, by subtracting within-orientation differences.

* **Width two.** In both mixed orientations let $b_A$ range over all labels and put $b_B=b_A+\mathbf 1_{\{c_A=c_B=1\}}$ modulo $L$. Regard these rows as edges between the $A$ and $B$ symbols. The bipartite graph is connected. For a fixed label the use of color 2 on either side connects all colors, and the color pair $(1,1)$ connects successive labels. Subtracting count vectors of incident edges along even paths gives the within-orientation differences. A homogeneous row and a mixed row link the orientations.
* **One minority position, $a\ge3$.** Take a minority position $i$ and its next two positions $j,k$ in cyclic order. Copy its label $u$ to all majority positions, except that position $j$ receives $u+\mathbf 1_{\{c_i=c_k=1\}}$ modulo $L$. Position $k$ still recovers $u$. For each majority orientation it suffices to use this rule at one $i$ with $c_i=1$, $c_k\in\{1,2\}$, $c_j$ arbitrary, and other colors fixed. Varying $c_j$ gives every color difference at a fixed label. Changing $c_k$ from 2 to 1 and subtracting its color difference gives each successive label difference at $j$. Compare with a homogeneous row to link orientations.
* **Ties, $a=2r\ge4$.** For one orientation word with $r$ positions of each kind, number them $A_1,\ldots,A_r$ and $B_1,\ldots,B_r$. Copy the $A$ labels to the corresponding $B$ positions, adding $\mathbf 1_{\{c_{A_1}=c_{B_2}=1\}}$ modulo $L$ at $B_1$. This is a bijection. Varying the color at $A_2$ or $B_1$ gives every color difference for that orientation. With $c_{A_1}=1$, change $c_{B_2}$ from 2 to 1. Holding the $A$ labels fixed gives successive differences of $B$ labels after correcting the color difference. Holding the $B$ labels fixed gives successive differences of $A$ labels by the inverse bijection. Rows with $r$ and $r-1$ positions of type $A$ link the orientations.

For $a\ge3$ we ensure the second stabilizer condition of Lemma 2 by giving the all-color-1 homogeneous row in each orientation a nonconstant, nondecreasing label word. Its cyclic list has exactly one strict descent, hence full period. On the tape where these symbols are leaves, this is the unique projected row consisting entirely of leaves of color 1. A shift preserving the support must fix it.

### 5.2. Width two and the uniform law

At width two prescribe a total of $X_b$ occurrences of each symbol $(\sigma,c,b)$ where $\sum_b X_b=A_2$ and $X_b\ge2d$. The mixed rows just constructed use $2d$ of each symbol. For each orientation and color there are $2d$ homogeneous slots and we need $h_b=X_b-2d$ copies of label $b$ there. If all $h_b$ are even, use as label at either position a function of the other color with fiber sizes $h_b/2$. The whole table is then closed under the swap. If some $h_b$ is odd, fill the slots in any way with these totals. On each tape the all-leaf rows are visible. Invariance under the swap would make the count of each particular leaf in these rows even, a contradiction. Thus Lemma 2 applies in either case.

For every width $a\ge2$ satisfying (5), the uniform law on $\Sigma$ can be used. At width two take $X_b=A_2/L$. For $a\ge3$ use the one-minority rule above wherever the minority has size one. In other mixed rows copy the minority labels along any surjection from majority positions onto minority positions, using a bijection for ties. Every position in a mixed orientation is now uniform in its labels for fixed colors, by enumeration of the minority words. In homogeneous rows distribute the $H$ slots of each orientation and color equally among the $L$ labels, possible by (5). Among the $H\ge a$ slots of color 1 take $a$ labels including two distinct ones and arrange them in nondecreasing order for the special row. Fill the remaining homogeneous slots according to the residual counts. This proves sufficiency of (5) with a literal periodic prefix.

## 6. One law for an admissible part

Fix a nonempty admissible $S$. For every mandatory symbol $(\sigma,c,b)$ prescribe the probability

$$
 P(\sigma,c,b)=\frac{z_b}{2dT},\qquad
 z_b=q+\mathbf 1_{\{b<p\}} .
$$

At width $a\in S$ each such symbol needs exactly $X_b=A_a z_b/T$ occurrences. These are integers. We have

$$
                 \frac{1}{2L}\le\frac{z_b}{T}\le\frac{2}{L+1}. \tag{7}
$$

Indeed $q\ge1$, $1\le p<L$, and $(q+1)/(qL+1)\le 2/(L+1)$. If $2\in S$, then $q\ge p$ gives $X_b\ge A_2/(L+1)=2d$, so §5.2 applies. For all other widths we construct tables for this same $P$ satisfying Lemma 2.

### 6.1. Odd widths

We give details of two rounding facts. A nonnegative real matrix with integer row and column sums can be rounded entrywise to floors or ceilings preserving all sums. The bipartite graph of nonintegral entries has no vertex of degree one. On a cycle alternately add and subtract the same amount up to the first integer reached. This reduces the number of nonintegral entries without moving any entry past an original integer bound. Iteration proves the assertion.

Suppose $N=L^i$, $m\ge i+1$, and in each of $m$ columns we prescribe counts of the $L$ labels, summing to $N$ in each column, with each count at most $3L^{i-1}$. We can construct $N$ **distinct** words with these counts when $L\ge 3^{i+1}$. To add a column, group the rows according to equal prefixes. For a group of size $k$ and column count $n_b$ round the matrix with entries $k n_b/N$ as above. The group splits into classes of size at most $\lceil3k/L\rceil$. After $j\le i$ columns the largest class has size at most $3^j L^{i-j}$ by induction using these integer bounds. The next column reduces the bound to one. The other columns may be filled freely.

For $i=1,L=8$ the conclusion still holds. The first two columns amount to a simple bipartite graph with given degrees on each side at most three and degree sum eight on each side. For $k$ left vertices the degree demand is at most $\min(3k,8)$. The available capacity $\sum_b\min(k,n_b)$ on the right is at least this large. Indeed it is minimized at the list $3,3,2,0,\ldots$ by successively moving a unit from a smaller positive degree to a larger one below three. These inequalities are the cut conditions for integral flow from the source through the left and right vertices to the sink, with prescribed degree capacities at the ends and unit capacities between sides. A flow of size eight gives the desired different pairs.

**Odd $a=2r+1\ge5$.** Put

$$
 B=\sum_{i=0}^{r}\binom ai L^i,\qquad
 U=\sum_{i=1}^{r}\binom{a-1}{i-1}L^{i-1},\qquad
 V=\sum_{i=2}^{r}\binom{a-1}{i}L^i.
$$

Then $A_a=HB$ and $B=1+L(U+a-1)+V$. Use all the minority assignments in §5.1 and the one-minority rule for every minority of size one. For a fixed orientation and color, the minority positions use $HU$ of each label, by specifying the counted position and the other minority positions. The majority positions opposite a singleton use $H(a-1)$ of each label. The remaining counts obey

$$
                H\le X_b-H(U+a-1)\le 3HV/L. \tag{8}
$$

To see this, write $J=U+a-1$. Then

$$
 V/L-J=-a+\sum_{i=2}^{r}
       \left(\binom{a-1}{i}-\binom{a-1}{i-1}\right)L^{i-1}
       \ge -a+2L\ge 2.
$$

All differences are positive, the first being $(a-1)(a-4)/2$. Now $B/(2L)-J\ge1$ and $2B/L-J\le3V/L$, giving (8) by (7).

Put $0,\ldots,0,1$ in the special homogeneous row for each orientation and fill the other homogeneous slots within the counts. This is possible by (8), since each orientation and color has just $H$ such slots. The remaining label counts for that orientation and color sum to $HV$. They must be distributed among columns of lengths $L^i$, $2\le i\le r$, one column for each majority position of that color in each fixed orientation and color word. For each column of length $N$ and residual count $y_b$, round the matrix of entries $Ny_b/(HV)$. By (8), the resulting counts are at most $3L^{i-1}$ on any label. Apply the distinct-word construction to all majority columns of each table. Its hypothesis follows from $L\ge2^a\ge 2^{2i+1}\ge3^{i+1}$ for $i\ge2$. We have a maximum table with the required totals, lattice and stabilizers.

**Width three.** Here $A_3=3d^2(1+3L)$. Each orientation and color has $3d^2$ homogeneous slots, $6d^2$ majority columns of length $L$, and $3d^2$ occurrences of every label in minority positions. In both orientations reserve the one-minority construction only with minority at position 0 of color 1, position 2 of color 1 or 2, and position 1 of any color. For majority color $c$ this reserves

$$
                         h_c=2+d\mathbf 1_{\{c=1\text{ or }2\}}
$$

columns, each using every label once. The residual count of each label satisfies

$$
                2\le X_b-3d^2-h_c\le 3(6d^2-h_c).
$$

For the lower bound use (7) and $3d^2/2-(d+2)\ge2$. For the upper bound use $X_b<18d^2$ by (7) and $3d^2\ge2(d+2)$. Put $0,0,1$ in the special homogeneous rows, then fill the remaining homogeneous positions within the counts. Distribute the residual counts by rounding proportionally among the $6d^2-h_c$ unreserved columns for that orientation and color. Each label occurs at most three times in a column. The distinct-word construction with $i=1$ applies because $L\ge8$. The reserved rows supply the lattice, proving the assertion also at width three.

### 6.2. Even widths at least four

First consider choosing $N\le L^m$ distinct label words of length $m$. Call labels $0,\ldots,p-1$ frequent, and the others rare. The weight of a word is its number of rare labels. The least possible total weight is

$$
                       E(m,N)=\sum_{h=0}^{m-1}(N-Q_m(h))_+ . \tag{9}
$$

Indeed the $N$ lightest words attain simultaneously the minimum number exceeding each threshold $h$. Let $F(m,N)$ be the maximum total weight. Every integer between $E(m,N)$ and $F(m,N)$ is attainable. Sort all words in order of weight. Adjacent weights differ by at most one, since each level occurs. Slide the window of $N$ selected indices from the beginning to the end, advancing the rightmost index one step first and then doing the same for each preceding index from right to left. Each individual move preserves distinct indices and increases total weight by at most one.

In any chosen table we may balance the counts of labels within either group in each column to differ by at most one. If two counts differ by at least two, some row using the more numerous label can change it to the less numerous one without duplicating a row. Otherwise the proposed changes would inject the more numerous rows into the less numerous ones. Each change decreases the sum of squares of counts, preserving the group of every entry. After balancing we may independently permute labels within groups in each column.

Fix $a=2r\ge4$. Use the tie construction of §5.1. In every strict majority of size $m>r$ take all assignments on the other side, and prepare a table of $N=L^{a-m}$ distinct length-$m$ words for the majority. For each majority orientation there are $d^a\binom am$ tables with that $m$. We handle the two orientations independently.

The minority and tie occurrences total $D$ per label of each color on the selected tape, by (4). This leaves $A_a-LD=D$ slots per color. Each rare label requires $Z$ more copies and each frequent label requires $(A_a/T)(q+1)-D$. They are nonnegative integers and sum over labels to $D$. The total required rare weight is $d(L-p)Z$. The sum of table minima is no greater, by (1) and (9). The sum of maxima is at least the target. Indeed a uniform random $N$-subset has expected weight $mN(L-p)/L$, giving total expectation $dD(L-p)/L$, and $Z/D=(q-p)/T\le1/L$.

For each orientation word, group the color words by simultaneous cyclic increment of all colors. Each orbit has exactly $d$ elements. In each orbit use the same set of label words of some total weight $v$ in all $d$ tables. Each majority position runs once through all colors, so each color receives exactly $v$ rare occurrences from this orbit. Dividing the bounds of the preceding paragraph by $d$, the sum of the integer intervals $[E(m,N),F(m,N)]$, one per orbit, contains $(L-p)Z$. Choose one integer from each interval with precisely that sum. This is possible because sums of integer intervals have no gaps.

Balance each selected table column within the two groups as above. For each color separately, go through all columns of that color, leaving homogeneous slots until the end. In each group distribute the extra copies above the common floor among consecutive labels in cyclic order, resuming where the preceding column left off. Independent permutations within each column suffice. The total for that group and color is divisible by the group size, so all labels of the group receive the same prescribed count.

Among the last $H$ homogeneous slots of color 1 there are at least two different labels. This is immediate if both groups occur. Otherwise the cyclic allocation visits at least two labels by (6), since these slots are columns of size one and $H\ge a$. Rearrange the homogeneous slots of color 1 so the special row has $a$ labels in nondecreasing order with at least two different values. No distinctness constraint is affected because each homogeneous table has one row. Do this for each orientation. The tie rows supply the lattice and the special rows give the stabilizer condition.

We have proved that each admissible part has a single rational law realizable on $\Sigma$ at all its widths by tables satisfying Lemma 2. A period is obtained by writing each symbol $z_b$ times. The period length is $2dT$. Any order works.

## 7. The minimum over all lengths

We use three statements proved in the appendix. For fixed $a$, write $n=am$ and let $s$ be the least prime factor of $m$.

* As $s\to\infty$,

$$
          \tau_n\le\max\{R_a,\min(C,(\log n)/s)\}+o(1). \tag{10}
$$

* Along $n=a\ell$ with $\ell$ prime tending to infinity, $\tau_n\to R_a$. The empirical edge law of every seed attaining rate at least $R_a-o(1)$ has distance tending to zero from $\mathcal E_a$.
* A periodic word uniform on $\Sigma$ attains rate at least $\min(C,(\log n)/b)-o(1)$ along any sequence with $b\mid n$ and $b\to\infty$.

**Lower bound.** Given a finite working list, fix any finite set of widths. For each large integer $x$ choose primes $\ell_a\sim x/a$ simultaneously for these widths, using the prime number theorem. On a subsequence the assignment of widths to seeds is constant. Pass to a further subsequence along which all selected prefix laws converge. Two prefixes of the same seed of lengths asymptotic to $x$ have laws differing by $o(1)$, since only $o(x)$ symbols need be added or removed. By the second statement, all widths assigned to a given seed therefore admit a **single common law** of maximum tables. This argument works for nonperiodic seeds as well.

If $t=\infty$, some prime $\lambda\mid L$ does not divide $d$. Take arbitrarily large odd $a$ coprime to $\lambda$. A prescribed leaf cannot have frequency $1/(2dL)$ at any such width since $\lambda\nmid A_a$. Yet all its possible frequencies converge uniformly to that number by §3. We may successively select arbitrarily many widths with pairwise disjoint finite sets of these frequencies. No finite list suffices.

For finite $t$, use the widths in $\mathcal B$, width 1, and one sufficiently large fixed width. At width 1 a maximum table uses $2d$ edges and hence at most $2d$ leaves altogether. Every width at least two uses all $2dL$ leaves. Also, none of the finitely many laws at widths in $\mathcal B$ has all the uniform leaf frequencies by (5). By convergence in §3, the large width can be chosen incompatible with every one of those laws. If $\mathcal B$ is empty, width 2 suffices for this role. Thus two seeds must be set aside. Among the other seeds, each nonempty part of $\mathcal B$ assigned to one seed is admissible by §4. This proves the required lower bound.

**Upper bound.** For finite $t$, take one periodic word per part of an optimal partition as in §6. Include a periodic word uniform on $\Sigma$ and another cycling through the $2d$ mandatory symbols of label zero. The latter symbols form a matching. Permuting all positions of this seed gives a matching orbit at every length and asymptotic rate $R_1$. Every fixed width $a\ge2$ outside $\mathcal B$ satisfies (5), including all $a>t$, and so is served by the uniform word. Consequently every fixed width is served by some word on the list.

To verify the required quantifier over lengths, choose a largest divisor $a\mid n$ with $a\le\sqrt{\log n}$ for large $n$. Every sequence of lengths tending to infinity has a subsequence on which $a$ tends to infinity or is constant. In the first case the uniform word gives $C-o(1)$ by the third statement. In the second case the least prime factor $s$ of $n/a$ tends to infinity, since otherwise $as$ would eventually be an eligible larger divisor on a subsequence. We can use either width $a$ or the uniform word with width $s$. The better attainable rate meets (10) up to $o(1)$. A positive gap along any subsequence is therefore impossible. This completes the proof of Theorem 1.

## 8. Reproducing the algorithm

The program [packages.py](packages.py) uses only the Python standard library. Run it from this directory with Python 3.9 or later, with assertions enabled.

~~~sh
python3 packages.py
python3 packages.py 6 96
python3 packages.py 2 128 2 4
python3 packages.py 2 256 3 4
~~~

With no arguments it runs arithmetic checks. Two arguments $d,L$ request the height, minimum and one optimal partition. Additional arguments specify a nonempty subset of the exceptional widths for a single test. The height routine repeatedly divides the current remainder of $L$ by its gcd with $d$. After $j$ steps each prime exponent is $\max(0,v_\ell(L)-jv_\ell(d))$. If the gcd becomes one before the remainder reaches one, the program returns `None` for infinity.

The partition recurrence is $\chi(\varnothing)=0$ and

$$
 \chi(B)=1+\min\{\chi(B\setminus S):
             \min B\in S\subseteq B,\ S\text{ admissible}\}.
$$

It considers the part containing the smallest outstanding width and stores solutions to subproblems. A successful test on $B$ itself gives one part. After failure of that test, two parts are already optimal if found. The search is finite and may be exponential in the number of exceptional widths.

For $d=2,L=128,S=\{2,4\}$, $q=p=4$ passes the first two tests, but width 4 requires 4096 rare occurrences with none available. For $d=2,L=256,S=\{3,4\}$, we get $T=3076$, $q=12$, $p=4$. The two sides of (1) are 12288 and 32256. This mixed part is admissible even though $257\nmid T$.

[formal/RareLevels.lean](formal/RareLevels.lean) checks the numerical content of (9) and the interval assertion with Lean 4.19.0 and its standard library.

~~~sh
lean formal/RareLevels.lean
~~~

In that file the level capacities are a general list of positive integers. Here they are $\binom mj p^{m-j}(L-p)^j$ for $0\le j\le m$. Theorems `minimum` and `quota` identify the minimum with the sum of shortfalls, and `interval` gives each integer up to the weight of a supplied feasible selection, in particular a maximum selection. The balancing arguments, group theory and Theorem 1 as a whole are proved on paper.

## Appendix. From fixed widths to transitive orbits

The argument below gives the particular consequences of [R, Theorem A and §§25–27] used in §7. We include the group reduction of [R, §§6–9] and give a direct factorial estimate for class G′. In addition to standard properties of alternating groups we use the primitive group bound [H, Corollary 1.3].

### A.1. A dichotomy for the position group

Fix $a$ and write $n=am$ as in §7, with $s\to\infty$. Let $H$ act transitively on the positions. A block is a nonempty set whose translates either coincide with it or miss it. Choose a block of largest size $b\le a$. Its translates partition the positions into cells of size $b$. Since $b\mid n$ and $b<s$ for large $n$, we have $b\mid a$. Let $J$ be the induced group on cells. We claim that at least one of the following holds.

1. The induced order satisfies

$$
                 \frac{\log |J|}{n}\le\frac{\log n}{bs}+o(1). \tag{A1}
$$

2. The positions split into classes, each of $Q\ge s$ rows of width $h\mid a$. In every class $H$ contains all even row permutations, fixing every position outside the class and preserving the column number inside each row for suitable column numberings.

To prove this, choose a smallest block of size $Q>1$ in the action of $J$, allowing all cells as a block. Its preimage has size $bQ>a$ by maximality of $b$. Since $bQ\mid n$, some prime from $m$ must divide $Q$, giving $Q\ge s$. There are $u=n/(bQ)$ translates. Let $K$ be the kernel of the action of $J$ on these $u$ blocks. The stabilizer of one block induces a primitive permutation group $P$ on its $Q$ cells. It is transitive there, and any further nontrivial block in this induced action would be a smaller block for $J$. The projections of $K$ on the blocks are conjugate normal subgroups of the respective induced groups.

If $K=1$, then $|J|\le u!$. If $P$ does not contain the alternating group $\operatorname{Alt}(Q)$, [H] gives a base of size at most $\max(\sqrt Q,25)$. A permutation is determined by its images on a base, so $|P|\le Q^{\max(\sqrt Q,25)}$. In either case (A1) follows, in the latter from

$$
 \frac{\log |J|}{n}\le
 \frac{\log u}{bQ}+\frac{\max(\sqrt Q,25)\log Q}{bQ}.
$$

Otherwise $K\ne1$ and each projection contains $\operatorname{Alt}(Q)$ for large $Q$. The commutator subgroup $K'$ projects onto $\operatorname{Alt}(Q)$ on every block. Hence $K'$ is a product of diagonal copies of this simple group on disjoint classes of blocks. Indeed, delete the last factor and use induction. The kernel in the last factor is normal in the simple group, hence either full or trivial. In the trivial case the last coordinate is a surjective image of the preceding product. Its factor images are commuting normal subgroups, so exactly one factor maps onto the nonabelian simple group, by an isomorphism. This proves the description. Equal kernels of the coordinate projections on $K'$ characterize membership in a common class. Thus $J$ permutes these classes and each has the same number $v$ of blocks.

If $v\ge s$, restriction of $K$ to one block per class is injective. An element trivial on those representatives has trivial commutators with $K'$ there, hence everywhere since those commutators lie in $K'$. The centralizer of $\operatorname{Alt}(Q)$ in $S_Q$ is trivial. Therefore

$$
 \frac{\log|J|}{n}
 \le \frac{\log u}{bQ}+\frac{\log Q}{bv}
 \le \frac{\log n}{bs}.
$$

If $v<s$, put $h=bv$. Since $v\mid n/b$ and $v<s$, we have $v\mid a/b$. Number the $Q$ cells of each block in a class consistently with the diagonal action. This is possible because every automorphism of $\operatorname{Alt}(Q)$ is induced by a permutation for $Q\ge7$. The cells with a common number within the class form one row of $h$ positions. Every even permutation of rows lifts to an element of $H$ preserving each cell outside this class setwise.

We verify that the lifts can be made to preserve column numbers. Choose a fixed odd prime $e>a$ and take $Q\ge2e+3$. Any $e$-cycle of rows has a lift supported on these rows. Lift its power with exponent inverse to $h!$ modulo $e$, then take the $h!$-th power of that lift. This fixes all other rows and all outside cells pointwise. Take such a lift $x$ sending row 0 to row 1, on a set $U$ of $e$ rows. For $j\notin U$ take another lift $y$ sending row 0 to row $j$ with the two row supports intersecting just at 0. If $\alpha,\beta$ are the respective bijections out of row 0, direct composition from right to left shows that $xyx^{-1}y^{-1}$ carries rows $0,1,j$ around the cycle in that order by

$$
                 \alpha,\qquad \beta\alpha^{-1},\qquad\beta^{-1}
$$

and fixes all other points. Give row 0 any numbering, row 1 the numbering transported by $\alpha$, and row $j$ that transported by $\beta$. For the remaining $j\in U\setminus\{0,1\}$ use one of the column-preserving three-cycles already obtained in place of $x$, with a fresh lift $y$ meeting its support only at 0. This preserves the established numbering on row 1. We have produced all column-preserving cycles $(0\,1\,j)$, which generate $\operatorname{Alt}(Q)$. This proves the dichotomy.

### A.2. The upper rate and rigidity

In the row case, $h$ is bounded and $Q\to\infty$, so a row repeats in each class of any array of edges. An odd row permutation has the same effect on the array as an even one by first swapping two identical rows. Thus the distinct rows in a class must form a matching. Otherwise exchanging two different rows with a common projection violates injectivity. There are at most $2^{|E|^h}M_h^Q$ arrays per class, by choosing a support and then rows on it. The orbit rate is at most $R_h+o(1)\le R_a+o(1)$.

In case (A1), choose a tape with at most $n/2$ leaves altogether. For a fixed induced permutation of cells, the number of possible projected arrays is at most the product of the within-cell multinomial coefficients on this tape. Injectivity bounds the number of messages by the same product. For $b=1$ the product is one. Suppose $b\ge2$ and let $f$ be the piecewise linear interpolation of $\log(j!)$ for nonnegative integers $j$. In a cell with $i$ leaves the logarithm of the coefficient is at most

$$
       V(i)=\log(b!)-dL f(i/(dL))-d f((b-i)/d)
$$

by convexity of $f$ for the leaf and center counts separately. The function $V$ is concave and nondecreasing up to $b/2$, since $i/(dL)\le(b-i)/d$ there. The mean is at most $V(b/2)$.

For integer $i$, let $B_k(i)=i!2^{-k f(i/k)}$, the largest multinomial coefficient on $k$ letters, achieved by balanced counts. For $i\ge1$ it is at most $k^{i-1}$ since the final letter follows from the counts. Also $B_{dL}(i)\le d^i B_L(i)$ by forgetting colors. Thus for $1\le i<b$,

$$
                2^{V(i)}=\binom bi B_{dL}(i)B_d(b-i)
                    \le d^{b-1}\binom bi B_L(i).
$$

We claim

$$
                     2^{V(b/2)}\le M_b^{(b-1)/b}. \tag{A2}
$$

Write $j=\lfloor b/2\rfloor$ and $Q_i=L^i/B_L(i)$. Then $Q_1=L$ and $Q_{i+1}/Q_i=L\lceil(i+1)/L\rceil/(i+1)\ge1$. If $b=2j+1$, take the geometric mean at $j,j+1$. This interpolation is exact for the left side since the breakpoints of $V$ are integers. Using $M_b\ge 2d^b\binom bj L^j$, it suffices that

$$
 \sqrt{Q_j Q_{j+1}}\ge
      \left(\frac{\binom bj}{2^{b-1}}\right)^{1/b} L^{1-1/(2b)} .
$$

The left side is at least $L$ and $\binom bj\le 2^{b-1}$. For $b=2j$ use $M_b\ge d^b\binom bj L^j$. It suffices that $Q_j\ge\binom bj^{1/b}\sqrt L$. This holds for $j=1$ by $L\ge2$, and for $L\ge3,j\ge2$ by $Q_j\ge L^2/2\ge 2\sqrt L$. When $L=2$ and $j\ge5$, use $Q_5=16/5>2\sqrt2$. For $L=2$ and $j=2,3,4$, the upper bounds on $2^{V(b/2)}/d^{b-1}$ are respectively $12,60,420$, and the exact values of $M_b/d^b$ are $42,306,2274$. Direct substitution gives (A2).

Hence in case (A1) the rate is at most

$$
              \frac{\log n}{bs}+\left(1-\frac1b\right)R_b+o(1)
               \le \max\{(\log n)/s,R_a\}+o(1).
$$

The unrestricted bound $C$ now gives (10).

Take $m=\ell$ prime tending to infinity. A cyclically invariant maximum table exists at every fixed width. Use the construction of §5.1, taking zero labels in homogeneous rows and copying each minority label to one or more majority positions by a surjection, choosing $A$ as minority in ties. The surjections can be chosen equivariantly. On an orientation word representative, its rotation stabilizer acts freely on positions. Map the majority orbits onto the minority orbits surjectively and use an equivariant bijection from each source orbit to its assigned orbit. Transport to all rotations. This is well-defined and preserves distinctness. At width 1 take the mandatory matching of label zero. Almost equal multiplicities of all rows, row permutations and independent rotations now give a matching orbit of rate $R_a-o(1)$. Here we can choose the seed afresh, so there is no lattice requirement.

Case (A1) incurs a rate loss at least $R_a/a-o(1)$ because $(\log n)/\ell\to0$. In the row case the strict inequality for proper divisors in §3 forces $h=a$ for any orbit attaining $R_a-o(1)$. Then $Q\mid\ell$ and $Q\ge\ell$, so there is one class of $\ell$ rows. On the fixed alphabet $E^a$ the number of histograms is at most $(\ell+1)^{|E|^a}$. A histogram of empirical law $\pi$ gives at most $2^{\ell H(\pi)}$ arrays. Some histogram in the orbit must have entropy $\log M_a-o(1)$. Its support is a matching of size at most $M_a$. By compactness on the finitely many supports and the uniqueness of the entropy maximizer, the law approaches the set of uniform laws on maximum tables. All arrays have the same total edge counts as the seed. Averaging over the $a$ columns proves the claimed approach to $\mathcal E_a$.

### A.3. The uniform seed at growing widths

Let $n=bk$ with $b\to\infty$ and take the literal prefix of the periodic word uniform on $\Sigma$. Distribute its symbol counts among $k$ rows of length $b$, first assigning each row the floor of each total divided by $k$. Distribute the remainders cyclically over rows in one continuous order across symbols. Each row receives an equal number of extra symbols, at most one of any kind. There are at most $J=2^{|\Sigma|}$ distinct count vectors and every row law tends uniformly to the uniform law on $\Sigma$. Its two marginal entropies are $C$. By Stirling's formula the smallest size $U$ of a projected type class, over all row types and both tapes, satisfies $\log U=b(C-o(1))$.

Choose $P=\lfloor U/(8bJ)\rfloor$ ordered representatives of each row type, requiring both projections to have full cyclic period and all translates to be pairwise distinct on each tape. A random arrangement is uniform on each projected type class by symmetry. At a greedy step the probability of hitting a previously used projection on either tape is at most $2JbP/U\le1/4$, since the used sets are closed under shifts. For a projected law $\pi$, a proper period $e\mid b$ gives at most $2^{eH(\pi)}$ words, determined by a length-$e$ word with the same law. Since $e\le b/2$, summing over periods and dividing by the type class size $2^{bH(\pi)-O_G(\log b)}$ gives probability $o(1)$. A candidate is always available for large $b$.

Balance the rows of each type among its representatives. The maximum multiplicity is at most $\lceil k/P\rceil$. Row permutations and independent shifts give a position-transitive matching orbit, and the counts permit conjugation onto the literal prefix. Row permutations alone yield size at least $k!/\lceil k/P\rceil^k$. Since $\log(k!)/k\ge\log k-O(1)$ and $\log k=\log n-\log b$, the rate is at least $\min(C,(\log n)/b)-o(1)$, as required.

## References and source locations

* **[AC]** R. Ahlswede and N. Cai, [Information and Control: Matching Channels](https://doi.org/10.1109/18.661504), IEEE Transactions on Information Theory 44 (1998), 542–563. See [p. 551](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/133.pdf#page=10), Example 2 and §VIII.A, Problem 2.
* **[H]** Z. Halasi, M. W. Liebeck and A. Maróti, [Base sizes of primitive groups: bounds with explicit constants](https://arxiv.org/abs/1802.06972), Corollary 1.3.
* **[R]** K. Romashov research project, [A divisor law for transitive matching codes](https://github.com/rkvrkvrkv/a397519-binary-knight/blob/5269f216eb78d8d9b0e76468235b6ceac20ae0ae/orbits/Orbit-Divisor-Law.tex), research draft of 14 December 2026, `Orbit-Divisor-Law.tex`, Git blob `78a2c65f75ab7237df9b9312de0700b62a885c9c`. Theorem A gives the divisor law. The position-group dichotomy is in §6, with the lift and the row-count bound (7) in §7. The proof of Theorem F in §§25–26 gives the growing-width construction (lines 771–785). The rigidity statement and its proof follow Theorem G in §27 (lines 795–797). Theorem G′ is in §28a (lines 845–849) with proof through §28c. The fixed-width count correction for cyclically invariant tables is in §28c. The question about the minimum is the fourth item under the deterministic open directions in §57 (line 2459).
