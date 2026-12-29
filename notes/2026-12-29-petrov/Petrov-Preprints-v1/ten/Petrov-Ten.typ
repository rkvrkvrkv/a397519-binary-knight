#import "base.typ": *
#show: doc => init(doc,ru:false)
#set document(title:"A smallest-order biregular bipartite multigraph without a cyclic interval edge coloring",author:"Kirill Romashov and ChatGPT")
#topic[01  /  THE OBSTRUCTION]
= A smallest-order biregular bipartite multigraph without a cyclic interval edge coloring

#boxnote[*Theorem.* Ten is the minimum number of vertices of a positive-degree biregular bipartite multigraph admitting no cyclic interval edge coloring with any number of colors. The proof uses two finite checks with integer arithmetic. Pages 7–9 give an infinite family with an exact threshold.]

Represent the vertices in one part by rows, the other part by letters. A row is the multiset of the opposite endpoints of its edges. A cyclic interval coloring puts its letters in consecutive positions on $ZZ \/ T ZZ$ in an arbitrary order. Every letter must occur exactly once in each position of its own arc and nowhere else. Multiplicities are fixed.

== The example

#table(columns:(1.35fr,1fr,1fr,1fr,1fr),
 [Number of rows],[$A$],[$B$],[$C$],[Row sum],
 [2],[33],[0],[0],[33],
 [1],[7],[5],[21],[33],
 [2],[1],[32],[0],[33],
 [2],[1],[4],[28],[33],
 [Total],[77],[77],[77],[231])

The graph is connected, since every row meets $A$ and one row meets all three letters. A putative coloring has $T>=77$. Deleting globally unused positions preserves every arc, so it suffices to check $77<=T<=231$.

== A necessary covering equation

Put $h=T-77$. Add one arc of length $h$ for each missing part of the letters $A,B,C$. The seven row arcs and these three missing arcs cover every position exactly three times. Represent a position by a half-open unit interval. At each endpoint the numbers of starts and ends agree. Pair ends and starts there in any bijection. This gives closed walks of arcs, each starting where its predecessor ends. Their winding numbers add to three.

For $h>0$, start the first walk at the missing arc of $A$ and rotate its start to zero. Write the walks one after another. Only the positions of the other two named missing arcs in this list matter until we assign rows. There are $9 dot 8=72$ possible words. Split each word whenever its cumulative length reaches $T$ or $2T$ exactly. These cuts include every boundary between walks. A cut inside a walk only divides it into two closed walks starting at the same point. Enumerate all $T$ rotations for each piece after the first. Thus this procedure misses no arrangement, including coincident starts.

When $h=0$ the seven arcs of length 33 form one walk since $77/gcd(77,33)=7$. Their starts are $0,11,...,66$ up to rotation.

#pagebreak()
#topic[02  /  THE FINITE CERTIFICATE]
= Why no order of the letters works

For each placement of starts from page 1 let $X_i$ denote the seven 33-slot arcs and $I_A,I_B,I_C$ the complements of the three named missing arcs. Assign the two pure rows to distinct arcs $X_u,X_v$ contained in $I_A$. Require them to be disjoint. The slots still available for the five mixed rows are
$ U_A=I_A ∖ (X_u union X_v), quad U_B=I_B, quad U_C=I_C. $

For each assignment of the five remaining row types to these five arcs, let $m_(i,j)$ be its prescribed multiplicity of letter $j$ in row $i$. For every subset $S$ of the five rows,
$ sum_(i in S) m_(i,j) <= abs(U_j ∩ (union_(i in S) X_i)) quad (j in {A,B,C}). $
Indeed each occurrence on the left needs a distinct slot on the right. Only necessity is used. Even if each letter separately passed this test, it would still be necessary to coordinate their assignments.

#table(columns:(3.9fr,1.1fr),
 [Enumeration step],[Count],
 [Different triples of sorted row starts and the two free gap starts],[17,737],
 [Choices after placing the two pure rows],[32,393],
 [Choices with enough candidate arcs for each mixed type and no unfillable arc],[958],
 [Complete row assignments passing all singleton inequalities],[4,712],
 [Assignments passing every subset inequality],[0])

The step from 958 to 4,712 expands a placement into all possible assignments of its remaining row types. For a fixed letter there are only 31 nonempty subsets to test. No assignment survives. The entire exclusion is verified by #raw("python3 ten.py") from the Proof folder, with no external packages. The final output is #raw("TOTAL 17737 32393 958 4712 0").

== Independent check by start counts

A second enumeration fixes the start of $I_A$ and tries both other starts. Write $w_t$ for the number of active letters at $t$, and $s_t$ for the number of rows starting there. Then
$ s_t - s_(t-33) = w_t - w_(t-1). $
On each orbit of addition by 33 this fixes the solution up to a constant. Check consistency and set each orbit minimum to zero. Distribute the remaining starts as whole orbit increments, with total start count seven. This generates every possible row multiset. At $T=77$ there are eleven translates of one arrangement. Count these once, as on page 1. The two programs agree on the number of placements at each of the 155 lengths and reject every assignment. The primary Python proof is independent of this second calculation.

#tiny[An ordinary interval edge coloring would also give a cyclic one by reading its positions on a sufficiently large circle. The example therefore excludes ordinary interval edge colorings as well.]

#pagebreak()
#topic[03  /  THE LOWER BOUND ON ORDER]
= Why nine vertices cannot suffice

Let the part sizes be $m<=n$ with $m+n<=9$. Regard the $m$ vertices as letters. With one letter concatenate the rows. For $m=n$ a regular bipartite graph decomposes into perfect matchings. If $n=m+1$, write the degrees as $m k,n k$. Add $k$ copies of a dummy letter to each row. Decompose the regular graph into $n k$ perfect matchings. Group them by the row receiving the dummy. Deleting the dummy leaves each row a single missing block on the circle. The remaining cases are $m=2$, and the two sizes $3 times 5$, $3 times 6$.

== Two letters

For completeness the following is the full recipe behind the second finite check. Its cut lists and vertex enumeration are supplied in #raw("Proof/hallcert.py"). Sort the counts of letter $A$ as $a_0<=dots.c<=a_(n-1)$, with common row length $d$. Use the following cyclic orders and triples $(L,p,R)$.

#table(columns:(auto,1.3fr,3fr),
 [$n$],[Triples],[Orders, paired from left to right],
 [3],[000],[012],
 [4],[000],[0123],
 [5],[121 #h(10pt) 131],[03214 #h(10pt) 23041],
 [6],[000],[024135],
 [7],[121 #h(7pt) 151 #h(7pt) 122 #h(7pt) 251],[3412506 #h(5pt) 5416032 #h(5pt) 4501362 #h(5pt) 6530421])

Take a left node for the $A$ supply of each row and a right node for its $B$ demand. Between consecutive rows allow both orientations of an $A$–$B$ pair. Remove the boundaries internal to either list of positions $[0,L)$ and $[p,p+R)$. Across these two lists allow every extra pair from an $A$ in the first to a $B$ in the second.

An integral transport gives a coloring. Put each ordinary pair in one shared slot at its boundary. Place the two halves of each extra pair as single slots inside the respective rows. In cyclic order each row consists of its incoming overlap, singles, then outgoing overlap, with empty pieces allowed. The removed boundaries make the singles of each kind contiguous. The two letters therefore occupy arcs and each row has the right counts.

With counts in the chosen order, Hall requires $sum_(i in S)a_i + sum_(i in N(S))a_i<=d abs(N(S))$ for each source subset $S$. Cloning the nodes by the integer margins gives integrality. Normalize $d=1$ for testing inequalities. The certificate for each template consists of at most three cuts. Test all Hall inequalities at every vertex of the sorted balanced polytope with these extra cuts. To test coverage, reverse one cut from every template. No simultaneous strict violation is possible. In each weakly reversed polytope either there are no vertices or one chosen cut is tight at all vertices. The program checks the vertices by exact arithmetic, using the balance equation and independent active inequalities.

#pagebreak()
#topic[04  /  THE LOWER BOUND ON ORDER]
= Three letters and five rows

Write $M_i$ for each row vector. The row sums are $3k$ and the three column sums $5k$. We construct a coloring with five windows of length $k$, using rows $i,i+1,i+2$ throughout window $i$ (indices modulo five). Write $bold(1)$ for the all-ones vector.

== Choosing the cyclic order

Forbid adjacency of two rows when in some column they sum to more than $4k$. Each column forbids at most one pair. Two disjoint pairs would exceed its total, and two intersecting pairs would require more than $3k$ in the common row. A forbidden pair uses more than $k$ of the responsible column in each of its rows. Thus the forbidden graph has maximum degree two. Three forbidden pairs on at most four rows would require more than $12k$ in these rows. The graph therefore embeds in a two-edge path and a separate edge. For forbidden edges $12,23,45$ take the order $1,3,4,2,5$.

Let $P$ be the periodic partial sums of $M_i-k bold(1)$ in this order, starting at zero. Each coordinate has range at most $2k$. Indeed the increase across one row is at most $2k$, across two at most $2k$ by the choice of order, and across three or more at most $5k-3k$.

Choose times $s,t,u$ of the three coordinate maxima, in cyclic order. Rotate the names so that the distance from $s$ to $t$ is at most one, possible because the three distances sum to five. Calling their respective coordinates $A,B,C$, the sum of maxima is
$ P_s(A)+P_t(B)+P_u(C)=-(P_t-P_s)(A)+(P_u-P_t)(C)<= k+2k. $
For minima take the second distance at most one, obtaining a lower bound $-3k$. Hence the three integer intervals $[-k-min P(j), k-max P(j)]$ admit a choice with sum zero. Translate $P$ by this choice to obtain $Q_i$ with $abs(Q_i(j))<=k$ and $Q_i-Q_(i-1)=M_i-k bold(1)$.

== Filling the windows

In window $i$ write the vectors of the three rows as $X_i,Y_i,Z_i$. Start with $X_i=Q_i^+$ and $Z_(i-1)=Q_i^-$, the positive and negative parts. Their coordinate sums agree and are at most $k$ since there are three coordinates summing to zero. We have $X_i+Z_i<=k bold(1)$ by the individual bounds and $Q_i-Q_(i+1)=k bold(1)-M_(i+1)$.

In turn add the same nonnegative integer vector to $X_i,Z_(i-1)$ to bring their sums to $k$. If the deficit is $u$, the slack vectors $k bold(1)-X-Z$ in the two windows each sum to at least $k+u$ with entries at most $k$. Their coordinatewise minimum has sum at least $u$, since two of the three minima come from one vector. Thus each addition is possible. Set $Y_i=k bold(1)-X_i-Z_i$. Then $X_i+Y_(i-1)+Z_(i-2)=M_i$. Each window has all margins $k$ and splits into $k$ perfect matchings. $square$

#pagebreak()
#topic[05  /  THE LOWER BOUND ON ORDER]
= Three letters and six rows

Here row sums are $k$ and column sums are $2k$. We show $T=2k$ is possible. Normalize the matrix to row sums one and column sums two. Choose a zero-one layer with these margins supported on its positive entries, using integrality of bipartite flow. Subtract the largest possible integer multiple of this layer from the unnormalized matrix. Repeat. After each nonfinal step the normalized residual lies in a proper face of the previous transportation polytope, because a previously positive entry has become zero. The initial dimension is at most $(6-1)(3-1)=10$. There are at most eleven distinct layers, and $k$ layers counting repetitions.

== Two unused matchings

Each layer pairs the six rows by letter, giving a perfect matching. At least four of the fifteen matchings are absent. A pairwise intersecting family has size at most three. Indeed, two different intersecting matchings share one edge. On the other four vertices each edge of one meets both edges of the other. Any third matching sharing an edge with each must therefore contain their common edge. Just three matchings contain a given edge.

Take two edge-disjoint absent matchings $R,S$. Their union is a six-cycle with bipartition $U,V$. The remaining edges of $K_(U,V)$ form a perfect matching $P$. For every used layer we can split the rows into two triples, separating all pairs of $P$ and all pairs of the layer, with the split different from $U,V$. Indeed the union of the two matchings is bipartite. If its bipartition is unique up to reversal, the union is a six-cycle. A connected union with bipartition $U,V$ would force the layer to be $R$ or $S$, both absent.

== Ordering the layers

Choose one endpoint of each pair of $P$ for the first triple, recording a bit for whether the chosen endpoint lies in $U$. Up to complement, the three allowed splits have representatives $100,110,010$. Group all layers in that order. In the first $k$ slots put the selected triple of each layer and in the next $k$ its complementary triple, in the same layer order. Each triple uses every letter exactly once. For each bit there is at most one change in the first half, and the second half is the complement of the first. Thus each row occurs in a cyclic interval of length $k$. The margins are those of the original matrix.

This completes the proof of the minimum order, irrespective of how large the multiplicities are. $square$

#tiny[The lower bound on order uses no classification at order ten. No minimum number of edges at order ten is asserted.]

#pagebreak()
#topic[06  /  THE BALL-SWAP QUESTION]
= The same obstruction with actual swaps

The ten-vertex graph has seven owners and three letters, with degrees 33 and 77. To obtain the exact dimensions, take eleven disjoint copies. The resulting 77 owners each hold 33 balls, and each of the 33 colors occurs 77 times. A coloring would restrict to a coloring of any component with the same circumference, which is impossible.

#boxnote[*A swap certificate.* This deal admits 1,221 disjoint swaps of differently colored balls between different owners. The remaining 99 balls stay fixed. Each owner ends with one ball of each color.]

In one component split each owner into three vertices of degree eleven and each letter into seven vertices of degree eleven. The resulting regular bipartite graph decomposes into eleven perfect matchings. After recombination each layer has three balls per owner and seven per color. Label the layers by the eleven components to which the balls will be sent. Use the same decomposition in each copy.

In one layer split the seven occurrences of each color into two triples and a leftover single. Merge the three singles into one vertex. This gives a 3-regular bipartite multigraph on seven vertices per side. Decompose it into three perfect matchings. Label a matching by the original color of its edge at the merged vertex. This label is the color to receive from the designated component. Each owner has one request per label. For colors $i,j$ within a component the number of balls of color $i$ to be given for $j$ is two, plus one if $i=j$.

Between different components pair each list with the reverse list, which has the same size. Within a component leave the three diagonal lists fixed. Pair each off-diagonal list of size two with its reverse, avoiding equal owners. Each owner occurs at most once in each list, so one of the two bijections works. This gives $55 dot 21+11 dot 6=1221$ swaps and $11 dot 9=99$ fixed balls. The file #raw("Proof/swaps77.py") generates all swaps and checks every final position.

== Context

T. Jensen and B. Toft, _Graph Coloring Problems_ (1995), §1.1 and #link("https://doi.org/10.1002/9781118032497.ch12")[Question 12.23], allow multiple edges by their general convention. A related earlier obstruction is the non-biregular family in Asratian, Casselgren and Petrosyan, #link("https://arxiv.org/abs/1606.09389")[Proposition 5.2]. The present examples preserve the original multiplicities.

The general disjoint-swap conjecture in Bogdanov, Petrov, Sadovnichiy and Ushakov, #link("https://arxiv.org/abs/2603.18253v2")[Conjecture 1], remains separate. These results concern multigraphs and make no claim for simple graphs.

#tiny[Kirill Romashov initiated the investigation and set the questions. ChatGPT developed the proofs, generated the search code and checked the certificates. This is a working note pending outside review. No priority claim is made.]
#pagebreak()
#topic[07  /  THE INFINITE FAMILY]
= An exact transition on ten vertices

#boxnote[*Theorem.* Let $a,k$ be positive integers with $k>=6a$. The following connected graph has a cyclic interval edge coloring for some $T$ if and only if $k<=10a$. Page 1 is the case $a=1$, $k=11$.]

#table(columns:(1.5fr,1fr,1fr,1fr),
 [Number of rows],[$A$],[$B$],[$C$],
 [2],[$3k$],[0],[0],
 [1],[$k-4a$],[$k-6a$],[$k+10a$],
 [2],[$a$],[$3k-a$],[0],
 [2],[$a$],[$4a$],[$3k-5a$])

All row sums are $3k$ and all column sums $7k$. Every row meets $A$, and the last row meets all three letters. At $a=1$ the result supplies an obstruction at every $k>=11$. The ratio of the two degrees remains fixed throughout this family.

== The positive side

Page 9 gives two explicit constructions for the full range $6a<=k<=10a$. The files #raw("Proof/bound6.txt") through #raw("Proof/bound10.txt") also provide individual examples with $a=1$ and respective palette lengths $43,50,61,68,75$. These lengths need not coincide with those of the uniform constructions.

== A finite set of shapes for every larger parameter

Normalize all lengths by multiplying by $2/k$. Put $t=a/k$, $H=2(T-7k)/k$. Every row has length 6, every missing arc has length $H$, and the circumference is $14+H$. The parameter ranges are $0<t<1/10$ and $0<=H<=28$, since the original graph has $21k$ edges. Fractional lengths are permitted in this exclusion test. The five mixed row demands now have the three forms
$ (2-8t,2-12t,2+20t), quad (2t,6-2t,0), quad (2t,8t,6-10t). $

Use the same 72 words as on page 1. In a single walk the circular order of endpoints is unchanged until a consecutive subword closes. The winding of that subword or its complement must be one for $H>0$. Hence $6l+j H=14+H$, with $0<=l<=7$ and $0<=j<=3$. There are no solutions with $j=1$. Including the endpoints gives the complete grid
$ 0,1,2,4,7,8,10,14,16,22,28. $
The ten closed segments for each word give 720 tests. All arc intersection and union lengths are affine on each segment.
#pagebreak()
#topic[08  /  THE INFINITE FAMILY]
= Rotations and the exact feasibility test

For a fixed positive grid value split the word at complete turns as on page 1. Whenever there is more than one walk, let $d=gcd(6,H,14+H)$. Every endpoint before a relative rotation lies on the grid of step $d$. For two walks, subdivide their relative displacement into intervals of this step. For three walks, divide the two displacement coordinates into squares of side $d$ and split each square along its increasing diagonal. An endpoint comparison can change only when one displacement or their difference is a multiple of $d$. This accounts for 2,018 segments with two walks and 972 triangles with three. At $H=0$ the single walk of the seven rows suffices. The construction permits extra degeneracies, which is safe for an exclusion.

== Testing one segment or triangle

Fix the two pure rows. As on page 2, remove their arcs from the available $A$ positions. The remaining free length is at least two, with equality required. This is an affine function, so equality restricts the simplex to the face spanned by vertices achieving equality. Discard the simplex if that face is empty.

Assign the mixed types to the other rows in all possible ways. For each of the 31 subsets and each of the three letters, compute the available length at each vertex by integer bit sets. Write $w_i$ for the barycentric coordinates on the remaining face. Subtract the constant term of the demand from the available length at vertex $i$ to get $p_i$. If the coefficient of $t$ in the demand is $b$, the required inequality is
$ sum_i w_i p_i >= b t. $
All of these conditions are linear. The cases $b>0$ give upper bounds on $t$ and $b<0$ give lower bounds. Include the bounds zero and $1/10$ and first test the closed system. Compare each lower bound with every upper bound and intersect these half-spaces with the face. The strict bounds can be met exactly when each upper bound is positive somewhere on this polytope and each lower bound is less than $1/10$ somewhere. Averaging the corresponding witnesses gives a simultaneous choice.

#boxnote[*Result.* No assignment survives. The checker #raw("Proof/strict.py") uses homogeneous integer coordinates for clipping. After elementary rejections 196 linear systems reach the final step. The checker #raw("Proof/strictcheck.py") independently enumerates the vertices of each closed system in the original variables, including $t$. Both calculations exclude all $0<t<1/10$.]

The all-scale statement is a finite computer-assisted proof with explicit enumeration and integer comparisons. No solver is required. The simpler 17,737-placement check for $k=11$ remains independent of this parameter reduction.

#pagebreak()
#topic[09  /  THE INFINITE FAMILY]
= Explicit colorings throughout the positive range

Use the row numbers 1 to 7 in the order of the matrix on page 7, repeating rows as indicated. A triple gives the row receiving $A,B,C$, respectively. A dash omits that letter. Thus #raw("5-7") assigns $A$ to row 5 and $C$ to row 7. Repeat each triple for the indicated number of consecutive slots. Omit a block of length zero.

#table(columns:(1fr,1.25fr,1fr,1.25fr),inset:(y:5pt,x:6pt),
 table.cell(colspan:2)[$6a<=k<=7a$],table.cell(colspan:2)[$7a<=k<=10a$],
 [*Triple*],[*Length*],[*Triple*],[*Length*],
 [#raw("5-7")],[$a$],[#raw("1-7")],[$k-3a$],
 [#raw("75-")],[$a$],[#raw("173")],[$10a-k$],
 [#raw("157")],[$k-2a$],[#raw("137")],[$k-7a$],
 [#raw("153")],[$k+a$],[#raw("143")],[$2k$],
 [#raw("143")],[$k+a$],[#raw("43-")],[$a$],
 [#raw("463")],[$7a-k$],[#raw("34-")],[$k-4a$],
 [#raw("436")],[$k-6a$],[#raw("24-")],[$3a$],
 [#raw("643")],[$a$],[#raw("25-")],[$k-3a$],
 [#raw("346")],[$k-4a$],[#raw("256")],[$2k$],
 [#raw("246")],[$k+a$],[#raw("576")],[$a$],
 [#raw("276")],[$4a$],[#raw("657")],[$a$],
 [#raw("267")],[$k-3a$],[#raw("756")],[$a$],
 [#raw("257")],[$k-2a$],[#raw("-76")],[$k-7a$],
 [#raw("-57")],[$a$],[#raw("-67")],[$4a$],
 [],[],[#raw("--7")],[$k$],
 [*Total*],[$7k+a$],[*Total*],[$9k-3a$])

Each triple has distinct nonblank entries. Reading down either list cyclically, every row number is present in exactly one run. Each of the three positions is nonblank in exactly one run. This remains true when zero-length blocks are deleted, since all the required row and column sums are positive.

For example, row 3 in the right list receives $A$ for $k-4a$ slots, $B$ for $(k-7a)+a$ slots, and $C$ for $(10a-k)+2k$ slots. Summing for the other six rows gives the remaining entries on page 7. All lengths are nonnegative on the indicated ranges. This proves existence for every integer pair with $6a<=k<=10a$. $square$

#tiny[The optional checker #raw("Proof/constructive.py") verifies the two endpoint rays for each table. Every multiplicity and length is linear in $(k,a)$, and the activity runs are checked on the fixed lists before deletion of empty blocks.]
