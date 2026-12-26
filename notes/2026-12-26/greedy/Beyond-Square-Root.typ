#let ink = rgb("#102c43")
#let accent = rgb("#006759")
#let blue = rgb("#375880")
#let sub = rgb("#425969")
#let faint = rgb("#e9f5f1")
#let rule = rgb("#c9dcdd")
#let small(body) = text(size:9.6pt,fill:sub,body)
#let tag(body) = text(size:9pt,weight:"bold",fill:accent,tracking:0.65pt,body)
#set page(paper:"a4",margin:(x:20mm,top:21mm,bottom:22mm),
  header: [#tag[BINARY KNIGHT    /    A397519] #h(1fr) #small[Working paper  ·  26 December 2026]
    #v(-5pt)#line(length:100%,stroke:0.6pt+rule)],
  footer: [#line(length:100%,stroke:0.6pt+rule)
    #v(-5pt)#small[Kirill Romashov research project   /   For independent review] #h(1fr) #context tag[#counter(page).display("01")]])
#set text(font:"IBM Plex Sans",size:11.6pt,lang:"en",fill:ink)
#set par(justify:false,leading:.69em,spacing:.87em)
#show math.equation.where(block:true): set block(above:6pt,below:7pt)
#show link: it => text(fill:accent,underline(offset:2pt,stroke:0.4pt,it))
#let title(s) = block(above:0pt,below:11pt)[#text(size:23pt,weight:"bold",tracking:-0.35pt,s)]
#let sec(s) = block(above:12pt,below:5pt,sticky:true)[#text(size:13.6pt,weight:"bold",fill:accent,s)]
#let boxnote(s) = block(fill:faint,radius:4pt,inset:11pt,width:100%,above:10pt,below:10pt,breakable:false)[#s]
#let note(s) = block(above:9pt,below:1pt)[#line(length:100%,stroke:.5pt+rule)#v(1pt)#small(s)]
#let src = "https://github.com/rkvrkvrkv/a397519-binary-knight"
#let files = src + "/tree/main/notes/2026-12-26"
#let oeis = "https://oeis.org/A397519"
#let project = "https://romashov-math.ruezhik.chatgpt.site"

#set document(title:"Beyond the square-root scale for the binary knight",author:"Kirill Romashov research project",date:datetime(year:2026,month:12,day:26))
#tag[COMBINATORICS    /    RESEARCH SUMMARY AND PROOF GUIDE]
#v(6pt)
#title[Beyond the square-root scale \ for the binary knight]
*Kirill Romashov research project* #h(1fr) #small[Version 1  ·  Unrefereed]

Write the shortest binary expansions right-aligned, one integer per row. Mark their zeros. At every step choose the least unused nonnegative integer for which no two marks are a knight’s move apart. This is Scott R. Shannon’s #link(oeis)[A397519], beginning with $0,1,2,3,6,4,7,15,5,8$. The question of whether every integer occurs remains open.

Write $R_N$ for the first $N$ values, $R$ for their union, and $D(X)=|R ∩ [0,X)|$. All logarithms are binary. The earlier #link(src + "/tree/main/parity")[one-parity argument] covers all values whose zeros have positions of only one parity. In the layer $[2^j,2^(j+1))$ there are exactly
$ 2^floor(j/2)+2^ceil(j/2)-1 $
such words. Taken alone they give a count of order $sqrt(X)$ below $X$.

#boxnote[*Main claim of the accompanying manuscript.* There are absolute $c,delta,sigma>0$ such that, for every sufficiently large $N$, some integer $j$ in $[c log N,(2-delta)log N]$ satisfies
$ C_(N,j) := 2^(-floor(j/2)) |R_N ∩ [2^j,2^(j+1))| >= (log log N)^sigma. $]

For $X=2^(j+1)$, the factor $2^floor(j/2)$ is at least $sqrt(X)/2$, and $log log X=log log N+O(1)$. The one-parity contribution is at most three in the chosen normalization. Thus the claim gives, on an unbounded sequence of $X$,
$ D(X) ≫ sqrt(X) (log log X)^sigma, quad limsup_(X -> infinity) D(X)/sqrt(X) = infinity. $
Even the values with zeros of both parities in $[X/2,X)$ give this order of lower bound. They have appeared within the first $floor(X^(1/c))$ terms.

#sec[What is left open]
The favorable layers may have gaps. This does not give a diverging factor at every large $X$, a fixed exponent larger than one half, or positive natural density. The full manuscript presents a proof for scrutiny. The main claim awaits outside review.

#sec[One numerical checkpoint]
After 373,300,000 terms, there are 1,681,064 visited integers below 2,241,418. The fraction is at least three quarters at every smaller positive integer endpoint as well. At the next endpoint it falls below three quarters for this finite set. Further terms may fill the gaps. The #link(files + "/checks")[snapshot and checker] reproduce the count.

#note[Kirill Romashov initiated and directed the project. OpenAI’s ChatGPT developed the mathematical arguments, checks and exposition. Page 2 maps the long proof. Page 3 gives an elementary transfer result with its proof. Page 4 lists the supporting files and review questions.]
#pagebreak()
#title[How the proof chooses a layer]
Let $X_t$ denote the zero positions of the value at time $t$, numbered from the least significant bit. The integer zero has one marked position. Write $N_d (S)$ for nonnegative sites at distance $d$ from $S$. With empty masks at negative times the free positions are
$ F_t = NN_0 ∖ (N_1 (X_(t-2)) ∪ N_2 (X_(t-1))). $
Every smaller integer whose marks lie in $F_t$ has already appeared. The proof repeatedly shortens a word below the leading one, changes lower bits at legal positions and counts how many inputs could yield a fixed earlier word.

#sec[Why the positions may move]
The companion row manuscript proves that almost every row has many pairs of marked sites three positions apart. More strongly, except for $O(N^(1-eta))$ rows among the first $N$, each contains at least $b log N$ disjoint exact blocks #raw("0110") for absolute $b,eta>0$. No fixed starting column is specified. The layer proof only needs the weaker result of Part VII. It avoids assuming recurrence of any particular mixed pair.

#sec[The comparison that drives the argument]
Suppose first that $C_(N,j)<=C$ throughout the proposed range for an unbounded sequence of horizons, with $C$ fixed. If a column can be free with all but 40 columns of the opposite parity below $j$ on a row of length at least $j+2$, greedy minimality forces a whole family of shorter values into the layer. Counting by the unique mark of the first parity leaves at most $2^41 C$ such columns. Indeed, each one permits at least $2^(floor(j/2)-40)$ choices for the marks of the other parity, and these families are disjoint within each orientation.

Part I, §2 counts usable times $Q_j$ with two separated markers of opposite parity, or a protected set of columns with a further free site of opposite parity. A marker consists of two free sites two positions apart. At a large starting width there are many usable times. The proof selects a width maximizing $Q_j 2^(-r j)$ for a suitable $r>1/2$. It follows that
$ Q_(j-D) <= Q_j 2^(-r D) $
whenever both widths are in the comparison range. This controls the inputs lost when the proof discards outputs usable at a smaller width.

#sec[Why two edits fit the bound]
On a long interval of one parity, requiring every site to have a marked neighbor two positions away splits into two chains with no consecutive omissions. Fibonacci growth gives a cost of $theta D+O(1)$ bits per edit, $theta=(1-log phi)/2$ with $phi=(1+sqrt(5))/2$. Two edits cost less than $0.32D$ to first order. Part I, §§3–8 handles the boundary losses and iteration. Part V tracks their dependence on $C$ to admit a power of $log log N$.

#sec[Where the contradiction occurs]
The iteration either moves an exceptional site past the available interval or produces many possible cuts between opposite parities. At such a cut, require the first mark of the second parity at its prescribed column and vary marks on either side. Each cut gives at least $2^(floor(j/2)-10)$ words. The first mark distinguishes the families at different cuts. Enough cuts therefore contradict the assumed bound on this layer.
#pagebreak()
#title[Every class of an odd modulus]
This finite statement uses only the rule that an eligible smaller integer has appeared earlier. Put $D_N (X)=|R_N ∩ [0,X)|$ and let $D_N (X;q,u)$ count the same values in residue class $u$ modulo $q$. Infinite $N$ is allowed.

#boxnote[*Proposition.* For $L=log X$ sufficiently large and all odd $3<=q<=L^(11/10)$, every residue $u$ satisfies, for an absolute $A$,
$ D_N (X;q,u) >= 2^(-A q^(9/10) log q) (D_N (X)-X^0.49). $]

*An elementary sumset bound.* In a finite abelian group $G$ let $S$ contain zero and generate $G$. Then $|U+S|-|U|>=frac(abs(S),2)$ whenever $U$ is nonempty and $U+S!=G$. Indeed, among such sets minimize expansion $kappa$, then size $h$, and translate a minimizer $H$ to contain zero. The nonempty set $-(G ∖ (H+S))$ has expansion at most $kappa$ since its sum with $S$ misses $-H$. Hence $|G|>=2h+kappa$.

If a translate $H'$ intersects $H$ in $I!=∅$, then $|I+S|>=|I|+kappa$. Thus $|(H ∪ H')+S|<=2h+kappa-|I|<|G|$. The sum of the expansions of the intersection and union is at most $2 kappa$ by inclusion–exclusion. Both expansions are at least $kappa$. Minimal size now forces $|I|=h$. Intersecting translates coincide. Hence $H$ is a subgroup and $H+S$ contains at least two cosets, giving $kappa>=frac(abs(H+S),2)>=frac(abs(S),2)$.

*Proof of the proposition.* Discard words with fewer than $0.105L$ marks. Their number is at most $X^0.49$ for large $X$ by the binomial bound, since $h_2 (0.105)<0.49$ for binary entropy $h_2$. In each remaining word with leading bit $j$, drop that bit, put a one at position $j-1$ and keep the lower bits. Changing any further zeros to ones still gives a smaller eligible integer.

Split positions below $j-1$ into $s$ full blocks of width $w=floor(log q)$, ignoring the remainder. At least $g=ceil(0.003L/w)$ blocks have at least $w/10$ marks each. Otherwise the full blocks have fewer than $0.103L$ marks, impossible since $w=o(L)$. In each good block the possible increments from erasing marks give at least $(q/2)^(1/10)$ distinct residues. Indeed the increments are distinct after dividing by the block’s invertible power of two, since $2^w<=q$. They include zero and a unit.

Pick any $m=ceil(3q^(9/10))$ good blocks. Repeated addition covers the group by the sumset bound, since $m(q/2)^(1/10) / 2 > q$. Choose one output in class $u$ per choice. Each input has at least $binom(g,m)$ choices. A fixed output has at most $binom(s,m) 2^(1+m w)$ preimages with their choices. Since $m w=o(L)$ uniformly, we have
$ frac(binom(s,m),binom(g,m)) <= (s/(g-m+1))^m <= 1000^m. $
Here $s<=L/w$ and $m w=O(L^0.99 log L)$. Different input layers yield disjoint output layers. Summing proves the proposition.
#pagebreak()
#title[Reading and checking the claims]
#boxnote[*Simultaneous consequence.* On the same unbounded sequence of $X$ as on page 1, every residue of every odd $3<=q<=(log log log X)^(11/10)$ satisfies
$ D(X;q,u) >= sqrt(X) (log log X)^(sigma/2) $
for large $X$ in that sequence. Indeed, the loss exponent in the proposition is $o(log log log X)$. This lower bound does not imply equidistribution.]

#sec[Guide to the Russian manuscripts]
*#link(files + "/greedy/A397519-Above-Root.pdf")[Above the square-root scale] · 41 pages.* Part I gives the initial contradiction for fixed $C$. Parts II–IV supply the entropy and frequency arguments. Part V is the quantitative version. Part VI extends the residue proposition to moduli with a power of two factor when the corresponding low bits are all ones.

*#link(files + "/greedy/A397519-Greedy.pdf")[Two zeros three places apart] · 103 pages.* Part VII supplies the row input for the principal claim. Part XV proves the stronger individual-row bound. Part XXII controls the number of zeros in pairs of rows one or two steps apart. Its exceptional set has a power saving.

*#link(files + "/greedy/A397519-Synchronization.pdf")[A delayed word] · 36 pages.* Parts I–IV give the transfer and timing lemmas used above. Part V gives the resulting tradeoff between delay and layer size. The last part studies the cost of transporting prescribed sets of markers.

#sec[Questions for a referee]
+ In Part I, §2, are the counts for a shorter width uniform when the exceptional columns change with the width? The proof uses the bound on their number.
+ In §§6–8, do the two edits preserve the required free sites at both ends of the interval, after the loss from the possible preceding row?
+ In Part V, §§3–6, can the constants be chosen in the stated order as $C$ grows? The fixed-$C$ conclusion can be assessed separately.

#sec[Reproducibility and scope]
The #link(files)[repository] contains the source texts, code, finite checks, and an independent Lean development on recurrence. The Lean file does not establish the growth theorem. The companion #link(files + "/capacity")[capacity paper] discusses a different extremal problem. The #link(files + "/density")[density paper] includes statements assuming positive density. Neither assumption nor the numerical capacity estimate is used to infer a density lower bound here.
#note[Earlier work in this project includes #link(src + "/tree/edeb3a99f78bbcc15a50451d2ecb27406c386e34/power-bounds")[Power bounds and mixed zeros]. See the #link("https://lefttosolve.com/p/oeis-a397519")[problem statement] and #link(oeis)[OEIS record]. Corrections are welcome through #link(src+"/issues")[GitHub Issues].]
