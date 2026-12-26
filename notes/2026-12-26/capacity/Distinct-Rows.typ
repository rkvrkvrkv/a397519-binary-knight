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

#set document(title:"Capacity of distinct rows under finite exclusion rules",author:"Kirill Romashov research project",date:datetime(year:2026,month:12,day:26))
#tag[INFORMATION THEORY    /    CONSTRAINED ARRAYS]
#v(6pt)
#title[Capacity of distinct rows under finite exclusion rules]
*Kirill Romashov research project* #h(1fr) #small[Version 1  ·  Unrefereed]

How many different binary words fit one below another if the marked cells must avoid a fixed set of relative positions? For the knight in #link(oeis)[OEIS A397519], mark the displayed zeros. We allow any legal ordering. The answer gives a bound for one first-occurrence problem in the greedy ordering.

#sec[1. The rate and finite approximations]
Let $F$ be a finite symmetric set of nonzero vectors in $ZZ^2$. No two marks may differ by a vector in $F$. Write $a,b$ for the largest absolute vertical and horizontal components, respectively, taking both to be zero for the empty rule. The knight has $(a,b)=(2,2)$ and forbids all signed versions of $(1,2)$ and $(2,1)$.

Let $B(k)$ be the greatest length of a list of distinct nonnegative integers of at most $k$ bits obeying this rule. Use shortest binary expansions aligned on the right, with a single zero for the integer zero. Let $B_("cyc") (k)$ require in addition that periodically repeating the list vertically is legal. Only the rows within one period must be distinct.

For an arbitrary distribution $P$ on legal $m times w$ binary arrays let $P_i$ denote its row marginals. Arrays here allow repeats and arbitrary edge bits. In base two put
$ A(m,w) = max_P 1/m sum_(i=1)^m H(P_i). $
#boxnote[*Theorem.* The limits of $k^(-1)log B(k)$ and $k^(-1)log B_("cyc") (k)$ exist and coincide. Their common value $h$ satisfies, for every $m,w>=1$,
$ (m A(m,w))/((m+a)(w+b)) <= h <= (A(m,w))/w. $
It also equals the maximum entropy rate of one row over all translation-invariant laws on legal arrays on $ZZ^2$.]

*Upper bound.* Pick a uniform starting point for $m$ successive rows of an optimal list of size $n>=m$. At each offset the number has entropy $log(n-m+1)$ by distinctness. Its mask of marks padded to width $k$ together with the bit length determines the number. Cut the mask into blocks of width $w$. Entropy subadditivity, averaged over the $m$ offsets, gives
$ log(n-m+1) <= log k + floor(k/w) A(m,w) + w. $
Divide by $k$ and take a limsup. Bounded $n$ causes no difficulty.
#note[Kirill Romashov initiated and directed the project. OpenAI’s ChatGPT developed the arguments, code and exposition. Pages 1–3 are independent of the numerical certificates on page 4.]
#pagebreak()
#title[2. Building a cycle without repeated rows]
Suppose a law on legal $M times w$ arrays gives each row entropy at least $H_*>0$. We prove
$ liminf_(k -> infinity) k^(-1) log B_("cyc") (k) >= M/(M+a) H_* /(w+b). $
The zero bound is immediate from the single all-ones word. Fix $M,w$ throughout.

#sec[Select strips with injective row projections]
Choose a multiset of $ell$ arrays whose empirical distribution tends to the given law. Permute the multiset uniformly and concatenate horizontally, with $b$ blank columns after each array. A blank cell means an unmarked cell. In an integer it is a one. Each row, viewed as a sequence of $ell$ blocks, is uniform on the permutations of its row multiset. Indeed every ordering of its row blocks has the same number of lifts, by permuting the underlying arrays. Stirling’s formula gives at least $2^(ell(H_* - o(1)))$ possible sequences in each fixed row.

After selecting a strip, forbid strips agreeing with it at any one row in the same position. By the union bound each selection excludes probability at most $M 2^(-ell(H_* - o(1)))$ in the original distribution. Thus one can select $D>=2^(ell(H_* - o(1)))$ strips with every row projection injective on the list.

#sec[Make the separators occur at different times]
Put $R=M+a$. Use $R$ horizontal groups of columns, each of width $ell(w+b)$. In group $j=0,...,R-1$, segments begin at times $j+R u$ for all integers $u$. Each segment carries one selected strip followed by $a$ blank rows in that group. The blank rows between strips and the blank columns between groups exceed the reach of every forbidden pair across the respective boundaries. At every time exactly $M$ groups are active.

Choose $R$ distinct fixed primes. For each group $j$ let $d_j$ be the largest power of its prime at most $D$, so $log d_j>=ell(H_* - o(1))$. In segment $u$ use strip number $u mod d_j$, numbering from zero. Give phase $r=t mod R$ a private marked column in a separate band. These columns are spaced $b+1$ apart and the final blank columns of the data protect the band. Repeated tags are at distance $R>a$.

At time $r+R v$, group $j$ uses segment $v+floor((r-j)/R)$ and within-segment offset $(r-j) mod R$. It is active precisely when the offset is below $M$. If rows $r+R v$ and $r+R v'$ agree, the active groups are identical. In each active group the segment numbers differ by $v-v'$, and row injectivity gives $d_j divides (v-v')$. Let $T$ be the smallest product of active moduli over the $R$ phases. A nonzero difference would have absolute value at least $T$ by coprimality. This rules out a repeat in the first $R T$ rows.

#sec[Close the seam]
Append $a$ rows with blank data, each carrying a different fresh tag in the band. The last data row and the first data row in the next copy have vertical separation $a+1$. Distinct tags are horizontally safe, and each individual tag recurs at distance greater than $a$. Add an unmarked leading bit to every row. The cyclic list has width
$ k_ell=1+R ell(w+b)+(R+a)(b+1), quad log(R T+a)>= M ell(H_* - o(1)). $
Successive widths have bounded gaps. Monotonicity in $k$ proves the claimed liminf.
#pagebreak()
#title[3. Why average row entropy suffices]
Take an optimizer for $A(m,w)$, append $a$ blank rows, repeat vertically and take a uniform vertical phase. Every row has entropy at least $m A(m,w)/(m+a)$ by concavity. Apply page 2 to its first $M$ rows, then let $M$ tend to infinity. This gives the lower bound on page 1. Since $B_("cyc") (k)<=B(k)$ and the gap between the finite bounds is at most $a/(m+a)+b/(w+b)$, both limits exist and agree.

#sec[The stationary formulation]
For a translation-invariant law $mu$ on legal arrays let $h_1(mu)$ be the entropy rate of its horizontal row at height zero. Subadditivity makes it the infimum of normalized finite row entropies. Taking an $m times w$ window shows $h_1(mu)<=A(m,w)/w$ for every $m,w$.

Conversely, tile the plane with independent samples of an optimizer for $A(m,w)$, each padded by $a$ blank rows and $b$ blank columns. Randomize the global origin uniformly within one tile. This law is translation-invariant. Conditional on the origin, the complete tiles along a row are independent. A long interval contains its width divided by $w+b$ complete tiles up to a bounded error. Averaging the conditional entropy over the origin and then removing the conditioning gives
$ h_1(mu) >= m A(m,w) / ((m+a)(w+b)). $
Hence the supremum equals $h$. It is attained. Indeed, the space of invariant laws on the closed set of legal arrays is compact in the weak topology, and $h_1$ is upper semicontinuous as an infimum of continuous finite-block functionals.

#sec[A complete 26-row example]
#grid(columns:(228pt,1fr),gutter:14pt,
  [#block(width:227pt,height:150pt,fill:faint,radius:4pt)[
#place(top+left,dx:6.00pt,dy:6.00pt,text(size:8pt,fill:accent,weight:"bold",[$2$]))
#place(top+left,dx:42.00pt,dy:6.00pt,text(size:8pt,fill:accent,weight:"bold",[$3$]))
#place(top+left,dx:78.00pt,dy:6.00pt,text(size:8pt,fill:accent,weight:"bold",[$5$]))
#place(top+left,dx:114.00pt,dy:6.00pt,text(size:8pt,fill:accent,weight:"bold",[$7$]))
#place(top+left,dx:153.00pt,dy:5.00pt,text(size:8pt,fill:blue,weight:"bold",[tags]))
#place(top+left,dx:5.00pt,dy:128.00pt,rect(width:217pt,height:10pt,fill:rgb("#dce6f6")))
#place(top+left,dx:5.00pt,dy:18.00pt,line(length:119pt,angle:90deg,stroke:.4pt+rule))
#place(top+left,dx:41.00pt,dy:18.00pt,line(length:119pt,angle:90deg,stroke:.4pt+rule))
#place(top+left,dx:77.00pt,dy:18.00pt,line(length:119pt,angle:90deg,stroke:.4pt+rule))
#place(top+left,dx:113.00pt,dy:18.00pt,line(length:119pt,angle:90deg,stroke:.4pt+rule))
#place(top+left,dx:149.00pt,dy:18.00pt,line(length:119pt,angle:90deg,stroke:.4pt+rule))
#place(top+left,dx:5.00pt,dy:18.00pt,line(length:217pt,stroke:.4pt+rule))
#place(top+left,dx:5.00pt,dy:36.40pt,line(length:217pt,stroke:.4pt+rule))
#place(top+left,dx:5.00pt,dy:54.80pt,line(length:217pt,stroke:.4pt+rule))
#place(top+left,dx:5.00pt,dy:73.20pt,line(length:217pt,stroke:.4pt+rule))
#place(top+left,dx:5.00pt,dy:91.60pt,line(length:217pt,stroke:.4pt+rule))
#place(top+left,dx:5.00pt,dy:110.00pt,line(length:217pt,stroke:.4pt+rule))
#place(top+left,dx:5.00pt,dy:128.40pt,line(length:217pt,stroke:.4pt+rule))
#place(top+left,dx:6.00pt,dy:19.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:138.00pt,dy:19.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:150.00pt,dy:19.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:6.00pt,dy:23.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:42.00pt,dy:23.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:162.00pt,dy:23.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:42.00pt,dy:28.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:174.00pt,dy:28.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:78.00pt,dy:28.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:78.00pt,dy:32.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:114.00pt,dy:32.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:186.00pt,dy:32.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:10.00pt,dy:37.40pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:114.00pt,dy:37.40pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:150.00pt,dy:37.40pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:10.00pt,dy:42.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:46.00pt,dy:42.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:162.00pt,dy:42.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:82.00pt,dy:46.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:174.00pt,dy:46.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:46.00pt,dy:46.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:82.00pt,dy:51.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:118.00pt,dy:51.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:186.00pt,dy:51.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:6.00pt,dy:55.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:150.00pt,dy:55.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:118.00pt,dy:55.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:6.00pt,dy:60.40pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:50.00pt,dy:60.40pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:162.00pt,dy:60.40pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:174.00pt,dy:65.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:50.00pt,dy:65.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:86.00pt,dy:65.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:122.00pt,dy:69.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:86.00pt,dy:69.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:186.00pt,dy:69.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:10.00pt,dy:74.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:150.00pt,dy:74.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:122.00pt,dy:74.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:10.00pt,dy:78.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:42.00pt,dy:78.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:162.00pt,dy:78.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:42.00pt,dy:83.40pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:174.00pt,dy:83.40pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:90.00pt,dy:83.40pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:90.00pt,dy:88.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:186.00pt,dy:88.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:126.00pt,dy:88.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:6.00pt,dy:92.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:150.00pt,dy:92.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:126.00pt,dy:92.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:6.00pt,dy:97.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:46.00pt,dy:97.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:162.00pt,dy:97.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:174.00pt,dy:101.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:46.00pt,dy:101.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:94.00pt,dy:101.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:186.00pt,dy:106.40pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:94.00pt,dy:106.40pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:130.00pt,dy:106.40pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:10.00pt,dy:111.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:150.00pt,dy:111.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:130.00pt,dy:111.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:10.00pt,dy:115.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:50.00pt,dy:115.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:162.00pt,dy:115.60pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:78.00pt,dy:120.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:174.00pt,dy:120.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:50.00pt,dy:120.20pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:134.00pt,dy:124.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:78.00pt,dy:124.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:accent))
#place(top+left,dx:186.00pt,dy:124.80pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:198.00pt,dy:129.40pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
#place(top+left,dx:210.00pt,dy:134.00pt,rect(width:3.3pt,height:3.3pt,radius:.8pt,fill:blue))
]],
  [#set text(size:10.4pt)
  For the knight, use two-row strips with one mark in the same column of each row. There are seven choices. Append two blank columns and use four groups with moduli $2,3,5,7$.

  Each phase sees two adjacent groups cyclically. The smallest product is $6$. Thus $24$ rows and two closing rows form a legal cycle of width $55$. The tags distinguish both the phase and the closing rows.

  #small[Green marks show data. Blue marks show phase tags. The two bottom rows close the cycle. Columns start at the least significant bit on the left in this diagram.]])
#note[*Related work.* The strip selection uses the method of types and a matching argument. Compare R. Ahlswede and N. Cai, #link("https://doi.org/10.1109/18.661504")[Information and Control: Matching Channels] (1998) and the project’s #link(project + "/Matching-Codes.pdf")[matching note]. The staggered placement enforces compatibility between successive rows. #link(files + "/capacity")[Source, example and checks].]
#pagebreak()
#title[4. Certificates for the knight rule]
#boxnote[*Computer-assisted bounds.* $0.8039<h<=0.860102$. These numbers concern the exponential rate of the longest legal list. The density of the greedy range remains unknown.]

#sec[Lower bound from a stationary process]
Use the integer flow in #raw("flow8_10.txt") on pairs of eight-bit columns. Check every supported transition $(u,v) -> (v,z)$ for the knight rule on the vertical cylinder of circumference eight. The unspecified edges have zero flow. The file specifies 18,602 positive edges on 2,401 states. Inflow equals outflow at every state and simultaneous cyclic rotation preserves the flow. Normalize total mass for the stationary law and each outgoing row for its transition probabilities. Repeat every column vertically. All horizontal rows have the same law.

Write $S_0$ for the initial pair and $Y_i$ for the least significant bit of the $i$-th new column. By the entropy chain rule, conditioning additionally on the state ten steps earlier, stationarity and the Markov property give
$ h_1(mu) >= H(Y_10 | Y_1,...,Y_9,S_0) > 0.8039. $
For the strict inequality #raw("verify_flow.py") computes lower bounds for the conditional word probabilities by rounding down at precision $2^(-60)$. A pair $x,y$ of sibling probabilities contributes $x log(1+y/x)+y log(1+x/y)$, increasing in both arguments with continuous boundary values. The binary entropy is rounded down on the smaller side of a $2^(-15)$ mesh. Squaring with downward rounding bounds the logarithms. The final strict comparison uses integers. The resulting lower bound exceeds $0.803904$.

#sec[Upper bound from a code and two potentials]
Mark zeros by ones. The file #raw("good12.json") specifies a cost $c(x)=l_x/20000$ for each 12-bit window. For a common 11-bit prefix, the two weights $2^(-c(x))$ sum to at most one because the certified probabilities $p_x/10^8$ sum to one on the pair and $p_x^20000 2^(l_x) >= (10^8)^20000$. For every legal triple of rows of width 12 the checker verifies
$ sum_(i=1)^3 c(x_i) + P(L) - P(R') + Q(U) - Q(V) <= 3 theta, quad theta = 0.860102, $
where $L,R'$ omit the last and first columns and $U,V$ omit the last and first rows. It enumerates 5,166,204 triples. The largest left side divided by three is exactly $51606092177 / 60000000000$. Under any translation-invariant law the potentials cancel in expectation. The row entropy rate is at most the expected cost by the conditional coding inequality. This proves $h<=theta$ by page 3.

For a finite list pad masks to width $k+1$ and mark the position immediately beyond each word. The largest mark recovers its length. Extend the potentials by zero on states not used by the certificate. Each extra mark affects at most 36 windows, at bounded cost. Summing the inequality leaves boundary terms $O(n+k)$ by telescoping. The $n$ distinct masks have average code length at least $log n$, counting the first 11 bits literally. This follows by the arithmetic–geometric mean inequality since the weights of complete words sum to at most one. Thus $log n<=theta k+O(1+k/n)$, which gives $B(k)=O(2^(theta k))$ by separating $n<k$. Before the greedy sequence chooses $2^k-1$, every selected value is smaller because the all-ones word is always legal. Its zero-based first index is therefore $O(2^(theta k))$.
