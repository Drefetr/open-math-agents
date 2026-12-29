# 99 · Deleting the last witness of a record

**A single unselected vertex can replace arbitrarily many tip hits.** This holds even if the older method optimizes every hit and every subsequent support cover, or can hit arbitrary vertices of the record exteriors. For every connected triangle-free graph of centres on $j\ge2$ points, the saving is unbounded on hosts with a connected spanning marked graph. If every marked edge must have at least two witnesses, two deletions suffice in place of one, still with an unbounded saving. Section 4 proves these statements at the actual safe cap of each host.

For comparison, §3 gives a sufficient test on an arbitrary host and §5 gives a simultaneous exchange test at equality. The examples separate deletion methods. They do not have the extremality hypotheses of a minimum-marked first failure. The unrestricted comparison is open.

## 1. Exact survival and sufficient deletions

Let $G$ be finite, simple and $K_4$-free. An edge is marked if it lies in a triangle, bare otherwise. Safety forbids bare pairs and triangles. Assume $S(G)\le C$. Fix an ambient-safe set $D$ of size $1\le j\le C$. Put

$$
p=C-j,\qquad k=p+1,\qquad
B=\bigcup_{d\in D}N_{\rm bare}(d)\setminus D,\qquad
U=V(G)\setminus(D\cup B).
$$

Use ambient markings for records. For $X\subseteq U$ use **fresh** markings on $R=U\setminus X$. Write $W_Q(ab)=Q\cap N_G(a)\cap N_G(b)$ for witnesses on a domain $Q$. Let $Z\subseteq U$ be the vertices completing an edge of $D$.

* A record is $D\cup E$, $E\subseteq U$, $|E|=k$, with no bare pair and every triangle using at least two centres. In particular $E$ is triangle-free. The cap forces a triangle, so $E\cap Z\ne\varnothing$.
* For each record put in $\mathcal A$ all expansions
  $E\cup\{w_e:e\in E(G[E])\}$, choosing $w_e\in W_U(e)$ independently. Repetitions are allowed. An edgeless exterior gives one expansion. Any empty witness set gives none.
* Put in $\mathcal T$ all triples $\{a,b,w\}\subseteq U$ with $ab$ in a centre's link and $w\in W_U(ab)$. These are exactly the surviving support obligations before choosing $X$.
* The **broader records** keep all conditions except that triangles through just one centre are also allowed. Equivalently require $E$ triangle-free and $D\cup E$ bare-free. Let $\mathcal A^+$ denote all their expansions.

**Expansion lemma.** For either kind of record, $E$ is intrinsically safe in $G[R]$ iff at least one of its expansions misses $X$. Equivalently the record is killed iff

$$
  E\cap X\ne\varnothing
  \quad\text{or}\quad
  W_U(e)\subseteq X\ \text{for some }e\in E(G[E]).                 \tag{1}
$$

Indeed, when $E$ survives, choose one remaining witness per edge. Conversely, a missed expansion puts the whole exterior and all required supports in $R$. Its selected vertices contain no triangle. This proves both directions, including the empty cases. Witnesses lie outside $E$ by triangle freedom.

**Joint deletion theorem.** With $\tau$ denoting transversal number,

$$
\begin{aligned}
 S(G[R])\le p
 &\ \Longleftrightarrow\ X\text{ hits }\mathcal A^+,\\
 \tau(\mathcal A^+)&\le \tau(\mathcal A\cup\mathcal T).
\end{aligned}                                                     \tag{2}
$$

An intrinsic $k$-set is ambient-safe. Adding $D$ introduces no bare edge by the definition of $U$, so this is the exterior of a broader record. Apply (1) in both directions and take subsets of size $k$ if necessary. Every expansion of a broader record with a one-centre triangle contains a triple of $\mathcal T$, using the witness chosen for its opposite edge. This proves the inequality and the sufficiency of a single joint hit. Subject to hitting $\mathcal T$, hitting $\mathcal A$ is necessary as well.

The triples themselves need not be necessary. In the diamond with triangles $dab,wab$, take $D=\{d\}$. The cap is three, and the remaining triangle has cap two with its support triple intact. The pair $a,b$ cannot take $d$. This is the distinction from [78, Returns §1][78], which asks to extend **every** intrinsic safe set and must also exclude all tips. Here we only need to rule out sets of size $k$.

## 2. The optimized comparison with 79

Write $\Pi=\{E\cap Z:D\cup E\text{ is a record}\}$ and $\mathcal T[Q]=\{t\in\mathcal T:t\subseteq Q\}$. The strongest version of the tip-then-cover count in [79 §3][79] has additional cost

$$
 a_{79}=\min_{\substack{H\subseteq Z\\H\text{ hits }\Pi}}
 (|H|+\tau(\mathcal T[U\setminus H]))
 =\tau(\Pi\cup\mathcal T)\ \ge\ a_{99}:=\tau(\mathcal A\cup\mathcal T).       \tag{3}
$$

Indeed the surviving triangles containing a centre-link edge are exactly $\mathcal T[U\setminus H]$. A second-stage hit and $H$ together hit the union. Conversely split any union hit into its tips and remaining points. The last inequality holds since every expansion contains its projection. The same domination holds with **all exterior vertices** allowed as first-stage hits by replacing $\Pi$ in the union with the family of exteriors. Covering actual link edges also suffices, sometimes at greater cost.

The minimum in (3) includes nonminimum tip hits and all choices on ties. A cover calculated before reopening a tip need not still work. More precisely, let $X_0$ be any old solution, $A\subseteq X_0$ the deletions to cancel and $Q=U\setminus(X_0\setminus A)$. A replacement $Y\subseteq Q$ works for the joint test iff it hits $\mathcal T[Q]$ and, for each record with $E\subseteq Q\setminus Y$, there is an edge $e$ of $G[E]$ with $W_Q(e)\subseteq Y$. This is (1) with the fixed deletions already made. It includes triples newly exposed in $Q$ and it permits witnesses to pay for several records and triples at once.

**Two centres.** Let $D=\{x,y\}$ with $xy$ marked. Let $L$ be the tips with a spoke in just one triangle. Exactly the records avoiding $L$ are safe in $G-xy$ with fresh markings. Erasure removes all their triangles and only thin spokes can turn bare. Conversely every newly safe $(C+1)$-set must have used a triangle on $xy$ and cannot retain a newly bare spoke. Call these records genuine.

Only now suppose $G$ minimizes marks among graphs of this order with cap at most $C$. Erasing $xy$ forces a genuine witness. Erasing a thin spoke at $z$ likewise forces a set whose only original triangle is $xyz$, hence a singleton projection $\{z\}$. This is also the private-row argument of [37 §3][37]. Thus every tip hit pays all of $L$ plus a genuine hit. The projections do **not** determine the expansion cost. For a proposed deletion missing $z$, test every exterior with that singleton projection by (1), and also the larger projections missing the deletion. One independently supported surviving exterior suffices to defeat a proposed saving. In particular an edgeless exterior has to be hit directly. Conversely even many genuine and thin singletons may all die with a common support, as in §4. No minimum- or maximum-bare choice is used.

**Ties on six vertices.** Take edges `01 02 03 12 13 14 24 25 34 45`, centres $0,1$. All edges are marked. Of the five-sets, deleting $4$ leaves just the two book triangles and deleting any other vertex leaves a triangle off the spine. The cap is four (take $0,2,3,5$). The only exterior is $235$, its only edge $25$ needs $4$, and the only triple is $245$. Either $2$ or $3$ is a minimum tip hit. Choosing $2$ costs one altogether. Choosing $3$ costs two with any of the three minimum residual triple hits. The joint singletons are $2,4,5$. Only $4$ acts entirely by support. Even $3$ alone works for the exact drop since it leaves a triangle.

## 3. A graph test for comparison

Write $M(r)=R(3,r+1)-1$, $M(0)=0$, $\Delta_i(C)=M(C)-M(C-i)$. Assume smaller-cap comparison at $p$. Any solution of (2) gives

$$
 |G|\le M(p)+j+|B|+|X|.                                           \tag{4}
$$

Thus a loss at most $\Delta_j(C)$ proves comparison. In a least failing cap we may take $n=M(C)+1$, $C\ge12$ by [94 §1](../94-synthesis/Bridge.md), and every such loss is at least $1+\Delta_j(C)$. Only the order implication passes to smaller caps.

**A sufficient condition using complete joins.** Choose $F\subseteq U$ and put $Q=U\setminus F$. Make a graph $J$ on $Q$ comprising ambient bare edges and the edges of all centre links. Take disjoint $A,T\subseteq Q$ complete to one another in $G$. Suppose

$$
 \alpha(J-A),\ \alpha(J-T)\le p,\qquad
 Y=\bigcup_{a\in A,\,t\in T} W_Q(at),\qquad
 Y\text{ hits }\mathcal T[Q].
$$

Then $X=F\cup Y$ works. Indeed every remaining record exterior in $Q$ is independent in $J$, so meets both sides, and all available witnesses of the resulting cross edge are removed. Extra triple hits may be put in $F$ first. One may use several joins if deleting one side of each in any combination leaves independence at most $p$. Take the union of their witness sets. In all variants one may replace the independence test by the maximum size of an independent set in $J$ inducing no triangle of $G$, by the same proof.

In particular $|B|+|F|+|Y|\le3j+\lfloor j/3\rfloor$ suffices when $p\ge3$ by the established gain. For a pair, two common supports allow up to four other deletions besides the two roots at this threshold. At first-failure order and total loss nine the pair remainder satisfies the extra requirements in §5. No minimum marks are needed for (1)–(4) or the join test.

## 4. An unbounded separation, including spanning marked graphs

**Theorem.** Fix any connected triangle-free simple graph on $D$, $j\ge2$, and integers $b>r\ge1$, $b\ge3$. There is a $K_4$-free graph inducing that graph on $D$, with a connected spanning marked graph, $B=\varnothing$ and actual safe cap $C$, such that

$$
 \tau(\mathcal A^+)=a_{99}=r,\qquad
 a_{79}=|Z|\ge b,\qquad
 \tau(\{E:D\cup E\text{ a record}\})\ge b.                          \tag{5}
$$

The unique additional deletion of minimum size $r$ for the intrinsic drop consists entirely of unselected witnesses. Every tip has a singleton projection. All marked edges can be thick for $r\ge2$. For two centres we can instead require both genuine and thin-spoke records, each class separately needing at least $\lfloor b/2\rfloor$ arbitrary exterior hits.

### Blocks with many maximum sets

Choose $q\ge3$ with $\Delta(q)\ge b+1$. Such $q$ are unbounded. Indeed the established merge gives $M(2a)\ge2M(a)+a+1$ for $a\ge3$. Iterating along doublings makes $M(a)/a$ unbounded, impossible with eventually bounded increments. This uses no uniform improvement on a consecutive gap.

Let $H$ be a triangle-free graph of order $M(q)$ with independence at most $q$. In $H$ and in $H-v$ the independence number is $q$, even after fewer than $b$ further deletions, since the order still exceeds $M(q-1)$. In $H$ itself even $b$ deletions are allowed. In $H-v$ the independent set $N_H(v)$ meets every maximum independent set, since otherwise we could add $v$. Shrink it to an inclusion-minimal such transversal. It has at least $b$ members and every one occurs alone in the projection of some maximum set.

Take disjoint blocks as follows.

* Two copies of $H-v$ with minimal transversals $Z,T$ respectively.
* A copy of $H$ for each $s\in D$, containing a distinguished point $a_s$.
* A copy of $H$ for each $1\le i\le r$, containing a distinguished point $w_i$. Put $P=\{w_1,\ldots,w_r\}$.

Write $m=2+j+r$. Add the prescribed graph on $D$ and exactly the following edges between parts.

1. Join $D$ completely to $Z$. Join $Z$ completely to $T$, and $P$ completely to $Z\cup T$.
2. Join $a_s$ to $s,w_1$ and all of $Z_s$, where initially $Z_s=Z$.

For the mixed version with $D=\{x,y\}$ set $Z_x=Z\setminus L$, $Z_y=Z$, for a proper nonempty $L\subset Z$ chosen below.

### Marks, cap and old cost

Every internal block edge stays bare since each external neighbour sees an independent subset of that block. All other edges are marked. In fact the triangles are exactly

$$
 stz\ (st\in G[D],\,z\in Z),\qquad
 s a_s z,\ w_1 a_s z\ (z\in Z_s),\qquad
 w_i z t\ (z\in Z,\,t\in T).
$$

Here $(s,t)$ ranges over centre edges. Off $Z$ a triangle cannot use an internal block edge. Nor can it use $a_s$ (its remaining external neighbours $s,w_1$ are nonadjacent). This leaves the triangle-free centre graph and the bipartite join of $P$ to $T$. Thus every triangle uses exactly one point of the independent set $Z$, giving the list above. Hence there is no $K_4$. For $r\ge2$ with all $Z_s=Z$ every marked edge is thick. In particular $sz$ sees a neighbour of $s$ in $D$ and $a_s$, and $a_s z$ sees $s,w_1$. The only exterior tips over $D$ are $Z$.

A bare-free set has at most $q$ points per block. To reach $j+mq$ it must take every centre and a maximum set in every block. It contains a tip and thus a triangle on $D$. Conversely take a maximum set meeting $Z$ in just one point and drop that point. Take all centres, any maximum in the $T$ block and maxima avoiding each $a_s,w_i$ in their respective blocks. This is safe, so $C=j+mq-1$.

Every record therefore uses both $Z$ and $T$. It omits all $w_i$ since $w_i z t$ would be a triangle outside $D$. For **any** maxima in the first two blocks, choose maxima avoiding the distinguished points in every other block. With $D$ this gives a record whose only exterior edges run between the chosen $Z,T$ points. Thus all singleton projections occur. The entire triple family consists of $\{a_s,z,w_1\}$ for $z\in Z_s$, since the only centre-link edges within $U$ are $a_s z$. Every tip is compulsory in (3) and deleting them all already handles all triples. This proves $a_{79}=|Z|$, regardless of the cover convention.

Even if allowed to pay for any exterior points, fewer than $b$ deletions miss some record. Choose those same maxima avoiding the deletions and additionally avoiding the distinguished point in each full block. Each full block sees at most $b$ exclusions.

### Joint cost and genuine versus thin records

Every cross edge $zt$ has precisely the supports $P$. Deleting $P$ kills all expansions by (1) and hits all triples. Conversely if $|X|\le r$ and $P\not\subseteq X$, take the exterior just constructed avoiding $X$. Every edge of it is supported in $U\setminus X$ by a surviving $w_i$. This proves (5), including uniqueness, even for the exact test. It also illustrates §3 with $A=Z$ and $F=\varnothing$. Missing either transversal lowers the bare independence bound by one.

For the mixed version, enlarge $L$ one tip at a time from empty until the family of maximum sets of the first block meeting $L$ requires $\lfloor b/2\rfloor$ hits. This number increases by at most one per step since the new point hits all added sets. The final value at $L=Z$ is at least $b$. Thus the stopping set is proper, and maxima avoiding $L$ require at least $\lceil b/2\rceil$ hits by subadditivity. Precisely the tips in $L$ have a thin spoke $xz$. The record construction works for either class of maxima. Fewer than $\lfloor b/2\rfloor$ exterior hits still leave a record of each type, since the other blocks can avoid all paid points and their distinguished points. The same $P$ defeats both classes at once.

### Making the marked graph connected and spanning

We give the extension explicitly since the bare parts of the blocks need not lie in the marked component so far. Call the graph just built the core. Choose a nonroot core vertex $v_0\in Z$. Let $l$ be at least both the number of nonroot core vertices and $|H-v|$. Add two disjoint complete tripartite graphs $K_{2l,2l,2}$, indexed by $i=0,1$, with no edges between them. In each, partition the first two parts into $l$ groups, each with two points from each part.

For **every** vertex $f$ of these two graphs, add two private copies of $H-v$, called blocks of its index. Join $f$ to a minimal transversal as above in each of its two blocks. These contacts will be bare. To add marked contacts use the following rules.

* In each index assign the vertices of every block of the **opposite** index injectively to its $l$ groups, reusing the groups across different blocks.
* Inject the nonroot core vertices into the groups of index zero. Also assign $v_0$ to one group of index one. Join each assigned vertex to the four points of its group.

For any group the assigned vertices are independent. There is at most one per opposite block and at most one core point. The contacts of $f$ to its two private blocks have no triangle. Within each such block they meet an independent set, and all group neighbours of the block are in the opposite tripartite graph. No edge of a block or of the core gains support, since no new vertex sees two adjacent old points there. The only new triangles are internal to the tripartite graphs or use one assigned vertex and an edge of its group. In particular there is no $K_4$, and all these marked edges are thick. Both tripartite graphs connect through $v_0$. They reach every block point and nonroot core point by marked edges, and $Z$ reaches all roots. No new vertex sees a root.

If a bare-free selection takes $h$ tripartite vertices it loses at least one place in each of $2h$ distinct private blocks, by the transversal property. With $m'$ new blocks the new cap is exactly $C+m'q$. Indeed a safe selection gains at most $m'q-h$ and equality at $h=0$ follows by taking all block maxima with an old top. For bare-free sets one over the new cap the same count, using the core ceiling $C+1$, forces $h=0$, a full old candidate and all new block maxima. Every old record extends in this way, gaining no exterior edges. All support sets of core edges and all triples in $\mathcal T$ are unchanged. The new block maxima can avoid any fewer than $b$ paid points. This proves all assertions after extension.

The construction does not impose rigidity under partial signings or marked-edge criticality. In particular it cannot justify assertions about the frequency of these configurations at first failure.

## 5. Equality on one common remainder

Take a least failing cap, order $M(C)+1$, and $X$ giving cap at most $p$ with total loss $\ell=j+|B|+|X|=1+\Delta_j(C)$. Thus $|R|=M(p)$ and $S(G[R])=p$ by smaller-cap comparison (trivial at zero). Induction supplies only order. We prove the following statements about the original labels directly.

**Private expansions.** For a merely inclusion-minimal hit of $\mathcal A\cup\mathcal T$, each $d\in X$ has a member meeting $X$ just at $d$, possibly only a triple. At equality, for each $d\in X$, the graph $G[R+d]$ has an intrinsic $k$-set by order. Every such set $Y$ gives a broader record, and **every** expansion using witnesses in $R+d$ meets $X$ exactly at $d$ by (2). If there is a one-centre triangle, every corresponding triple from the expansion meets $X$ just there too, assuming the joint hit. Thus in the joint case without such a private triple all lifts at $d$ give ordinary records.

There are two ways to lose the lift when $d$ is removed.

* If $d\in Y$, then $Y-d$ is an intrinsic $p$-top of $R$. No edge inside $Y-d$ can have used $d$ as a witness by triangle freedom.
* If $d\notin Y$, let $F_d(Y)$ be the edges in $G[Y]$ without a witness in $R$. This graph is nonempty and each of its edges has sole witness $d$ on $R+d$. Exactly the subsets of $Y$ omitting a vertex cover of $F_d(Y)$ are intrinsically safe on $R$. The largest such trace has size $k-\tau(F_d(Y))$. Removing one endpoint suffices precisely when all lost edges have a common endpoint.

The second possibility is real for optimized deletions without first-failure order. In §4 with $r=1$, every intrinsic $k$-set on $U$ fills the blocks and meets $Z,T$, hence omits $w_1$. On deleting $w_1$ every selected cross edge turns bare. The private-block count gives the same assertion after the spanning extension.

**What survives from [79, Equality §2][eq].** Suppose equality came from a full projected hit $H$ and actual residual link covers. For each $d\in X\cup B$ every $k$-set safe on $R+d$ uses $d$. Otherwise its selected vertices avoid all three deletions (bare contacts, hit, covers). Any selected centre-link edge would have support off the centre, hence would have been covered. Adding $D$ gives a missed ordinary record. This argument does not automatically extend to triple hits or expansion hits.

For $z\in R$, deleting $z$ from $R+d$ preserves a specified lift $Y$ iff $z\notin Y$ and no edge of $Y$ has sole witness $z$ there. Thus even an unselected $z$ can destroy the lift, including by unmarking the compulsory edge $du$ of [79 (7)][eq]. If it unmarks an edge incident with $d$, the old top $Y-d$ can still survive. If it unmarks an edge of $Y-d$, even that projection fails on $R-z$. Test all lifts, since the failure of one chosen top says nothing about the others.

**When a selected lift must exist.** For any label $d$ outside $R$, form $K=G[N_R(d)]$. Classify its edges as marked or bare in $G[R]$. Suppose $I\subseteq V(K)$

* contains all isolates of $K$ and spans no edge bare in $G[R]$,
* and for each marked edge either retains both ends or retains an endpoint isolated in $K[I]$.

Append a point to $G[R]$ seeing exactly $I$. This is $K_4$-free since $K$ is triangle-free. No old bare edge becomes marked, so an intrinsic $k$-set forced by order must select the new point. Its old part is an intrinsic $p$-top. It avoids the original bare contacts of $d$, which are isolates and remain bare contacts in the new graph. It cannot select both ends of any marked edge of $K$, by either the triangle or the isolated spoke in the test. Hence this top lifts by selecting $d$ in the original $R+d$.

One shore per component plus isolates works if $K$ is bipartite. If just one edge of $K$ is bare in $G[R]$, absence of any selected lift forces **both** its ends into nonbipartite components of the subgraph of marked edges. Otherwise keep a shore omitting that endpoint in its bipartite component (discard an isolated endpoint), and retain everything else. In particular, if deleting $z$ destroys every lift at $d$ and no lift there selects $z$, then $R'=R-z+d$ has order $M(p)$ and cap at most $p$. Apply the test to $R'$ and $z$. A bipartite link there is impossible.

**Simultaneous exchanges.** For nonempty $A\subseteq X$, take the family

$$
 \mathcal F_A=\{T\cap R:T\in\mathcal A^+,\ T\subseteq R\cup A\}.
$$

For any $S\subseteq R$, the cap on $(R\setminus S)\cup A$ is at most $p$ iff $S$ hits $\mathcal F_A$, by (2). Consequently at equality

$$
                         \tau(\mathcal F_A)\ge |A|,                 \tag{6}
$$

with infinite cost for an empty member. A smaller hit would leave more than $M(p)$ vertices. For a singleton $A$ the traces are precisely the private expansions with the deleted point removed. For larger $A$ keep expansions using several reopened labels too. A hit of size $|A|$ supplies another remainder of the same order and cap.

In particular, if $z\in R$ destroys every separate lift at $d,e\in X$, $d\ne e$, then some intrinsic $k$-set in $Q=(R-z)+d+e$ is compulsory. For **each** of $d,e$ it must either select that point or have an edge uniquely supported by it in $Q$, since removing either label kills all $k$-sets. The two sets of uniquely supported edges are disjoint. This gives a strict test. If $de$ is bare in $G[Q]$ and neither $d$ nor $e$ supports any edge bare on $R-z$, equality is impossible. A triangle through both is forbidden by bareness, so neither could serve as an unselected sole witness. Both would have to be selected, a contradiction. Equivalently the exchange restores two labels for one and saves a point in the **exact** test.

**Applying [94 §5](../94-synthesis/Bridge.md).** All private expansions are on the same labels. For any nonempty collection of lifts take any nonempty $P$ in the intersection of their selected parts in $R$, omitting a cover of each corresponding lost-edge graph restricted to this intersection. Then $P$ is intrinsically safe on $R$. The same holds for a single trace. Unselected support labels in intersections of expansions do not by themselves give a safe selection. For a simultaneous lift on $(R\setminus S)\cup A$, discard $A$ and cover edges lacking support in $R\setminus S$ before passing to $R$.

Write $t=|P|$ and $c_R(P)=|\{v\in R\setminus P:|N(v)\cap P|\ge2\}|$. For $j\ge2$, (4) of 94 gives

$$
                 c_R(P)\ge 1+\Delta_{j-1}(C)+t+2-\ell .
$$

For $j=2,\ell=9$ this is at least $t-2$. If the host is minimum-marked and $2\sigma<m_0$, the same pair at loss nine requires $c_R(P)\ge g_2(t)-8$ for $t\ge3$, in particular four at $t=4$. Here $g_2(3)=10$, $g_2(4)=12$, $g_2(t)=2t+3$ thereafter. Delete the shared neighbours, take the remaining exterior rows of $P$, and let $\sigma$ count their nonisolates within their respective rows. The number $m_0$ counts original marked edges meeting the complement of $R$. All quantities must be recomputed after an exchange. This equal-cap application and the erasure implications in §2 are the only uses of minimum marks.

## 6. Scope and hand-off to 111

**First unresolved implication.** A spanning minimum-marked first failure supplies no known guarantee that some connected $D$ has affordable joint cost, or that one of the forced traces violates the contact bound. The examples show what can be saved locally. Order and minimum marks can impose further constraints on the supports.

**For 111.** On each candidate edge keep all tie choices in (3). Reopen several paid tips at once and test (1) on that larger domain. At loss nine keep every private expansion, mark each deleted label as selected or supporting, and try (6) first on two labels sharing a compulsory point. Apply the contact bounds to the actual traces before and after each equal-size exchange. No signing, separator, global gain of nine for two ranks, or top transferred from a different graph is assumed.

## 7. Evidence and replay

**Paper.** Sections 1–6 and [the supplementary critical construction](Rigid.md) are paper proofs. In the latter, from any edge-minimal unsignable input, one gets a connected marked core with bare attachments, all marked edges thick and critical, no nonempty partial signing splitting every touched triangle, and joint cost $1+\lambda$ against $m+\lambda$ for arbitrarily many tips $m$, with $\lambda$ fixed. This is separate from the spanning construction. No finite search is a premise of the theorems.

**Checks against [79, Examples][ex].** Costs below omit $D,B$.

| Host and centres | Old | Joint | Exact | Reason |
|---|---:|---:|---:|---|
| Eight-point book, $01$ | 2 | 2 | 2 | The disjoint independent exteriors $267,345$ both survive until hit. The latter is nongenuine. |
| Nine-point book, $01$ | 1 | 1 | 1 | The common tip $2$ works and $2478$ survives before a hit. |
| $K_{2,2,s}$, first two parts, $s\ge3$ | 2 | 2 | 2 | Every $(s-1)$-subset of the independent part is an exterior. |

In the one-thin-spoke glued example the displayed independent candidate also has no witness to remove. In the rigid four-centre selector the candidate using the whole book has independent exterior (tips and fillers). In the three-centre example the extra demand has independent exterior containing only $z$ from the core. Paying $w$ on the individual edges cannot invalidate that record through lost support. These are direct checks of those particular candidates, with no claim of optimizing every glued graph.

**Finite controls.** [check.py](check.py) checks all 958 labelled $K_4$-free graphs of order five, all 16,371 nonempty safe centre choices across them and 90,231 choices of further deletions. It compares generated expansions with fresh adjacency-mask safety and with a set-based triangle test, checks private traces, and separately optimizes the two stages of (3). The exact cost beats the joint cost on 960 graph/centre choices. It also checks the diamond, the tie in §2 and the table above for $3\le s\le7$.

For §4 the script uses the graph on residues modulo 13 with differences $\pm1,\pm5$ and its vertex deletion. It enumerates the maximum independent sets of each block, checks all internal edges stay bare and groups the maxima by their selected interface points. Other block points have no outside edges, so one representative per combination suffices to check all cross triangles. Witnesses are tested in the full remaining graph. The four core instances have orders $65,65,78,92$, caps $21,21,25,30$ and all 15 nonempty tip projections each. They include mixed spokes, two supports and a three-centre path. The spanning extension and the critical construction are symbolic.

**Lean.** [Support99.lean](Support99.lean) uses only Init modules. In `Erdos151.RamseyRelative.Support99`, `survives` proves (1), `joint_hits_broad`, `broad_iff` and `joint_drop` prove the hitting implications of (2), and `essential_point`, `private_expansion`, `sole_support`, `trace_iff` and `lift_cases` give the private-member and trace lemmas. Instantiate `k` with $C+1-j$. Size uses a duplicate-free enumeration, and `Below` means that no intrinsic set of that size exists. The domain is required to avoid the centres and their bare contacts. The order arguments, finite optimization, exchange costs, constructions and applications of 94 are paper results. Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) passed with warnings as errors and both kernel replays. The nine axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`.

From the repository root with Python 3.12 and that Lean toolchain on PATH, run

~~~bash
set -eu
s=RamseyRelative/Parallel/99-support
python3 -B "$s/check.py"
work=$(mktemp -d)
cp "$s/Support99.lean" "$work/"
(
  cd "$work"
  lean -DwarningAsError=true -o Support99.olean Support99.lean
  export LEAN_PATH="$PWD"
  leanchecker -v Support99
  leanchecker -v --fresh Support99
)
~~~

**Provenance.** Refreshed `research/rr-94-synthesis` at `87c8681278f2e15bf684953322c1deff75651eba`, tree `05d868069cad3235d1ec9783d77e9770db1e0292`. The isolated sparse checkout is at that exact source. No later movement is incorporated. The destination `research/rr-99-support` was absent at inspection. Only `RamseyRelative/Parallel/99-support/` is added. Source [README](../94-synthesis/README.md), [Checks](../94-synthesis/Checks.md) and [Bridge §§1,4–5](../94-synthesis/Bridge.md) were read at the base. Earlier readings were [37 Incidence][37], [78 Returns][78] and [Lean][78L], [79 report][79], [Equality][eq], [Examples][ex] and [Lean][79L] at their respective pins. No other Round 8 work is used.

[37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Incidence.md
[78]: https://github.com/Drefetr/open-math-agents/blob/c916d9f8913a85ffe64ab36710e451eb3e782f6a/RamseyRelative/Parallel/78-return/Returns.md
[78L]: https://github.com/Drefetr/open-math-agents/blob/c916d9f8913a85ffe64ab36710e451eb3e782f6a/RamseyRelative/Parallel/78-return/Return.lean
[79]: https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/README.md
[eq]: https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/Equality.md
[ex]: https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/Examples.md
[79L]: https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/Tips79.lean
