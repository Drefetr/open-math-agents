# Four demands at one pivot

**Current bound.** [Simultaneous replacements exclude fifteen](Fifteen.md) proves $s+2r\ge16$ for every choice of four edges.

**Follow-up.** [Simultaneous replacements](SimultaneousReplacements.md) closes fourteen and proves $s+2r\ge16$ for placement B. The earlier reductions below are retained for reference.

**Follow-up.** [Placement A](PlacementA.md) and [placement B](PlacementB.md) now give $s+2r\ge14$ for every choice of the four edges. The conditional analysis below records the earlier reductions.

This continues [DistanceTwo](DistanceTwo.md), [FullySharp](FullySharp.md) and the [joint-repair recurrence](https://github.com/Drefetr/open-math-agents/tree/6c673c32fa0c636a110600bbd9a2e112e86d5bea/RamseyRelative/JointRepair). These are symbolic paper arguments. The small tables below describe one fixed link pattern, with no specialization of the cap.

**Result.** For every choice of the four supported edges, the number of vertices having just one contact with the eight endpoints, plus twice the number of repeated top memberships, must be at least **twelve**. A one-contact vertex forces a pentagon and a common neighbourhood on the actual tops. Equality fixes the entire eight-end graph. In one of the two matching placements equality gives strict descent unless the pivot has at least ten marked neighbours, with specific further support requirements. I do not exclude all four-demand obstructions.

## 1. The common graph and the incidence bound

Use a fully sharp minimum-marked first failure $G$ of least failing cap $C$, order $M(C)+1$, with $\Delta_j=M(C)-M(C-j)$. Neighbourhoods are safe by $K_4$ exclusion, so all degrees are at most $C$. Fix a marked pivot $v$ and put $R=G-v$, recomputing witnesses. Suppose four intrinsic safe $C$-sets $T_0,\ldots,T_3$ of $R$ have no independent transversal. The [three-list argument](DistanceTwo.md) makes this minimal.

In $L=G[N_G(v)]$ choose any edge $e_i$ in each $T_i$. They are disjoint and supported in $R$. Let $K$ denote the induced graph on their eight endpoints, also writing $K$ for its vertex set. It is triangle-free with independence number three. Let $\mathcal J_i$ consist of independent choices of one endpoint from each of the other three edges. Every $J\in\mathcal J_i$ misses $T_i$ and dominates it in $R$. We will use the **same** $K$ for every count.

Put $U=\bigcup_i T_i$ and write
$$
 r=4C-|U|,\qquad d(x)=|N_G(x)\cap K|,\qquad
 X=\{x\in U-K:d(x)=1\},\qquad s=|X|.
$$
A vertex in three tops contributes two to $r$. Define
$$
 h=\sum_{x\in U-K}(d(x)-2)_+,\quad
 b=\sum_{x\notin U\cup\{v\}}d(x),\quad
 g=\sum_{z\in K}(C-\deg_G(z)).
$$
Here $h$ measures extra contacts, $b$ counts incidences outside the four tops apart from the pivot, and $g$ is unused degree. All are nonnegative. We have the exact identity
$$
 \boxed{s+2r=2|E(K)|-8+h+b+g.}                                  \tag{1}
$$
Indeed every point in $U-K$ has at least one contact by domination. The degree sum over $K$ is $8C-g$ and also
$$
 2|E(K)|+8+2(4C-r-8)-s+h+b.
$$
The eight spokes at $v$ matter even though the top calculations are on $R$.

Every degree in $K$ is two or three. A neighbourhood is independent, and the six nonneighbours that a vertex of degree at most one would have contain an independent triple by the elementary six-vertex Ramsey bound. If all degrees are three there are twelve edges. Otherwise take a degree-two vertex $z$ with neighbours $a,b'$. Its five nonneighbours induce a pentagon, being triangle-free with independence at most two (each degree there must equal two). The two neighbours of $z$ together cover at least three positions on the pentagon. Otherwise two missed nonadjacent positions together with $a,b'$ give an independent four. Thus $K$ has at least $2+5+3=10$ edges. Consequently
$$
 s+2r\ge12.                                                       \tag{2}
$$
In particular with disjoint tops there are at least twelve one-contact vertices. With none there are at least six repeated memberships. The bound increases by two per extra edge above ten, and by all three nonnegative terms in (1).

## 2. A one-contact vertex forces a pentagon and a common set of neighbours

Every $x\in X$ is in exactly one top. If it belonged to two, it could join an independent pair on the other two edges avoiding its sole contact. Such a pair exists since the cross edges form a matching. If it belonged to three, it could take a nonneighbour on the fourth edge. Four is impossible.

Write $x\in T_i$ and $N(x)\cap K=\{f\}$, say $f\in e_j$. Then $j\ne i$ and **every** triple in $\mathcal J_i$ contains $f$. Write $f'$ for its mate and $k,l$ for the two remaining indices. If $f'$ could be completed across $e_k,e_l$, the resulting triple would miss $f$. Thus $f'$ sees one endpoint of each of $e_k,e_l$ and the two opposite endpoints are adjacent. Indeed it can see at most one on either edge, and an entirely free edge always supplies a compatible endpoint. These five points induce a pentagon since any chord creates a triangle. Conversely this pentagon bars $f'$ from all such triples.

Thus if every $\mathcal J_i$ has empty intersection then $s=0$. In that case $K$ is cubic. Otherwise the five nonneighbours of a degree-two point give a pentagon on the other three pairs, since its mate is a neighbour. Among five of their six endpoints two matching edges are complete and the fifth vertex is the forbidden choice just described. This would force its mate. Therefore in the empty-intersection case **$r\ge8$** by (1).

There is also a simultaneous return test. For each nonempty group $X_{if}$ of vertices with the same $i,f$ as above, define $Y_{if}$ by the following union. For each $j'\ne i$ and each independent pair $p,q$ on the two matching edges indexed outside $\{i,j'\}$, both avoiding $f$ (meaning neither equals $f$), include
$$
 T_{j'}-(N_R(p)\cup N_R(q)).
$$
Every vertex of $X_{if}$ sees **every** vertex of $Y_{if}$. Otherwise the two vertices and $p,q$ give an independent transversal. A repeated representative only makes the selection smaller. In particular the sets are disjoint, and $f\in Y_{if}$ by using a triple containing $f$. For $j'=j$, even every point of $T_j$ with at most one contact on $e_k\cup e_l$ belongs to $Y_{if}$.

For $a=|X_{if}|$ and $y=|Y_{if}|$, the common neighbourhood gives
$$
 1+\Delta_a \le |N_G[X_{if}]|
                 \le a+y+a(C-y).                                \tag{3}
$$
The left side follows by deleting the closed neighbourhood and returning $X_{if}$, which is safe as a subset of the original top. The right side counts common contacts just once. The same test applies to any nonempty subset of this group and to any safe subset of the opposite side with the roles reversed. The complete join also forces at least one shore to be independent by $K_4$ exclusion. For several groups whose union is safe, count the actual union of their closed neighbourhoods before charging the joint return. For instance groups in one $T_i$ always qualify. These tests do not assume separate choices of compatible rows.

## 3. The first equality graph

Suppose $s+2r=12$. Then $K$ has ten edges, $h=b=g=0$, and all eight endpoints have degree $C$ in $G$. In particular **no vertex outside $K$ other than $v$ sees three endpoints**, and all contacts of $K$ other than $v$ lie in $U$. Every vertex of $U-K$ has one or two contacts.

In the pentagon proof of §1, the two neighbours of $z$ have respectively two and one contacts with the pentagon. The three contacts are distinct and the missed two adjacent. Therefore on the three consecutive covered positions the outside positions go to the same neighbour and the middle to the other. This determines $K$. It is a square on the four degree-three vertices, with a separate three-edge path joining each pair of opposite corners. The internal vertices of these paths have degree two.

A perfect matching takes either the middle edge of a path or both its end edges. If it took the middle on just one path the remaining two opposite corners could not match. Hence the following two placements exhaust the possibilities up to symmetry. In both tables $e_0=01,e_1=23,e_2=45,e_3=67$. Strings of digits denote sets of individual endpoint labels.

**Placement A.** Take the two middle edges and a matching of the square. The square is $4,5,6,7$ in cyclic order and the paths are $4,0,1,6$ and $5,2,3,7$.

| Omitted list | Independent triples on the others | Compulsory endpoints |
|---|---|---|
|0|246, 346|4, 6|
|1|057, 157|5, 7|
|2|026, 027, 036, 127|none|
|3|035, 124, 134, 135|none|

**Placement B.** Take both end edges on both paths. The square is $0,2,7,4$ in cyclic order and the paths are $0,1,6,7$ and $2,3,5,4$.

| Omitted list | Independent triples on the others | Compulsory endpoints |
|---|---|---|
|0|246, 256, 346|6|
|1|056, 057, 157|5|
|2|036, 037, 137|3|
|3|124, 125, 134|1|

Each table follows by taking one endpoint of each indicated pair and discarding selections with an adjacency. In A all one-contact vertices must belong to the first two tops. In B there is just one possible contact per top. In either case there are at most four groups $X_{if}$. If the tops are disjoint some group has at least three vertices, so (3) tests an actual common set of contacts. No assumption of disjoint tops was needed for the tables.

## 4. Descent in placement B unless there is additional support

Call an edge of $L$ supported if it has a common neighbour in $R$, and weak otherwise. Take the graph $L^+$ of supported edges on the marked neighbours of $v$, retaining isolated vertices. **No component of $L^+$ can be bipartite.** For completeness, sign just the spokes from $v$ into such a component according to its two shores. Every supported link edge touching those spokes has opposite spoke signs. For each weak link edge touching a signed spoke, sign the edge itself to supply a missing sign if needed. This affects no other triangle since its only witness is $v$. All touched triangles are now split. Erase one nonempty sign class. Every damaged triangle retains a bare edge of the opposite sign, so all safe selections lift, and marks strictly decrease. This is the partial-signing argument of [111](../111-synthesis/Domains.md) with the weak edges kept explicit.

In placement B at equality each of the four square edges $02,27,74,40$ is weak. Indeed a surviving witness in $R$ lies outside $K$ by triangle freedom of the link. By $b=h=0$ it lies in $U-K$ and its two contacts are exactly the endpoints of that square edge. But for **every** row of table B and **each** square edge there is a triple avoiding both endpoints. Whichever top contains the witness, this contradicts domination. Consequently $L^+[K]$ is a subgraph of two disjoint paths.

If there are no additional marked neighbours of $v$, partial signing pays. With just one additional marked neighbour $w$, it sees at most two vertices of $K$. If all its supported contacts are on one path, the other path contains a bipartite component. If the contacts split over the paths, adding $w$ to the forest creates no cycle. Either way there is descent. Thus
$$
 \boxed{\deg_{\rm marked}(v)\ge10\quad\text{in placement B at equality}.}
$$
Each path must have a supported exit, and every component after including the exits must contain an odd cycle. A bare neighbour cannot supply an exit.

There is a quantitative version even without equality whenever $K$ has placement B. Let $q$ count supported square edges. A vertex of $U-K$ witnessing such an edge must have $d(x)\ge3$ by the same table. On the square its contacts induce at most $2(d(x)-2)$ edges for $d(x)\ge3$. A vertex outside $U\cup\{v\}$ can account for at most $d(x)$ edges of the square. Counting witnesses without requiring them to be distinct gives
$$
 q\le2h+b,\qquad
 s+2r\ge 12+g+\lceil q/2\rceil.                                 \tag{4}
$$
For at most nine marked neighbours, either a supported square edge exists or the additional vertex has at least three contacts on $K$ (otherwise the forest argument applies). In either event $s+2r\ge13$.

## 5. Ownership of additional contacts at equality

There are two different tests on a point $w$ outside $K$ other than $v$ with a contact in $K$. It lies in $U-K$. Its contact set must hit every triple of each row to which it belongs. If $w$ is in the link, its contacts must also be independent. If it witnesses an edge of $K$, its contacts are exactly that adjacent pair.

In A, every surviving witness of $04$ or $16$ belongs solely to $T_0$ among these four tops, and every surviving witness of $25$ or $37$ belongs solely to $T_1$. This follows by testing those adjacent pairs against the rows. For instance $04$ hits row zero via $4$, and misses $157,127,135$ in the other rows. Also no point of $T_2-K$ sees $4$ or $5$, since the other contact would have to be compulsory in row two. The same holds for $T_3-K$ and $6,7$.

For a link vertex $w$ outside $K$ in $T_i$ seeing an endpoint of $e_i$, the complete possibilities for its contacts in $K$ are

| Placement | $i=0$ | $i=1$ | $i=2$ | $i=3$ |
|---|---|---|---|---|
| A | 06 or 14 | 27 or 35 | none | none |
| B | 06 | 25 | 34 | 17 |

Indeed the second contact must be compulsory and nonadjacent to the first. In every case changing the chosen edge to the one through $w$ replaces a degree-two endpoint by a vertex with exactly the same neighbours on the retained seven. This conclusion concerns the induced pattern only. Full degree in $G$ does not transfer.

In B there is also a constraint on an alternative trace edge entirely outside $K$. One of its ends must see both opposite corners $2,4$ for lists zero and three, or both $0,7$ for lists one and two. For example in row zero the contacts of the two ends are disjoint by triangle freedom in the link. One end therefore misses $6$. To hit $246,256,346$ without $6$ takes one of $23,24,45$, of which only $24$ is independent. The other rows follow by the symmetries of the two paths and square. This tests alternatives on the original eight ends without assuming equality again after a change.

## 6. The sharp witnesses and what remains

In placement A with exactly eight marked neighbours, some three-edge path must be supported throughout, together with a two-edge route between its opposite corners in the square. Indeed an odd cycle in $L^+$ then lies in $K$. A cycle using no path is even, and using both entire paths uses all eight vertices. With one path it must close through two square edges. In particular at least two of the four nonmatching path-end edges are supported. In placement B at equality the necessary exits instead lie outside $K$.

For every supported link edge $xy$, full sharpness gives an additional labelled test. A witness $P+v+x+y$ for the original triangle leaves an intrinsic top $P+x+y$ in $R$, since $xy$ has a surviving tip and no other selected edge can lose its only witness at $v$. **Its induced link trace has exactly the one edge $xy$.** Thus different supported edges supply distinct tops. Each component of $L^+$ contains a cycle and hence has at least as many edges as vertices. Consequently there are at least $\deg_{\rm marked}(v)$ distinct such tops, at least eight in A and ten in B at equality. At most four can be the original lists, since each original list contains a matching edge. These tops need not belong to the same minimal four-list family. One cannot simply substitute a new top for a member and presume it remains insoluble.

The first numerical equality still open here is $s+2r=12$, with the two placements and restrictions above. For instance the disjoint version of A requires twelve one-contact points confined to the first two tops, no exterior incidence beyond the four tops and the pivot, eight full degrees, the complete joins of §2 and all the separator prices. At eight marked neighbours it also requires the supported odd cycle and its sharp tops. These are necessary conditions, not a construction. Higher values of (1) and larger minimal list families are not excluded. The failed assigned-row test by itself does not settle arbitrary paid rewiring or the unrestricted comparison.
