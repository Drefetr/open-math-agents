# Bridge consequences of the four-point construction

The implications below are paper proofs. [Four.lean](Four.lean) checks the local replacement used in the first step. Numbers 37–44 refer to the pinned reports in the synthesis. Write $M=M_3$. The input from 39, **Balanced** (B) and its $p=1$ case, is
$$
 M(p+q)\ge M(p)+M(q)+p+1\quad(1\le p\le q,\ q\ge3),
 \qquad M(q+1)\ge M(q)+4\quad(q\ge3).
$$
In particular the consecutive difference used below is a consequence of a construction. No estimate on the size of a large Ramsey number is needed.

## 1. A budget for deleting sets

For $1\le j\le C-3$ put
$$
 g_C(j)=4j+\max\{0,\min(j,C-j)-3\}.
$$
Then $M(C)-M(C-j)\ge g_C(j)$. Iteration gives $4j$. If both parts are at least three, apply (B) on the two parts and use $M(j)\ge4j-4$. The last bound follows by iteration from the eight-cycle with antipodes joined at cap three. It has no triangle, and each independent four-set on the cycle includes an antipodal pair.

We can strengthen this by substituting explicit small graphs in (B). Whenever $C-j\ge3$, replace $g_C(j)$ by the maximum of its displayed value and
$$
 L(j)+\min(j,C-j)+1,
$$
where $L(j)$ is any proved lower order at cap $j$. We use 13 at four from [Folding, Credit §2](../../Folding/Credit.md) and 35 at eight from [the projection graph](Eight.md#2-finite-projection-lemma). In particular take $g_C(4)=18$ for $C\ge8$, $g_C(8)=44$ for $C\ge16$. No exact small Ramsey number is used.

The following observation will pay for changes of order. Suppose $n$ is the desired order and a triangle-free graph on $n-l$ points has independence at most $C-j$. If $l\le g_C(j)$ the desired comparison follows. In a failure at $n=M(C)+1$, equality $l=g_C(j)+1$ makes that smaller graph extremal and forces equality in the difference bound. Its independence is exactly $C-j$ and **every** independent row misses a maximum. Either strict slack or an independent row hitting every maximum would allow one more point. Thus equality gives trace restrictions even if the original labels are subsequently discarded.

## 2. Two distinct minimizations

For the general target take the least failing cap, order $n=M(C)+1$, then minimize the number of marked edges and maximize the number of bare edges among all K₄-free hosts of this order and safe cap at most $C$. This uses intrinsic restriction as in 37. In particular $C\ge8$ by the small-link argument of 39, Interface §2.

To study failures admitting a signing after deleting a single point one may **instead** perform all three minimizations in the hereditary class with this property, including colourable hosts. Intrinsic and frozen signability agree upon deleting the point, since newly bare edges occur in no remaining triangle. Edge erasures, bare insertions and the bare batches of 38 §1 preserve the class. Indeed every triangle of the new graph was already present on unchanged labels. Restrict the old signing after the same deletion, dropping unused signs and leaving any new bare edges unsigned. If the deleted point itself was replaced, the old surviving triangles are already split. Thus the incidence, peeling and private-witness necessities of 37 and 38 hold in this second optimization as well. The bare batch criterion on a recomputed remainder $J$ still requires independent rows in the **entire** $J$. For two rows both must hit every intrinsic top, and either be disjoint (join their sites) or together hit every intrinsic near (leave the sites nonadjacent).

A general minimizer need not have deletion distance one. Conversely the distance-one induction does not automatically cover the new hosts made by installing rows that create triangles, as in the forests of 37, Six. Use unrestricted smaller-cap induction for those unless class membership is separately established. Induced smaller graphs and triangle-free comparisons are legitimate in either setting.

## 3. Very few low-degree vertices at distance one

Suppose $G$ is K₄-free with safe cap $C$, $G-r$ admits a good signing and the full comparison fails. Put $F=V(G)-r$. For either side $H$ of **any** such signing, $|F|=M(C)$ by failure and the side upper bound. The following extremal graph argument applies equally to any triangle-free comparison of this order at cap $C$, including after any further cap-preserving edits.

For any independent $j$-set $I$ with $j\le C-3$,
$$
                    |N_H[I]|\ \ge\ g_C(j).                       \tag{1}
$$
Outside the union of closed neighbourhoods one can append all of $I$. Apply §1 with $n=M(C)+1$ and loss $1+|N_H[I]|$. Consequently at $C\ge8$:

* Every degree is at least three. A degree-three vertex forces $M(C)-M(C-1)=4$ and its closed-neighbourhood complement is extremal of cap $C-1$. In particular the degree-two hypothesis of 40 §7 is excluded outright.
* Two nonadjacent degree-three vertices cannot have a common neighbour by $g_C(2)=8$. Thus the degree-three subgraph has maximum degree one, since two neighbours of any point are nonadjacent. It has **at most three components and at most six vertices**, since four independent degree-three vertices would cost at most 16 and $g_C(4)=18$.
* An independent quadruple with three of degree three has fourth degree at least five. At equality their closed neighbourhoods are disjoint. The same disjointness holds for an independent quadruple of degrees $3,3,4,4$.

There is a signed strengthening. If $xy$ is a retained **marked** edge, let $Z_{xy}$ consist of its private centres in the sense of 40, i.e. $z\in F$ for which $xyz$ is a host triangle and $xz,yz$ are both omitted from $H$. Outside
$$
                  N_H[x]\cup N_H[y]\cup Z_{xy}
$$
an independent set of $H$ can take $x,y$ safely in $G$. The pair is marked. A host triangle through just one of them would be wholly omitted, and a triangle through both needs a private centre. The displayed set has size $d_H(x)+d_H(y)+|Z_{xy}|$ by triangle-freeness and the definition of $Z_{xy}$. Hence
$$
              d_H(x)+d_H(y)+|Z_{xy}|\ge8.                       \tag{2}
$$
In particular an adjacent degree-three pair joined by a marked edge requires at least **two** private centres, even without any optimality of the signing. At equality the complement is an extremizer for $C-2$. These centres in a signed side and the private $(C+1)$-sets of 37 are different objects.

### A common degree-three vertex

Further suppose the host minimizes marks as in §2 and $x\in F$ has degree three on **both** sides of some signing. Then $x$ is incident only to bare edges in the full host. Here is a proof giving a useful extra restriction.

Let $b$ count bare contacts of $x$ in $F$, $W$ its marked neighbours there and $L=G[W]$. On $F-x$ take either side $J$ of **any** good signing, even if it was chosen anew. If $A$ covers the edges of $L$ omitted from $J$, an independent set after removing $A$ and the $b$ bare contacts can take $x$ safely. Thus
$$
                    b+|A|\ge3.                                 \tag{3}
$$
Indeed the remaining order is $M(C)-1-b-|A|$ at cap $C-1$. Before applying (3) one can add any omitted rim edges to $J$ whose ends have no common $J$-neighbour. They work simultaneously since no triangle uses two edges of $L$. This includes every rim edge thin in the full host, which has no remaining common neighbour. The resulting independent sets are still ambient-safe.

If $b=0$, then $|W|\ge7$. Otherwise a bipartite $L$ permits splitting $x$ into two adjacent sites on the two shores as in 40 §2, gaining one. More explicitly every independent $C$-set off $x$ must contain a link edge and so meets both shores. A nonbipartite $L$ on at most six points is a pentagon with at most one extra point seeing at most two vertices on it. Therefore it has at most seven edges. By (3) both colours have cover number at least three, so each has three or four edges. Each colour is then a forest or a four-cycle with isolates, hence bipartite. Each contains a matching of size three by the bipartite matching theorem (or remove a leaf with its neighbour and induct on the forest, since the four-cycle case has cover size two). The two disjoint perfect matchings give a six-cycle. Any seventh edge gives a triangle or preserves bipartiteness, impossible. This argument for $b=0$ required no minimization.

Now $2b+|W|=6$. For $b=1$ the full host has at most five marked contacts at $x$. By 37, Incidence §4 every marked vertex survives peeling with at least five surviving neighbours in a nonbipartite link. Hence there are exactly five, including $r$, and the full link is a pentagon. Its restriction to $W$ is a four-vertex path. Some orientation omits at most one of its three edges, violating (3). For $b=2$ the full host would have at most three marked contacts, again impossible. For $b=3$ it has at most one, so it has none. Thus the one-bare alternating square of the earlier terminal analysis cannot occur as this common vertex in a minimum-marked distance-one failure. This does not exclude that local pattern on arbitrary signed hosts.

## 4. Which point can be the signing deletion?

In a noncolourable host choose any inclusion-minimal noncolourable edge subgraph $Q$, suppressing isolates. Every signing-deletion root $r$ lies in **every** such $Q$. Every edge in $Q$ belongs to at least two triangles there. Otherwise a signing off the edge extends by choosing its sign, contradicting noncolourability. Thus $Q$ survives the entire peeling of 37. Every $v$ of $Q$ has degree at least eight, since $Q-v$ is signable and on at most seven points the link becomes bipartite after deleting at most one edge by 39, Interface §2. Assign spokes by shores, flipping them if necessary to pay the omitted edge. Also the link has at least ten edges by the at-most-ten-clause argument of 44, Links §1, applied to a minimal inconsistent subformula after signing $Q-v$. In particular the third point of a thin edge with only six thick neighbours cannot be $r$.

Here are sharper consequences for that particular configuration in a minimum-marked failure. Use 37's notation at its third point $z$. The six thick neighbours induce the pentagon $012340$ and $05,52$, with $52$ thin. The $t$ thin spokes have leaf endpoints in the link and $b$ other neighbours are bare. Write $\Delta=M(C)-M(C-1)\ge4$.

* In either optimization, $\Delta\le b+3+t$ by 37 (5), so $b+t\ge1$. With unrestricted induction the forest bounds of 37, Six §3 now require $c(A')\ge2$ and both $c(A'\cup\{5\}),c(A\cup\{2,5\})\ge3$. In particular connectivity of $A'$ alone is impossible, regardless of the four-cycle test.
* At distance one, if $b=0,t=1$, then $r$ is not adjacent to $z$. Otherwise $z$ has at most six old marked neighbours and no old bare neighbour, excluded by §3.
* At distance one, if $b=1,t=0$, necessarily $\Delta=4$. The root cannot be the bare neighbour by the same argument. Nor can it be $0,2,3$. Indeed for $x=z$ in (3), add $52$ to the chosen side whenever it survives and is absent. Only the signed edges of $012340$ and $05$ off $r$ then need covering. Both colours require cover number at least two. Removing $0$ leaves only three edges. Removing either $2$ or $3$ leaves four, three incident to $0$, so they cannot split into two matchings. For $r=1$ or $4$ the four remaining edges must alternate on the resulting path.

These are necessary conditions. They do not exclude the general six-neighbour case or force a colourable one-vertex remainder.

## 5. From several actual roots to a comparison without preserving a side

Let $D$ be $d$ independent vertices of $G$ with $F=V(G)-D$ signed using ambient markings. No walk, removable clause, pair premise or minimizing host is needed. Choose $\varnothing\ne J\subseteq D$, $j=|J|\le C-3$. Start with an old side $H$ on $F$. Take $X\subseteq F$ containing all the bare contacts of $J$ and covering in each root link all edges omitted from $H$. A single vertex in $X$ can pay many roots. One may also make a fresh signing on $F-X$ if all the surviving link edges in question are retained.

Optionally restore $k$ of the other $d-j$ roots by extending this signing on $F-X$ over them. This is permitted whenever the remaining spoke formulas are satisfiable separately, since the roots are independent. For example, with the original signing restricted, one point of $X$ in each of their clause supports suffices under individual clause removability. Let $T$ denote the resulting side of order $n-d-|X|+k$.

Every independent set of $T$ can take **all** of $J$ in ambient safety. Bare contacts are gone, surviving link edges are retained and no triangle uses two roots. Hence
$$
              d+|X|-k\le g_C(j)                                  \tag{4}
$$
suffices by §1. This permits changing the whole graph. No relationship between independent sets and original safe sets after that final change is required.

**A joint improvement.** One can regain $f$ more points before (4), decreasing its left side by $f$. For each $a\in J$ choose any group $D_a\subseteq X$ of bare neighbours of $a$ that have **no** contact to any other root of $J$. The groups are disjoint. Each is independent in $G$. Draw a forest on each group. To a forest edge $e=uv$ assign the row
$$
                      R_e=(N_G(u)\cup N_G(v))\cap V(T).
$$
Require each row independent in $T$. Use all $f$ forest edges as sites. Join two sites when a host edge runs between their endpoint sets. Require the resulting site graph triangle-free and the corresponding rows disjoint on site edges. These are simultaneous checks. For just one group the site graph is empty. When the same signing extends back over the group vertices, one may replace $N_G$ by neighbourhoods on that extended side and also test the conflicts between endpoints on that side.

The new graph is triangle-free. If an independent set uses $m>0$ sites in $l$ groups, it can insert at least $m+l$ distinct old endpoints into its $T$ part, since nonempty forests have more vertices than edges. These endpoints are jointly independent and have no contact to that old part in the host, or together form a side-independent set with it in the extended-side version. Now add the $j-l$ roots outside those groups. No returned endpoint sees any of them, and no earlier conflict has changed. This gives an ambient-safe set larger by at least $j$ than the selected set. The case $m=0$ was proved above. Thus the cap remains at most $C-j$ as required. This construction uses a separate unit of surplus for each group actually selected.

**Common ten-clause link.** Take $d=j=3$, $C\ge8$. Here $g_C(3)=12$. If the three signed links agree, their common support is disjoint from the union $B$ of all three bare neighbourhoods. Put $X=B\cup A$ with $A$ a minimum opposite-colour cover. Its size $q=|A|$ on either orientation follows from 44, Links §1:

| Common link | Opposite graph up to isolates | $q$ | Sufficient $\lvert B\rvert-f$ |
|---|---|---:|---:|
| Pentagons with one common point | two-edge path and three disjoint edges | 4 | $\le5$ |
| Four paths | two two-edge paths and one disjoint edge | 3 | $\le6$ |
| Short matching | two two-edge paths and one disjoint edge | 3 | $\le6$ |
| Long matching | three-edge path and two disjoint edges | 4 | $\le5$ |

In the long matching row the three-edge path uses the short hub edge in that colour. These counts also follow immediately by alternating along each compressed path. Thus (4) plus the forest test proves an unrestricted comparison on genuine classes of the two-edit question even if no prescribed edit theorem is available.

At the first uncovered cost $|B|+q=10$, failure at order $M(C)+1$ forces $M(C)-M(C-3)=12$, hence each of the last three gaps equals four. For **every** choice of side and minimum cover the graph $H-X$ is extremal at cap $C-3$. In particular any two distinct bare contacts exclusive to one root must be joined by a length-three path in that side with both intermediate points outside $X$. Otherwise their side rows have independent union and a single forest edge pays the deficit. This statement does not presume a common signing for different candidate comparisons, and no conclusion about the optimal edit cost follows from the order bound.

## 6. Tight small losses have no cheap intrinsic hits

There is a useful way to reuse 38 on any residual **host**, without treating a smaller-cap comparison as a signing. In either optimization of §2 let $Q$ be a K₄-free graph of safe cap $p<C$ and order $M(p)-\delta$ with $\delta\ge0$, in the chosen class. If $p\ge4$, deleting any set of fewer than $4-\delta$ labels leaves an intrinsically safe $p$-set. Indeed the remaining order exceeds $M(p-1)$ and the chosen class is hereditary. Such a set also avoids the deletion as a safe set in $Q$. Thus when a rank drop uses up its full order allowance, a row hitting all tops needs at least four labels. When $Q$ is induced, the bound survives even the strengthened test that recomputes marks after the additional deletions.

For example at a weak triangle with a vertex $s$ of marked degree six, 38, Links/Weak §§1–3 label the six neighbours by a pentagon $012340$ and $05$, with the extra weak edge $25$ exactly in the third-vertex case. If $b(s)=1$ then $\Delta=4$ by 38 and (B). Delete $s$, its bare neighbour, and $0,2,3$. On the remainder any intrinsic safe set can take $s$ in the original host, since the retained neighbours $1,4,5$ are independent. Its order is $M(C-1)$. Thus even after any three more deletions a safe $(C-1)$-set survives. These sets impose demands on both trimmed graphs of 38. Concretely, restore either 2 or 3, keeping all other deletions of the first step. The resulting graph has order $M(C-1)+1$. Its only remaining possible obstruction to returning $s$ is respectively $12$ or $34$, since any retained $25$ is now bare. Each intrinsic $C$-set there contains the required edge. No partial signing can touch it, by orienting it to become bare as in [Six §2](Six.md). Thus each of the two graphs is noncolourable and every signing-deletion vertex of the host lies in both. In particular it is outside the bare neighbourhood of $s$ and outside $\{s,0,2,3\}$.

The common graph on the exterior with $1,4,5$ has a further **two-row restriction**. For each label $y$ delete it from this graph and recompute the marks. If two independent rows in the resulting host each hit all intrinsic $(C-1)$-sets, they intersect and together miss some intrinsic $(C-2)$-set. Otherwise the two-site test of 38 adds two labels to those left, preserving cap $C-1$ and exceeding $M(C-1)$. This smaller-cap contradiction works in either optimization by §2. Thus even a single common label may be discarded when testing a repair with two bare rows. The statement does not require the core on the remaining labels to be signable.
