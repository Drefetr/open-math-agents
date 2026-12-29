# 90 · Exposed paths, critical sets and two witness rows

**The full path implication remains open.** There is an exact obstruction for the two six-site copies with the original exterior rows. There is also a sufficient repair for the requested general bound, and a different balanced construction that **forces** exposed paths if the bound fails.

All graphs in §§1–5 are finite, simple and triangle-free. Cap $p$ means $\alpha\le p$. Write $M(p)$ for the greatest order at that cap. For an edge $cd$ of a graph $J$ put
$$
 E=J-\{c,d\},\quad L=N(c)-\{d\},\quad D=N(d)-\{c\},\quad
 T=V(E)\setminus(L\cup D).
$$
Write $\mathcal I_{cd}$ for all independent $(p-1)$-sets in $T$ at the stated cap. These are exactly the sets which, with $c,d$, would violate the cap after erasing $cd$. Call the edge critical when the family is nonempty. For $z\in L\cup D$, $R_z=N(z)\cap T$ is independent and hits the entire family. A missed member could take $z$ and the opposite endpoint.

**Results for synthesis.**

1. Suppose $p\ge2$ and a cap-$p$ graph $P$ exposes an induced path $a b c d$ with $p-2$ independent anchors missing all four vertices. If two independent rows as in §1 cover the critical sets of $bc$, then
   $$
   M(p+q+1)\ \ge\ |P|+M(q)+p+6\qquad(q\ge\max(3,p-1)).
   \tag{1}
   $$
   In particular it suffices that either $abc$ or $bcd$ belongs to no pentagon. For the **unchanged** construction of [65 §3](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md) with this path substituted, the cap holds **if and only if** $bc$ is noncritical. This obstruction survives changing all edges among the twelve sites subject to triangle freedom and the intersection condition in §2.
2. In **any** cap-$p$ graph $J$, suppose some critical edge admits two disjoint independent subsets $R,S\subseteq T$ each meeting every member of $\mathcal I_{cd}$ at least twice. Then
   $$
   M(2p+1)\ \ge\ 2|J|+p+6. \tag{2}
   $$
   This needs only two witness rows in place of four. Sections 3–4 allow single contacts, a permuted matching, and different input graphs. The test on the simultaneous five-site requests is exact.
3. Let $p\ge 4$, $m=M(p)$ and suppose $M(2p+1)<2m+p+6$. In any edge-minimal extremizer at $p$, **at each edge one can choose an endpoint so that every two-edge path through that endpoint using the edge lies on a pentagon**. Each edge of any four-cycle is an end edge of an exposed path using the next edge of the cycle on one side or the other. Some maximum has exactly two swaps. Thus a proof of (1) just for $q=p$ and the paths arising from disjoint witness rows would give the unconditional balanced bound. See §5 for a more local statement.

## 1. Repairing the middle edge

Use $L,D,T$ above at $bc$ in $P$, so $a\in L$ and $d\in D$. Let $X\subseteq T$ be the $p-2$ anchors. Suppose $U,V\subseteq T\setminus X$ are independent, $U$ anticomplete to $L$ and $V$ anticomplete to $D$. Erase $bc$ and give $b$ the additional row $U$ and $c$ the additional row $V$. Each new neighbourhood is independent. Overlap of $U,V$ is harmless because the middle vertices are now nonadjacent. The cap holds exactly when
$$
            (U\cup V)\cap Y\ne\varnothing\quad(Y\in\mathcal I_{bc}). \tag{3}
$$
Indeed any new violation must take both ends, and the other $p-1$ points of a violating $(p+1)$-set are precisely a missed $Y$. The resulting graph still has $X$ and now exposes two induced edges $ab,cd$. Apply 65 §3 to this very graph. The short proof is recalled in §2.

A canonical choice, with $N(A)$ the union of open neighbourhoods, is
$$
 U=(N(d)\cap T)\setminus N(L),\qquad
 V=(N(a)\cap T)\setminus N(D).
$$
These are independent subsets of neighbourhoods and miss $X$. Every $Y$ hits both $N(a)$ and $N(d)$ by the witness rule. If (3) fails, **one and the same** $Y$ has every $t\in Y\cap N(d)$ adjacent to some $\ell\in L$, giving the pentagon $d,c,b,\ell,t$. Every $t\in Y\cap N(a)$ similarly gives $a,b,c,h,t$ with $h\in D$. This proves the first pentagon test. All these cycles are induced by triangle freedom. For example every exposed path in a graph of girth at least six pays (1). The cycles $C_{2p+1}$ for $p\ge3$ give examples at every such cap by taking four consecutive vertices and alternating vertices on the remaining path after also omitting the two immediate outside neighbours. On the seven-cycle in the replay both rows work. On a pentagon with $p-2$ isolated anchors the fifth cycle vertex is forced in $Y$ and cannot be added to either row.

There is a broader exact test if one also changes old incidences at $b,c$. In $E=P-\{b,c\}$ take independent rows $L',D'$ disjoint from $X$, with $L'\cap\{a,d\}=\{a\}$, $D'\cap\{a,d\}=\{d\}$. The two new nonadjacent vertices on these rows give the required exposure at cap $p$ precisely when each row hits all independent $p$-sets of $E$ and the union hits all independent $(p-1)$-sets there. Split by taking zero, one or two new vertices. This test permits moving contacts between rows.

## 2. What the original twelve sites can and cannot do

Here and below, matching independent lists $x_j,y_j$ in two disjoint exteriors means adding $x_jy_j$ and independent points $f_j$ on the unions of the **pre-match** open neighbourhoods of their mates. This is triangle-free. No such neighbourhood sees any anchor of its own list. After setting sites aside and forgetting matching edges, a selected $f_j$ can be replaced by either unused mate. The matching guarantees at least one. All choices are compatible by independence of both lists.

For completeness take a least-edge extremizer $J$ at $q\ge3$. Use fresh letters $e,f$ for its exposed edge, $L,D,T$ for its two rows and remainder. Choose $z,w\in L\cup D$ with disjoint $R=R_z,S=R_w$ as in [39 §§1–3](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Balanced.md). Take the other two points of a four-cycle through the edge, or in the absence of a four-cycle take two other neighbours of a vertex of degree at least three. Such a vertex exists since paths and triangle-free cycles have independence at least two fifths of order, while $M(q)\ge 8+4(q-3)>5q/2$ by the eight-cycle with antipodes and the four-point step. The cycle has no independent four since both alternating sets contain antipodes. Every edge of $J$ is critical by minimality. The four-point step used here is the established bound $M(k+1)\ge M(k)+4$ for $k\ge3$ from 39 and the verified merge recorded in 77. Hence there are $q-1$ independent anchors in $T$.

Keep $E=J-\{e,f\}$. Add adjacent $r,s$ on $R,S$. For counting in $J^+$ add two disjoint edges $u_i v_i$ on the rows
$$
 L_0=L+r,\quad D_0=D+s,\qquad L_1=L+s,\quad D_1=D+r .
$$
Here $+$ in a row inserts a point. These additions are triangle-free by independence and disjointness at each edge. The six extra points have independence three. Any independent pair excludes at least one of $L,D$ and recovers an endpoint in $J$. The only triples $r v_0 u_1,s u_0 v_1$ exclude both and respectively $R,S$, recovering two by the witness rule. Thus $\alpha(J^+)\le q+1$.

Orient the two left edges as $(a_i,b_i)$ in either order within $ab,cd$, with retained rows $A_i,B_i$ on $P-\{a,b,c,d\}$. Match the $p-2$ anchors $X$ to as many of the $q-1$ anchors on the right in $E+r+s$. Use neighbourhoods including contacts to $r,s$. Write $X_R,X_S$ for mates of right anchors in $R,S$. In place of both left edges and both $u_i v_i$ install these two copies, with no contacts to the $f_j$.

| Site | Left | Right | Within copy |
|---|---|---|---|
| 0 | $A_i$ | $R$ | 125 |
| 1 | $B_i$ | $S$ | 034 |
| 2 | $X_S$ | $L_i$ | 03 |
| 3 | $X_R$ | $D_i$ | 12 |
| 4 | $A_i$ | $L_i$ | 15 |
| 5 | $B_i$ | $D_i$ | 04 |

Use cross matching $(0,3),(1,2),(2,0),(3,1)$ from copy zero to one. Site rows are independent because one column avoids its matched anchors. Adjacent rows within a copy are disjoint by the endpoint edge, $L_i\cap D_i=R\cap S=\varnothing$, $R,S\subseteq T$ and the anchor exclusions. Each matched cross edge puts an endpoint row against anchors and a right endpoint row against $R$ or $S$. There is no assumption of disjointness between exterior rows of nonadjacent path vertices. The bipartite copies and cross matching make no site triangle. Order is $(|P|-4)+M(q)+(p-2)+12$.

**Choosing endpoints first.** In one copy a singleton supplies at least one endpoint row. An independent pair supplies both a left and a right row since $23$ and $01$ are edges. The only triples are $034,125$. No two triples coexist by the cross matching. With two induced left edges this pays all selections. Without a triple, refill freely and restore the indicated endpoints, at most one per edge. With $034$ in either copy the old selection misses $L,D,r,s,R,X_R$. Refill every selected $f_j$ with $y_j\in R$ to the unused $x_j$, and the rest freely. Take $r,v_0,u_1$ on the right and the indicated left endpoint, plus a left endpoint in the other copy if its selection has size two. For $125$ use $S,X_S$ and $s,u_0,v_1$. All these comparisons are in the disjoint union with $J^+$. This proves (1) after (3).

**Complete split for the path.** Let $B$ be the set of path letters supplied by the selected sites. The legal left count is
$$
 [B\ne\varnothing]+[\text{some pair }ac,ad,bd\text{ is in }B].
$$
For the two-edge rule the second test also allows $bc$. Compute the right count before refilling. A selected right endpoint row excludes its two constituents. Mark $u_i,v_i$ as available when both constituents of their row are excluded. Mark $r$ as insertable if $r,s,R,X_R$ are all excluded, and similarly for $s,S,X_S$. Take the largest independent subset of these available points in the six-point graph in $J^+$. There is at most one redirect direction. Existing $r,s$ among old vertices stay counted there.

The table lists **all** independent selections exceeding these two counts combined, using only these guaranteed exclusions. Each has deficit one and $B=\{b,c\}$. A slash separates copies. The orientations are the ordered letters assigned to rows $A_i,B_i$. These are requests forced by the port rule, before using any extra information from an actual exterior.

~~~text
ab cd  1/0 1/03 1/04 15/0 35/0 15/03 15/04 15/34 25/24 25/34 35/03 35/04 35/24 35/34 125/34 15/034 35/034
ab dc  1/1 1/15 1/35 12/1 15/1 12/15 12/35 15/15 15/35 25/25 25/35 35/25 35/35 125/15 125/35 25/125
ba cd  0/0 0/04 0/24 03/0 04/0 03/04 03/24 04/04 04/24 24/24 24/34 34/24 34/34 034/04 034/24 34/034
ba dc  0/1 0/12 0/15 04/1 24/1 04/12 04/15 04/25 24/12 24/15 24/25 24/35 34/25 34/35 034/25 04/125 24/125
~~~

One paper enumeration is to take the product of the empty set, six singletons, $03,04,12,15,24,25,34,35$ and $034,125$ in the two copies, discard the four cross conflicts and apply the displayed counts. In particular no deficit outside $B=\{b,c\}$ is possible by the two-edge proof. If $bc$ is noncritical, deleting it already preserves cap, so the same construction works.

**Real obstruction.** Conversely choose $Y\in\mathcal I_{bc}$. It is outside the path, hits both outer endpoint rows and misses both internal rows. In particular $Y+b,Y+c$ are actual maxima of $P$. In each copy choose $24$ if the internal vertex uses $A_i$ and $35$ if it uses $B_i$. Choose all $q-1$ right anchors and $Y$, substituting $f_j$ for each matched left anchor in $Y$. No selected $f_j$ has an old neighbour selected, no left anchor remains, and no selected site sees a selected old vertex. This is an independent set of size
$$
                 (p-1)+(q-1)+4=p+q+2.
$$
The four sites have pairwise intersecting right rows whenever $L,D$ are nonempty. Within each pair the row is identical. Across copies the intersection contains $L,D,r$ or $s$. Thus **no triangle-free choice of site edges** can block it. Nonemptiness holds here since minimum degree is at least two at $q=3$ by $M(3)\ge8,M(2)\le5$ (on six vertices take three neighbours or a vertex with two nonadjacent non-neighbours), and at least three later by the four-point step, deleting a closed neighbourhood. This argument permits arbitrary rematching of the given anchors and arbitrary left anchor subsets on sites 2 and 3. It does not bound $M$ from above.

## 3. An eleven-site construction using two rows

This is a second, independent approach to the extra point. The internal graph comes from 65 §4. The row hypotheses and simultaneous argument change.

**Lemma for reuse.** Take triangle-free inputs $J_0,J_1$ of caps $2\le p\le q$ respectively. In each expose an edge $cd$, using local $E,L,D,T,\mathcal I$ as above at its own cap. Require disjoint independent $R,S\subseteq T$ and $H\subseteq S$ with $R,H$ each hitting all of $\mathcal I$ in that copy. Match independent lists of $p-1$ anchors from the two $T$'s. Write $x_j,y_j$ for their points. Assume the following.

* Matched mates agree on membership of $R$ and agree on membership of $S$.
* No matched pair lies in $H$ on both sides.

A point $x\in R$ is **a sole contact** if some $Y\in\mathcal I$ has $Y\cap R=\{x\}$. This refers to the whole family, independently of which anchors were matched. Then the graph below has cap $p+q+1$ **if and only if no pair matches two sole contacts**. In the positive case
$$
 M(p+q+1)\ge |J_0|+|J_1|+p+6. \tag{4}
$$

Match on the two exteriors $E$. Add eleven sites using the table, where $c,d$ stand for rows $L,D$ in that column. There are no edges from sites to matched refill points $f_j$.

| Site | Left | Right | Adjacent sites |
|---|---|---|---|
| 0 | $S$ | $d$ | 478 |
| 1 | $H$ | $H$ | 3489A |
| 2 | $c$ | $S$ | 489 |
| 3 | $c$ | $R$ | 167 |
| 4 | $d$ | $R$ | 0126 |
| 5 | $d$ | $d$ | 6A |
| 6 | $S$ | $c$ | 3459 |
| 7 | $d$ | $S$ | 039 |
| 8 | $R$ | $c$ | 012 |
| 9 | $R$ | $d$ | 1267 |
| A | $c$ | $c$ | 15 |

At each site the two rows are independent and there is no matching edge within them, using the second hypothesis at site 1. On every site edge the entries in each column are distinct even with $H$ identified with $S$. The four classes $L,D,R,S$ are disjoint within each column. Site neighbourhoods in the last column are independent. Together with the matching argument this proves triangle freedom. The order is $|J_0|+|J_1|-4+(p-1)+11$.

**Independent-set split.** Take the selected site set $F$ and let
$$
 h=1+[\text{left column of }F\text{ contains }c\text{ or }d]
      +[\text{right column of }F\text{ contains }c\text{ or }d].
$$
An arbitrary refill preserves the missed endpoint rows since anchors are in $T$. Each counted column therefore costs one unit of its original cap by restoring an endpoint. This suffices for $|F|\le h$.

For $|F|=h+1$ use the following complete list. Each line has both $c,d$ in its requested column. The indicated row is present in **both** columns, with $H$ allowed for $S$ in the requested column only.

| Request | Site sets |
|---|---|
| Left $R$ | 0359, 3459, 3489, 3589, 349A, 3458, 348A, 478A, 489A |
| Left $S$ | 1267, 267A, 678A, 0125, 0235, 127, 1257 |
| Right $R$ | 039A, 389A, 4578, 4589 |
| Right $S$ | 016, 0126, 023A, 026A |

For a request with row $W=R$ or $S$, refill every selected $f_j$ on a $W$ pair to the opposite column. Its mate is unused by the full $W$ entry there. Refill freely elsewhere. Both endpoint rows and a transversal of $\mathcal I$ are now missed in the requested column. Thus the selection there has size at most its cap minus two. This uses only a size bound, so it works for arbitrary independent transversals. The other counted column still recovers one endpoint.

There are just two further sets, $34589,3489\mathrm A$. Both have $c,d,R$ in both columns. To reproduce the split by hand, start with the empty set and append successively larger non-neighbours of all previous entries. The counts in sizes zero through five are $1,11,37,48,22,2$. The sole site lacking either endpoint in both columns is 1. The only triples lacking endpoints in one column are 016 and 127. All four-sets occur in the table. [Path90.lean](Path90.lean) proves the complete logical split independently of the particular request assignments.

**The two simultaneous requests.** Leave out temporarily the $t$ selected $f_j$ whose mates are in $R$. Replace all other selected $f_j$ by unused mates. Let $\ell,r$ be the resulting counts in the two exteriors. Both sets are in $T$ and miss $R$, so
$$
 \ell\le p-2,\qquad r\le q-2.
$$
Both mates of each of the $t$ omitted points were excluded. We can put **all** $t$ on the left, or **all** on the right, giving
$$
 \ell+t\le p-1,\qquad r+t\le q-1.
$$
For $t=0$ the first two inequalities give $\ell+r+t\le p+q-4$. For $t\ge2$ add the latter two and subtract $t$. At $t=1$ at least one mate is not a sole contact. Putting the point on that side still leaves this side at most its cap minus two, since the added point is its only $R$ contact. This proves the same bound in all cases and pays five sites.

Conversely suppose $x_j,y_j$ are both sole contacts, witnessed by $Y_0,Y_1$ respectively. Take $Y_0-x_j,Y_1-y_j$ and $f_j$. Wherever both mates of another matched pair are present, replace the left one by its $f_i$. Independence of the two original sets ensures no new $f_i$ sees a retained vertex. This preserves both misses of $R$ and all endpoint misses. Add $34589$ for a total of $(p-2)+(q-2)+1+5=p+q+2$. This proves necessity for this graph.

## 4. Choosing rows and matching the two copies

Use two copies of the same input $J$ and match two copies of $I\in\mathcal I$. For a transversal $R$ write $B_R$ for the set of all sole contacts in §3. Put
$$
 \tau_I(S)=\min_{H\subseteq S\ \mathrm{hitting}\ \mathcal I}|H\cap I|.
$$
For given disjoint independent transversals $R,S$, sufficient tests are
$$
 2|I\cap B_R|\le |I\cap R|,\qquad 2\tau_I(S)\le |I\cap S|. \tag{5}
$$
Take a minimizing $H$ on both sides. Within $I\cap R$ interchange each sole contact with a different point outside $B_R$ in this class. Within $I\cap S$ interchange each point of $H$ with a different point outside $H$ there. Fix the rest. This realizes the two requirements simultaneously. Conversely each test is necessary for this choice of full rows and the matching restrictions of §3, by counting opposite mates, even if the two subrows $H$ are chosen separately.

Let $\mu_W=\min_{Y\in\mathcal I}|Y\cap W|$. If $\mu_R,\mu_S\ge2$, then $B_R$ is empty. Choose $I$ minimizing the $S$ count and $x\in I\cap S$. The row $H=(S\setminus I)\cup\{x\}$ still hits all critical sets since only $\mu_S-1$ points were removed. This proves (5), hence (2). No upper bound on $|I\cap R|$ is needed.

There is also a useful test with a singleton. Suppose $\mu_R\ge2$ and $I\cap S=\{x\}$. If some $y\in I\setminus(R\cup S)$ has no neighbour in $S$, use $S+y$ as full row and $H=S$, swapping $x,y$. More generally for **every** disjoint pair in a failure of (2), either some $S$ contact is single on a critical set or the same holds for $R$. If only $S$ has such a contact, then for every $I$ with a single $S$ contact,
$$
                 I\subseteq R\cup S\cup N(S). \tag{6}
$$
All these statements apply to actual witness rows $R_z$ as well as to independent supersets in $T$ satisfying the disjointness tests.

## 5. Forced paths and pentagons

The only numerical assumption in this section is
$$
 p\ge4,\quad m=M(p),\qquad M(2p+1)<2m+p+6. \tag{7}
$$
In any rank-$p$ extremizer, call an outside vertex with a unique neighbour in a maximum independent set a swap. Two swaps cannot have the same neighbour since they would be independent by triangle freedom and could replace that neighbour together. Two nonadjacent swaps therefore give the induced edges of 65 §3 with the other $p-2$ members as anchors. This contradicts (7) at $q=p$. Thus swaps on any maximum form a clique of size at most two.

At a critical edge $cd$ and $I\in\mathcal I_{cd}$ consider the maxima $I+c,I+d$. For any $z\in L\cup D$ a single contact $x\in I$ gives an exposed path. For example if $z\in L$, it is $d,c,z,x$ with anchors $I-x$. The maximum $I+d$ has swaps $c,z$. There is at most one such $z$ on each shore for this $I$. A vertex in $T\setminus I$ also sees at least two members of $I$, since zero is impossible and one would give a swap nonadjacent to $c$ on $I+d$.

**If all maxima have at most one swap**, every vertex outside $I+c+d$ therefore sees at least two members of $I$. As soon as some critical edge has a disjoint pair of witness rows this contradicts (2). In an edge-minimal extremizer all edges are critical, and a suitable edge always exists by the four-cycle or common-centre choice in §2. This proves the promised order contradiction under the one-swap hypothesis.

More locally, at **any** critical edge, two witnesses with disjoint outer rows force at least one of them to have a single contact on some critical set by §4. On a four-cycle use the adjacent other two vertices. The resulting exposed path starts with the chosen edge and continues around one corner of the cycle. By §1 each of the two consecutive length-two subpaths belongs to a pentagon, possibly different pentagons.

Finally take any $z\in L,w\in D$. If $R_z\cap R_w$ contains $t$, the cycle $z,c,d,w,t$ covers both corners. Otherwise the preceding singleton argument covers at least one of $z,c,d$ and $c,d,w$ by a pentagon. A missing corner on each shore is consequently impossible. This proves the one-end assertion for every critical edge. In particular an edge-minimal extremizer under (7) has every edge on a pentagon by the minimum degree bound. The two-swap conclusion also applies to any subgraph made edge-minimal at the same order and cap. No persistence on restoring deleted edges is used.

## 6. Comparison and hand-off to 94

In a finite $K_4$-free host an edge in no triangle is bare. A safe set contains no bare edge and no triangle. **Only here** import the least-failure reduction of [77](../77-synthesis/README.md), [Bridge §1](../77-synthesis/Bridge.md) and 65 §1 for the six listed crossing constraints, with smaller-cap comparison and the separator hypotheses there. Its residual has $p\ge10$, $C=2p+1$, $m=M(p)$ and
$$
 M(2p)=2m+p+1,\qquad M(2p+1)=2m+p+5,\qquad M(p+1)=m+4.
$$
Thus (7) holds. A positive instance of (1) at $q=p, |P|=m$ or (2) at $|J|=m$ alone pays the full order $2m+p+6$. No properties of host tops are transferred to a Ramsey extremizer. No five-point gap, signing or additional host optimization is assumed.

**First unresolved implication.** Does every such failure provide an edge and transversals passing (5), or an exposed path permitting the two replacement rows of §1? The proof forces a path in a least-edge extremizer and supplies simultaneous constraints on its middle-edge sets. It does not guarantee either repair. The original fixed rows already fail whenever the middle edge is critical, which includes all edges of that minimizer.

**To 94.** Add the two-transversal test and the forced paths on four-cycles to the balanced residual. For a missing pentagon corner $z,c,d$, every opposite $w\in D$ must have a singleton somewhere and satisfy (6) with $R=R_z,S=R_w$. Indeed $R_z$ cannot have a singleton by §1 and an intersection would itself complete the corner. Where both rows have singleton contacts, test (5) on the same matching set, varying the rows within $T$. The port obstruction concerns only the specified construction. The unrestricted Ramsey bound and six-constraint comparison remain open here.

## 7. Evidence and provenance

**Paper.** The graph constructions, comparison and structural results above are paper arguments. The [earlier limitation](../60-synthesis/Ports.md) is for a single two-endpoint replacement with four profile bounds. Here §1 changes a four-vertex exposure and §3 uses two exteriors with a joint count.

**Lean.** `Path90.erase_middle` is the exact cap equivalence (3) in a list model splitting on the two new endpoints. The triangle-free interpretation is on paper. `Path90.port_split` checks the eleven-site Boolean implication by kernel reduction, with the eleven Boolean arguments in order $0,\ldots,9,\mathrm A$. `Path90.simultaneous` proves the joint inequality given the four old-size bounds and the one-pair test. `Path90.count` combines the port plan with the graph-derived bounds as explicit inputs. The Ramsey theorems themselves are not formalised. No solver premise is used.

**Finite controls.** [check.py](check.py) constructs the two site graphs from the tables and tests all masks and row incidences. It independently computes the size histograms by vertex inclusion and exclusion. It prints the forced lists of §2 using the actual six-point graph in $J^+$ for the available restoration, and checks §3 independently of the Lean file. It then builds four entire graphs, checks triangles and computes independence by the recursion. The first input for §2 is $0123645$ in cycle order, exposing $0123$ with anchor 4. The repair deletes $12$ and adds $16,25$. The right input is the eight-cycle with antipodes, edge $01$, witnesses $4,5$, and matched anchor 3. The §3 example uses two copies of the ten-vertex graph with edges $01,02,13,24,36,58,79$, $I=4567,R=45,S=67,H=6$. Both runs swap $6,7$. Only the positive run also swaps $4,5$. These are controls without extremality claims. Nonexistence for the fixed twelve-site rows follows from an explicit independent set for every permitted topology.

Run from the repository root with standard-library Python 3 and Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` on PATH.

~~~sh
set -eu
p=RamseyRelative/Parallel/90-path
python3 -B "$p/check.py"
b=$(mktemp -d)
lean --root="$p" -o "$b/Path90.olean" "$p/Path90.lean"
(cd "$b" && LEAN_PATH="$b" leanchecker Path90)
~~~

The first histogram is $1,12,48,80,56,12$ and the four orientation rows are given in §2. Remaining Python output follows.

~~~text
eleven [1, 11, 37, 48, 22, 2]
basic, single, joint [95, 24, 2]
C7 original n 24 alpha 8 sets 6020
collision n 31 alpha 12 sets 286508
C7 repaired n 24 alpha 7 sets 4797
permuted n 31 alpha 11 sets 281906
~~~

The four axiom reports give none for the finite split, and subsets of `propext`, `Classical.choice`, `Quot.sound` elsewhere. Compilation and a separate checker run succeeded.

**Base.** Refreshed `research/rr-77-synthesis` at [2769369847204c86047042aa5c5c99864268f210](https://github.com/Drefetr/open-math-agents/commit/2769369847204c86047042aa5c5c99864268f210), exactly the supplied reference. A later source refresh before publication showed no change. Git transport failed certificate validation. The previously absent `research/rr-90-path` was created at the reference through the GitHub connector. An isolated local copy of the named sources was read at that SHA and the following separate pins, checking Git blob IDs. No other branch was merged. Temporary builds and historical files are outside the submission.

* [39, Balanced.md](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Balanced.md)
* [52, TwoCopies.md](https://github.com/Drefetr/open-math-agents/blob/3f8d148c3f4202e87a932a8b3094289f618b26af/RamseyRelative/Parallel/52-six/TwoCopies.md)
* [54, README.md](https://github.com/Drefetr/open-math-agents/blob/f14928a36691260d92e7a5718dacfa33156f2ea3/RamseyRelative/Parallel/54-joint/README.md)
* [65, README.md and check.js](https://github.com/Drefetr/open-math-agents/tree/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six), including a separate replay of the pinned JavaScript
