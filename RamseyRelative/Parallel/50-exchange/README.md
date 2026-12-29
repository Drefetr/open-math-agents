# 50 · Replacing the four-cycle

**Partial comparison, on paper.** A four-label hit can be paid against *any* second hit if, off the four labels, there is an independent triple with at most one vertex seeing at least two of the triple, or an independent four-set with at most three vertices seeing at least two of the four. There is a version for all larger sets. The vertices counted here are also off the four labels. We can discard both supports and change the exterior. In particular the four-label case pays if **any** extremizer two caps down is square-free (has no four-cycle).

More generally let $H$ meet every maximum independent set of $T$, and let $S$ be independent off $H$. Write $D_T(S)$ for the vertices seeing at least two members of $S$. In any failure,
$$
 |H\cup D_T(S)|\ge
 \begin{cases}
  6 & |S|=3,\\
  8 & |S|=4,\\
  2|S|-1 & |S|\ge5.
 \end{cases}
$$
This lower bound applies even to a hit without a bipartition. A different argument uses the signed host. It gives a pentagon after erasures, a joint obstruction to changing both endpoint rows and coupled private triangles for two covers at a singleton. I do not know that the incidence bound or the signed tests always pay. Even a universal exclusion of four-label hits would leave larger supports.

## 1. Setting and equality

All graphs are finite and simple. Write $M(t)$ for the maximum triangle-free order at independence at most $t$. Use [48, Gap](../48-synthesis/Gap.md) and [48, Bridge §§1–3](../48-synthesis/Bridge.md), including
$$
 M(t+1)\ge M(t)+4\quad(t\ge3),\qquad
 M(C)-M(C-4)\ge18\quad(C\ge8).
$$
The gap construction is also in [39, Balanced §§1–3](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Balanced.md). No five-point gap is assumed.

Take a K₄-free host $G$ of safe cap at most $C\ge8$. Safe sets avoid all triangles and all edges lying in no triangle (bare edges). On $F=G-r$ take any triangle-free host subgraph $K$ containing the surviving ambient bare edges and meeting every surviving triangle. Retained marked edges are red, omitted ones blue. Such a graph corresponds to an oriented good signing on the remainder. Its independent sets are ambient-safe. Use the ambient marks throughout restrictions. Newly bare edges can reduce the intrinsic safe family.

Write $N=|F|$. Failure to find a triangle-free comparison on $N+1$ points of independence at most $C$ forces $N=M(C)$, since $K$ already gives $N\le M(C)$. We need no optimization of the host. Use [40 §§1–4, 6, 9](https://github.com/Drefetr/open-math-agents/blob/f6a3177cd7ef5834c9e716a8b5f224a1efea1e78/RamseyRelative/Parallel/40-one/README.md). Our hypotheses are one bare neighbour $b$ of $r$ and a cover $\{x,y,z\}$ of the blue edges in the root link $L$ induced by the marked neighbours of $r$. In failure, relabel so that $xy$ is red and $xz,yz$ are host nonedges. Set
$$
 T=K-\{b,x,y,z\},\quad R_i=N_K(i)\cap V(T),\quad
 P_i=\{t\in T:it\text{ is blue in }L\},\quad U_i=R_i\cup P_i
$$
with $R_b$ also defined. Put $q=C-1$. Every independent set of $T$ can take $r$ safely, so $\alpha(T)\le q$. By the gap,
$$
 |T|=M(q)=N-4,\qquad \alpha(T)=q.
$$
A **hit** in $T$ meets every independent $q$-set (top). A near is an independent $(q-1)$-set. In any extremizer the cap is attained and there is no independent hit, since an isolate or one new vertex on the hit would increase the order.

For $i=x,y$ a top missing $U_i$ could take $i,r$ safely. The old part plus $i$ is independent in $K$, and the cover and $P_i$ exclusion prevent triangles through $r$. Thus both $U_i$ are hits. Each is partitioned into the independent sets $R_i,P_i$ and they are disjoint across $i$. A shared red contact gives a triangle in $K$, and a shared contact involving blue would complete a K₄ with $r,x,y$. Also $P_x,P_y$ each meet $R_z$ by the cover exchanges of 40 §9.

For any hit $H$,
$$
 \alpha(T-H)\le C-2,\qquad |H|\ge4.
$$
Equality gives $J=T-H$ of order $M(C-2)=N-8$ and independence $C-2$. This is the second consecutive equality. In particular any construction giving $M(C-2)+9$ points at cap $C$ settles this case. It can start with *any* extremizer at $C-2$.

## 2. Replacing a whole independent set

For an independent set $S$ of size $s\ge3$ in a triangle-free graph $Q$, put
$$
 D_Q(S)=\{v:|N_Q(v)\cap S|\ge2\},\qquad d=|D_Q(S)|.
$$
Define $f(3)=10$, $f(4)=12$, and $f(s)=2s+3$ for $s\ge5$.

**Replacement theorem.** If $\alpha(Q)\le t$, the following two orders and caps are attainable by triangle-free graphs.

| Cap | Order |
|---|---|
| $t+1$ | $|Q|+s+2-d$ |
| $t+2$ | $|Q|+f(s)-d$ |

In fact delete $S\cup D_Q(S)$, keeping the induced exterior $E$. For each $u\in S$ the row $N_Q(u)\cap E$ is independent, and these rows are pairwise disjoint. Install a graph of sites in groups indexed by $S$, with some additional sites having empty rows. Each group is independent and uses its index's row throughout. Thus a triangle-free graph of sites gives a triangle-free output. For each independent site set $I$ using $k$ distinct indexed groups, its common non-neighbourhood in $E$ has independence at most $t-k$. Indeed any independent subset there can regain those $k$ indices together in $Q$. So at extra cost $h$ it suffices to prove
$$
                            |I|\le k+h.                         \tag{1}
$$
This includes sets using only empty rows. The same proof works with arbitrary disjoint independent rows in a triangle-free $E$ if the bound $t-k$ is verified off the union for each subset of $k$ rows.

### Cyclic construction

For $h=1,2$ use $s+1$ ordered groups of width $m=h+1$, the last one having empty rows. Within each group number sites modulo $m$. Join colour $a$ in any earlier group to $a+1$ in each later group. Add just the edge $01$ within the last group. Three groups cannot make a triangle, since two successive increments differ from one increment. A site outside the last group sees just one point of it.

For width two a doubled group rules out every other group. Otherwise there is at most one site per group. For width three a full group rules out all others, and no two groups can both supply two sites because the edges between them are a perfect matching. The last group is never full. This proves (1) in both cases. Subtracting $s+d$ from the site count gives the two net gains $s+2-d$ and $2s+3-d$.

### One more site for three or four indices

For cost two take four groups $A=012$, $B=345$, $C'=678$, $D=9ab$ using strings for sets of individual site names. Empty-row sites are $p,q',r',s'$ written as **p q r s** in the tables. These are fresh labels. For three indices omit group $D$. The site graph is specified completely below.

| Groups | Edges |
|---|---|
| $AB$ | 04 13 25 |
| $AC'$ | 08 16 27 |
| $AD$ | 1b 2a |
| $BC'$ | 38 56 |
| $BD$ | 4b 59 |
| $C'D$ | 6a 79 8b |
| Empty sites | pq rs |

| Empty site | Neighbours in indexed groups |
|---|---|
| p | 0367b |
| q | 1489a |
| r | 0157a |
| s | 23469 |

The two rows for each empty-site edge are disjoint. Each row contains no listed edge. Between the indexed groups there is no triangle, as one checks by following the two matchings from any one group of each triple and comparing with the third matching.

With no empty site chosen, two groups have a matching of size at least two. For three groups the following matchings have size four. For all four use the full matchings $AB,C'D$. The one-group bound is immediate. Thus at most $k+2$ sites can be taken.

| Groups | Matching |
|---|---|
| $ABC'$ | 56 04 38 27 |
| $ABD$ | 4b 2a 59 13 |
| $AC'D$ | 6a 79 1b 08 |
| $BC'D$ | 6a 79 4b 38 |

With one empty site the remaining groups have sizes $2,2,2,1$ in some order. Every two size-two groups have an edge between them, as follows. So at most one can contribute twice.

| Chosen | Remaining $A,B,C',D$ | Edges between size-two groups |
|---|---|---|
| p | 12, 45, 8, 9a | 25 2a 59 |
| q | 02, 35, 67, b | 25 27 56 |
| r | 2, 34, 68, 9b | 38 4b 8b |
| s | 01, 5, 78, ab | 08 1b 8b |

Two independent empty sites take one from each edge. Intersecting the corresponding rows of remaining groups leaves at most one per group. This proves (1) throughout, including after omitting $D$. There are $3s+4$ sites, giving $2s+4-d$ extra points for $s=3,4$.

## 3. A bound for every support, including after edits

In a failure take **any** hit $H$ of $T$, with no bipartition requirement. Take **any** triangle-free graph $Q$ on the remaining labels of cap $C-2$, for instance $T-H$. Applying §2 with cost two yields, for every independent $s$-set $S$ in $Q$, $s\ge3$,
$$
                  |H|+|D_Q(S)|\ \ge\ f(s)-4.                 \tag{2}
$$
Indeed the output has order $N-4-|H|+f(s)-|D_Q(S)|$ and cap $C$. A strict violation pays the comparison, restricting the output if necessary. For $Q=T-H$ this is $|H\cup D_T(S)|\ge f(s)-4$. Thus it matters which common neighbours are removed by the hit. One can even erase old edges first if the new cap is proved. At equality in (2) the output itself is subject to §4's order-$N$ restrictions.

**Four labels.** For $|H|=4$ the lower bounds on $|D_Q(S)|$ are 2 for a triple, 4 for a four-set, and $2s-5$ for $s\ge5$. They hold in every extremizer at $C-2$. This proves the subcases in the introduction. For example, at every vertex and for every three chosen neighbours, at least one pair has a second common neighbour. For every four neighbours at least **three distinct other** vertices must each see a pair. A square-free extremizer would violate the triple test since minimum degree is at least three by the four-point gap (delete a closed neighbourhood). More locally, even one vertex with three incident edges lying on no four-cycle suffices.

For $Q=T$ itself, or any extremizer at $q$, cost one gives
$$
                        |D_Q(S)|\ge s-2.                       \tag{3}
$$
Thus a triple with pairwise disjoint closed neighbourhoods pays regardless of hit sizes. All these implications are ordinary Ramsey constructions. A violation of (3) in an arbitrary extremizer gives a consecutive gain of five. A violation of the four-label bounds in an extremizer two caps down gives a gain of nine over two steps, so **at least one** step gains five. No assertion identifies which step in general. In this application the signed root supplies the cap of $T$ and hence forces the last step to cost exactly four in a failure.

### A necessary and sufficient test for adding one site to a fixed cycle at equality

Take any disjoint bipartite hits $H,H'$ of $T$. Fix any proper two-colourings. Use a new $K_{2,2}$ with the parts of $H$ as rows of one opposite pair and the parts of $H'$ as rows of the other pair. The site rows are independent, and adjacent rows are disjoint. A singleton costs at most $1+q$, an opposite pair at most $2+q-1$. These and the empty set exhaust the possibilities.

Suppose $|H|=4$. Keeping the cycle and all four rows, one further site works **if and only if** there is an independent row $Z\subseteq T$ with the following properties.

1. It is disjoint from at least one part of $H$.
2. It hits every near missing $H'$.
3. The union $Z\cup W$ is a hit for every part $W$ of $H'$, and also for every part $W$ of $H$ that intersects $Z$.

Indeed a new site missing both sites of $H$ would have to hit every maximum of $T-H$ with its old row, since otherwise one can take all three sites. This is impossible by extremality of $T-H$. Its site neighbours must form an independent set, hence lie entirely in the $H$ pair. Join it to **all** sites of that pair whose rows miss $Z$. This cannot create a triangle and only removes independent sets. The remaining independent pairs through the new site give condition 3, the only triple through it gives condition 2, and the singleton always fits. In particular **two four-label hits forbid every fifth site on this fixed cycle**, even with arbitrary old row and arbitrary new incident edges. This is an obstruction to this particular addition. Section 2 can discard the cycle.

## 4. Mixed neighbourhoods under changes of support

Use $g_C(j)=4j+\max(0,\min(j,C-j)-3)$ from 48, Bridge §1, increasing $g_C(4)$ to 18 for $C\ge8$. In every order-$N$ comparison of cap $C$, every independent $j$-set, $1\le j\le C-3$, has closed neighbourhood of size at least $g_C(j)$. Its complement has cap $C-j$ by appending the set. In particular the bounds at $1,2,3,4$ are $4,8,12,18$. Nonadjacent degree-three vertices cannot share a neighbour. Consequently degree-three vertices induce maximum degree at most one and have at most three components (four independent such vertices would cost at most 16), hence at most six vertices. In $T$ use $g_q$ instead, with the bound 17 at four if $q=7$ from the 13-point cap-four lower construction in Bridge. No 18 at $q=7$ is needed.

Here is the simultaneous test for every colouring after every support change. Let $L_0$ be the site graph, $W_j$ its rows in the old graph $T$, $I$ independent sites and $Y$ independent in $T$ avoiding $W(I)=\bigcup_{j\in I}W_j$. Use the empty closed neighbourhood for the empty set. Whenever $1\le |I|+|Y|\le C-3$,
$$
 |N_T[Y]\cup W(I)|+
 |N_{L_0}[I]\cup\{j:W_j\cap Y\ne\varnothing\}|
 \ \ge\ g_C(|I|+|Y|).                                      \tag{4}
$$
These are exactly the old and site portions of a closed neighbourhood. The same formula works with the actual exterior of any other extremal output. For the cycle this has the following consequences.

* With both $H$ sites and two old independent points $Y$ outside $H$, one gets $|N_T[Y]\setminus H|\ge14-|H|$. At four labels every independent pair in $T-H$ therefore costs at least ten.
* With a singleton row $\{a\}$ and any old independent triple $Y$ missing $a$, one has $|N_T[Y]\cup\{a\}|\ge15-\mathbf1_{Y\cap(H-\{a\})\ne\varnothing}$. Every old degree-three vertex outside the supports must in particular miss $a$ by the common-neighbour rule.
* For an old independent four-set $Y$, its deficit from 18 in $T$ must be covered by the number of rows it meets **even when that number is minimized over all allowed colourings**. The number for each support can be minimized separately. It is zero for no contact, two for a component with contacts on both shores, and one otherwise, by orienting the contacted shores together.

These conditions use degree and independence only. No private-centre estimate for a marked edge applies to an artificial site edge.

## 5. What the signed host supplies

### A path and a private triangle in the exterior

Write $X=R_x$, $Y=R_y$, $B=R_b$, $Z=R_z$ and $D=\{b,z\}$. Use the old graph $P=K-\{x,y\}=K[T\cup D]$. There are three pairwise disjoint independent rows $X,Y,D$ in $P$. Each hits every independent $C$-set there, by appending $x$ or $y$ in $K$, or by the bound on $T=P-D$.

Take any one of these rows as centre and independently enlarge the other two in $P$, keeping each independent and disjoint from the centre. The enlarged endpoints may overlap. Install a three-vertex path with these rows on $P$. This gives $N+1$ points and no triangle. Singletons are paid by the three hits, and the only remaining test is whether the union of the two endpoint rows hits all independent $(C-1)$-sets in $P$. Hence in failure, for **every** such choice there exists an independent $(C-1)$-set missing both enlarged endpoints simultaneously.

For centre $D$, let $W$ be the common host neighbours of $x,y$ in $T$ with both spokes blue. This is host-independent by K₄-freeness. Every witness missing $X,Y$ must meet $W$. Indeed it can take either $x$ or $y$ in $K$. Upon taking both in the host the only possible obstruction is a triangle on $xy$, since $xy$ is marked. Neither $b$ nor $z$ can be its third point. This also shows $xy$ is critical for independence in $K$. Enlarge $X$ by the members of $W$ with no $T$-neighbour in $X$, and do the same independently at $Y$. Thus some witness meets $W$ and **all** members of $W$ on it see both $X$ and $Y$ in $T$.

Here is a more local consequence with centre $R_j$, where $\{i,j\}=\{x,y\}$.

**In failure there is a top of a specified edited exterior missing $R_i$, meeting $P_i$, and every $p$ of $P_i$ on that top satisfies both conditions below.**

* $p\in Z$.
* Some $t\in R_i$ sees $p$ by a retained edge that is the unique retained edge of a host triangle wholly inside the original $T$.

The same exterior edit works for both choices of $i$. The two tops need not agree. In particular if either support has no such $p$, the comparison holds, at arbitrary sizes of the supports.

To prove this, consider all retained edges $tp$ with $t\in R_i$, $p\in P_i\cap Z$ for either choice of $i$. Erase exactly those with no private triangle in $T$, where private means that both other edges were blue. Such $t$ lies outside the root link, since $r,i,t,p$ would otherwise form a K₄. No triangle contains two candidate edges. Across $i$ the supports are disjoint, and within one support such a triangle would lie in the neighbourhood of $i$. A triangle containing a candidate and $i$ retains $it$. One through $z$ retains $zp$, and one through $b$ or $j$ is impossible since $bp,jp$ are absent. So no host triangle of $F$ loses its last hit. All erasures concern marked edges outside the rim, and the edited $K$ is admissible with unchanged rows and cover. Write $T^*$ for its exterior.

Use endpoint rows $D,R_i$. Enlarge $D$ by $P_i\setminus Z$ and $R_i$ by the points of $P_i$ with no $T^*$-neighbour in $R_i$. Both additions are legal since $P_i$ is independent, misses $R_j$, and $b$ sees no link point. If the path fails, its witness lies in $T^*$ and misses $R_i$, hence meets $P_i$ by §1 in the revised signing. Both enlargements were avoided, which proves the claim by the rule for the erasures. In particular $t$ is a marked contact of $i$ because $itp$ is a triangle. The private centre for $tp$ lies outside $N_G(i)$ by K₄-freeness. This is a genuine host requirement, stronger than just finding a red edge between the two shores.

### Jointly forcing two blocked legs

One can strengthen the preceding witness in a *reselected* signing. Among admissible sides on $F$ fixing all pairs incident with $b,x,y,z$ and all link edges at their original values, minimize the total number of retained candidate edges $tp$ across the two supports. Here candidate means $t\in R_i$, $p\in P_i\cap Z$ as above. This finite choice contains the initial side. The path argument still applies with the identical rows $X,Y,D,P_x,P_y,B,Z$.

**Every remaining candidate $tp$ has a private centre $c$ in the new exterior such that both $tc$ and $pc$ are blocked even after dropping $tp$.** Blocked means the endpoints have a common retained neighbour. In particular for each $i$ there is a top missing $R_i$ and meeting $P_i$, with every such contact $p$ on an induced five-cycle
$$
                           p,t,u,c,v,p
$$
in the selected side. Here $u\in T\cup\{b\}$ and $v\in T\cup\{z\}$, and $tpc$ is a host triangle with only $tp$ retained. The same selected side works for both $i$.

Indeed all private centres of $tp$ are in the exterior by the erasure proof. They miss $i$ by K₄-freeness and are outside the root link since $pc$ is omitted and every link edge internal to $T$ is retained. If no centre has both legs blocked, drop $tp$ and add one unblocked leg for each private centre. No such edge changes a fixed pair. None is a candidate, since the centre misses $i$ and the endpoint $t$ or $p$ belongs to no other support. The centres are pairwise host-independent by K₄-freeness, so two new edges cannot share a triangle. No single addition creates one by the common-neighbour test. Every lost sole hit has been replaced, contradicting minimality. This includes the case of zero private centres.

Take $u,v$ to be the common neighbours witnessing blockage of $tc,pc$ respectively. They differ because $tp$ was retained in a triangle-free graph. The retained cycle is induced since every chord would complete a triangle. Neither witness is $i$ since $ic$ is absent, and neither is $j$ since $jt$ is unretained or absent and $jp$ is absent. Also $zt$ cannot be retained since $zp$ is retained, and $bp$ is absent. This proves the location assertions. Finally use the two endpoint enlargements from the preceding proof on this minimum side. They force each indicated $p$ to lie on a candidate edge, as required. This conclusion does not assert that a particular private top or an old edge of $T$ survives reselection.

### A pentagon with larger rows

Work on $T^*$ or on the original $T$. One can even erase all edges between $R_i,P_i$ lacking a private triangle in $T$, **including** those at $p\notin Z$, for this test alone. The previous triangle argument applies on $F-z$. The restriction there is admissible. All surviving root-link edges inside $T$ are still retained. The extensions by $r,i$ or $b,i$ used below avoid $z$. We do not infer a signing on all of $F$ from this more extensive edit.

Call the resulting exterior $T_0$. For each $i$, both $R_i\cup P_i$ and $R_i\cup B$ hit all its tops, by taking $r,i$ safely or $b,i$ independently respectively. Take **any** independent rows $V_x,V_y$ in $T_0$ such that
$$
 V_i\cap(B\cup R_j)=\varnothing,\qquad R_i\cup V_i\text{ hits all tops}
 \quad(\{i,j\}=\{x,y\}).
$$
If $V_x\cup V_y$ hits all tops too, install the five sites in cyclic order
$$
                       X,\quad Y,\quad V_x,\quad B,\quad V_y .
$$
The displayed rows are disjoint across consecutive sites. Every nonconsecutive pair is one of the five hits just specified. There is no independent triple. This proves the full comparison by the empty, singleton and pair tests. The $V_i$ may overlap each other or their own $R_i$. In particular $P_x,P_y$ work if their union hits. One may simultaneously take
$$
 V_i=P_i\cup\bigl(R_i\setminus(B\cup N_{T_0}(P_i))\bigr),
$$
where $N$ denotes the union of open neighbourhoods. Thus failure forces **one** top missing both $P_i$, meeting each $R_i$, and having all its $R_i$ contacts in $B\cup N_{T_0}(P_i)$. This top plays a different role from the path witnesses.

One may again minimize, now on $F-z$ with the three boundary labels $b,x,y$ and the surviving link fixed. Count all retained $tp$ with $t\in R_i$ and $p\in P_i$. The same transfer proof applies because the possible outside centre $z$ was removed. Take the top from the preceding test anew at that optimum. Every contact $t$ of this top in $R_i\setminus B$ then lies on a retained induced five-cycle **entirely in the edited exterior**. Indeed $t$ sees some $p\in P_i$, and in the cycle proof neither $u$ nor $v$ can be $b$ since $bt$ is unretained and $bp$ absent. This last optimum is separate from the full-side optimum.

## 6. Shrinking, exchanging and changing the deletion

Shrink any two disjoint bipartite hits to inclusion-minimal ones, independently. Disjointness and bipartiteness persist. For a minimal hit $H$ and each $a\in H$, there is a private top meeting $H$ exactly at $a$, by deleting $a$ from the hit test. For $D_0\subseteq H$ the exchange $(H-D_0)\cup W_0$ works precisely when $W_0$ meets every top whose intersection with $H$ is contained in $D_0$. For a single label these are just its private tops. For several labels the mixed intersections must also be paid. Recheck bipartiteness and disjointness before using the cycle, and reapply (2) and (4) to the new supports.

For four labels the private tops at $a$ are exactly $a$ together with a maximum of $J=T-H$ avoiding $N_T(a)\cap J$. Thus exchanging a label for one new label amounts to membership in the intersection of that family of maxima. A successful exchange makes another extremal complement at $C-2$. More generally (2) gives a test before trying an exchange. If the new hit misses $S$ and its union with $D_T(S)$ has size below $f(s)-4$, the comparison already follows.

Here are additional tests for the **full** $H=U_i$ of size four, with the original or any fully admissible revised signing.

* For $t\in R_i$ a marked contact outside the root link, each private top at $t$ contains a private centre for $it$ inside $J$. Otherwise it could take $i,r$ safely. Indeed the only retained edge introduced inside $F$ is $it$, so any triangle there needs that edge and two omitted legs. There is no triangle with $r$ by avoidance of the other labels and $t$ being outside the link. Hence replacing $t$ by its full family of such centres gives a hit. Those centres are independent by K₄-freeness. Compatibility with the rest of the support still needs checking.
* In $K[J\cup P_i\cup\{b,z\}]$ every independent set can take $i$, giving cap $C-1$. Consequently every maximum of $J$ missing $B$ sees **every** $p\in P_i$ by an edge to the maximum, or else one adds $b,p,i$. The analogous statement with $Z$ holds for $p\in P_i\setminus Z$. A maximum also meets $B\cup Z$ by $b,z,i$. A near of $J$ (size $C-3$) missing $B\cup Z$ must see every $p\in P_i\setminus Z$ by $b,z,p,i$. These tests do not require that all maxima be private. When $|P_i|=2$ the displayed graph has order $N-4$ and is itself extremal at $C-1$, so (3) applies there anew.
* Since $\deg_K(i)=1+|R_i|\ge3$ and $P_i\cap Z\ne\varnothing$, the sizes $(|R_i|,|P_i|)$ are $(3,1)$ or $(2,2)$. If $P_x=\{p\}$ then $pz$ is red and $\{p,y,z\}$ is another cover. Its only internal red edge is $pz$. Its exterior is $T-p+x$ with $x$ on $X$. It has cap $q$ by the root argument, and the new $P_p$ is $\{x\}$, since the old cover forbade blue edges from $p$ to any other surviving link point. In this cover $P_z$ stays unchanged and the row of $y$ gains $x$, so 40 §9 forces $P_z\cap Y\ne\varnothing$. The new exterior contains a degree-three $x$ when $|X|=3$, and deleting its closed neighbourhood gives the same $J$. Both $P_x$ and $P_y$ cannot be singletons. Otherwise $P_x\cup P_y\cup P_z\subseteq N_L(z)$ is an independent blue-edge cover, and adjoining $r$ to $K$ on this cover and $b$ works by the top test.

There is also a transfer of signing-deletion roots. Colour $r$'s marked spokes red just at $x,y,z$ and the others blue. Exactly $rxy$ is monochromatic, by the cover and its sole red conflict. Removing any corner gives a genuine signing. If $P_x=\{p\}$, red spokes just at $y,z$ instead leave exactly the blue triangle $rxp$, while red spokes at $p,y,z$ leave exactly the red triangle $rpz$. Thus $p,z$ are also signing-deletion roots. Recompute rows and private centres on each restriction. None of this follows from a singleton shore of an arbitrary shrunk hit. Nor do arbitrary triangle-free replacements inherit ambient safety. No minimization over changed hosts is used.

### Coupled transfers at a singleton

Assume $P_x=\{p\}$, initially with no size restriction on $X$. Keep all link edges and all pairs incident with $b,y,z$ fixed, and minimize
$$
                 |M_0|,\qquad M_0=R_x\cap N_T(p)
$$
over fully admissible sides with these fixed data. The two covers survive. In failure $M_0$ is nonempty, since otherwise one can retain $xp$ without creating a triangle (neither $b,y,z$ nor any point of $T$ can block it) and use the cost-two cover $\{y,z\}$.

**For every $t\in M_0$ both red edges $tp,tx$ now have private centres with both legs blocked, in the very same side.** In particular both lie on induced five-cycles of that side. To prove this use $tp$ as the candidate in the original cover, or $tx$ as the candidate in the cover $\{p,y,z\}$ where $p,z$ are the red pair and $x$ sees $y$. In either case the transfer proof of §5 applies to that edge. All private centres lie in $T-p$ and outside the root link. A private centre of $tp$ misses $x$, and a private centre of $tx$ misses $p$, since $x,t,p$ form a host triangle. Thus the additions at an unblocked leg neither touch $b,y,z$ nor change a link edge. They cannot create a new member of $M_0$. For example adding $pc$ does not create a common contact with $x$ because $xc$ is absent. The transfer would remove $t$ from $M_0$, a contradiction. The two centre families are disjoint.

There is a qualification at **four labels**. The unrestricted minimization might increase $|X|$. If initially $|X|=3$, minimize instead subject to $|X|\le3$. Then $|X|=3$ throughout any failure by the four-label lower bound, and the conclusion for $tp$ is unchanged. For $tx$ at each such $t$ one gets the following alternative.

* A private centre has both legs blocked after dropping $tx$.
* At least **two** distinct private centres $c$ of $tx$ have $tc$ blocked and $xc$ addable after dropping $tx$.

Indeed, in the absence of the first alternative use $tc$ whenever possible and $xc$ otherwise, simultaneously over all private centres. At most one forced addition at $x$ would leave $|X|\le3$, contradicting this constrained minimum. All these centres for $tx$ lie in $J=T-U_x$, because they are outside the link and have omitted $xc$. Every private top at $t$ still meets their full family. This comparison of the two covers uses the actual signed host and preserves the four-label hypothesis in the constrained version.

### Keeping the old four-label hits while allowing the signed row to grow

One can obtain the two blocked cycles per surviving $t$ **and** keep two four-label hits, provided the hits may differ from the current signed rows. Start with $X_0=R_x$ of size three and $P_x=\{p\}$. Write $J_0$ for the initial exterior off $X_0\cup\{p\}$. Perform the unconstrained transfer just proved whenever either edge at a current blocker admits it. Each step strictly decreases $|M_0|$ and creates no new blocker. Thus every targeted $t$ lies in $X_0$. In failure the process ends with at least one blocker and both blocked cycles at every surviving blocker.

Throughout, $J_0$ is unchanged. Every edit touches $x,p$ or a targeted $t$. Also $X_0$ stays independent. In detail, each member of $X_0$ either still sees $x$ by a retained edge or lost that edge in a transfer and still sees $p$ by a retained edge. The latter assertion holds because it was a common contact at the loss and never becomes a blocker again. A private centre used in a transfer has **neither** retained contact. One spoke is omitted and the other is a host nonedge. Thus it lies outside $X_0$ and no added edge is internal to $X_0$. This proves the invariants by induction.

In the resulting $T$ and $T-p+x$ the sets
$$
                  X_0\cup\{p\},\qquad X_0\cup\{x\}
$$
respectively are bipartite hits with the indicated singleton shore. Their common complement is $J_0$ of cap $C-2$, and the two exteriors have cap $C-1$ by the surviving covers. In $T$ the first hit still has the disjoint partner $U_y$, since the $y$ pairs and the link were fixed. At a surviving blocker $t$ even the private tops for the first hit at $t$ persist, because no changed edge joins $t$ to $J_0$ (it was neither a target nor a private centre). Use their original private-centre statement in the **initial** signing. Retention of a particular omitted leg in the final signing is not implied. This is why the constrained version above is useful separately.

## 7. Hand-off to synthesis

Use (2) as a loss bound before trying any fifth row. At four labels try the triple and four-set tests on the extremal complement and on **each** complement supplied by an exchange. The same tests work if the second support is arbitrarily large. At two four-label supports the fixed-cycle fifth-site question is completely negative by §3. That obstruction gives no counterexample to an unrestricted comparison.

For the signed case retain the two induced pentagon witnesses of §5 in one full signing. For the first open case suppose $|U_x|=4$, $P_x=\{p\}$, with the four-label bounds (2) on $J$. In the constrained minimum signing of §6, $p$ must see a point $t$ of the three-element $X$ on the induced five-cycle of §5, and $xt$ satisfies the constrained alternative of §6. Each private top at $t$ needs a centre of $xt$ in $J$. These two kinds of centre are distinct (a centre of $tp$ misses $x$). Can these conditions persist on the two covers with exteriors $T$ and $T-p+x$ while every path and enlarged pentagon fails? The covers live on the same signing, so their top obstructions can be compared before doing any further minimization. I do not know this implication even at that singleton, nor a universal improvement of either consecutive gap. The lower bound for a hit here is incidence-dependent.

## 8. Inputs, proof status and replay

The refreshed fork branch `research/rr-48-synthesis` was `ef91ca1297a9101534ebece183f110f9645d2282`, identical to the stated reference. The assigned branch `research/rr-50-exchange` was absent and was created at that commit. Git transport failed certificate validation, so the GitHub connector supplied the isolated branch and sparse source checkout. The synthesis README, Bridge, Gap, [Critical](../../Folding/Critical.md) and [Gluing](../../Gluing.md) were read there. The 40 and 39 readings were fetched separately at the immutable pins linked in §1. No overlay or endpoint build is needed.

All new implications are paper proofs. The finite inputs in §2 are explicit positive constructions. The matching tables prove the claims without a solver. Exploratory search helped choose the finite graph. No search exhaustion, failure to find a graph, or timeout is used as evidence. There is no new kernel-checked result.

[check.py](check.py) is an independent subset check of the given graphs. Its complete inputs are the tables in §2 and the cyclic rule at $s=5$ for each cost. It checks the partition, triangle-freeness, independent groups and (1) for every independent site subset, including all proper subfamilies of groups. It uses no search decisions or external packages. From the repository root, with Bash, GNU timeout and Python 3.12, use 256 MiB virtual memory, 20 CPU seconds and 30 wall seconds.

~~~bash
set -euo pipefail
unset PYTHONOPTIMIZE
(
  ulimit -v 262144
  ulimit -t 20
  timeout 30 python3 -B RamseyRelative/Parallel/50-exchange/check.py
)
~~~

Expected output gives order, edges, number of independent sets including the empty set, and maximum size by number of active indexed groups starting at zero.

~~~text
13 25 225 [2, 3, 4, 5]
16 37 584 [2, 3, 4, 5, 6]
12 31 132 [1, 2, 3, 4, 5, 6]
18 46 1126 [2, 3, 4, 5, 6, 7]
~~~

A missing line, timeout or other failed check is unknown. This finite replay does not test the existence of suitable sets in unknown extremizers.

For the publication check, fetch the assigned ref and inspect the entire change relative to the source. Expect one parent equal to the base, only this README and check.py added, and no whitespace errors.

~~~bash
git fetch --no-tags origin refs/heads/research/rr-50-exchange
head=$(git rev-parse FETCH_HEAD)
base=ef91ca1297a9101534ebece183f110f9645d2282
test "$(git show -s --format=%P "$head")" = "$base"
git diff --name-status "$base" "$head"
git diff --check "$base" "$head"
git diff "$base" "$head"
~~~
