# 92 · Independent additions at the five-point boundary

**The five-point case is still open.** Under the required equality $M(2p+1)=2M(p)+p+5$ for $p\ge10$, at rank $p$ **every extremizer is simultaneously edge-critical and maximal triangle-free, every nonedge occurs in a maximum independent set, and no three independent new vertices can be added at a cost of one in independence**. The last statement is stronger than the distance test. It gives an explicit gain of one over the forced order at $2p+1$.

At the five-point boundary the rank-$(p-1)$ input cannot admit even a four-vertex independent addition at cost one. Its six-site expansions with the exposed anchors are one short of extremal at $p$ but still admit no independent hit. Section 5 gives a simultaneous test on **each pair** of inputs, in both orders and for every legal matching. [Witnesses.md](Witnesses.md) gives a separate consequence of equality at $2p+1$ using the identity matching. Three disjoint outer witness rows on an exposed edge at $p$ already suffice for a contradiction.

## 1. Scope and statement

$M(k)$ denotes the maximum order of a finite simple triangle-free graph of independence at most $k$. All sets used for independence bounds, including $k$-sets and near-tops, are independent. A top is a maximum independent set. A near-top has one fewer vertex. In this note a hit meets every top. A row is the set of old neighbours of a new vertex. A family of $r$ independent rows gives an **independent addition** when the $r$ new vertices are mutually nonadjacent. The rows may overlap. At cap $k$ an addition costs at most one exactly when for each nonempty subset of $j$ rows their union leaves independence at most $k+1-j$ in the old graph. For three rows this says that every pair hits all $k$-sets and all three together hit every independent $(k-1)$-set. This follows by selecting those new vertices.

The only comparison inputs are the necessary numerical conditions from [65 §§1–3](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md) and [77 §1](../77-synthesis/Bridge.md). In a six-constraint failure under smaller-cap comparison they give $p\ge10$, $m=M(p)$, $C=2p+1$, host order $2m+p+6$ and

$$
 M(p+1)=m+4,\qquad M(2p)=2m+p+1,\qquad M(2p+1)=2m+p+5. \tag{1}
$$

Write $\delta=m-M(p-1)$. Only §§4–5 use $\delta=5$ where indicated. No minimum-marked or signing hypothesis enters. All constructions below are on triangle-free graphs chosen independently of the original $K_4$-free host. Any lower bound at $C$ reaching the displayed host order pays that case by arbitrary relabelling. No safe-set traces are transferred by order.

**Ramsey theorem.** Let $P$ be triangle-free of cap $p$, and let an edge $ab$ have $k$ independent anchors outside both closed neighbourhoods. Suppose $P$ admits an independent addition of $r$ vertices at cap $p+1$ with every row missing $a,b$. For $q\ge3$ and $k\le q-1$,

$$
 M(p+q+1)\ \ge\ |P|+M(q)+k+r+4. \tag{2}
$$

In particular, suppose $P$ admits an independent addition of three vertices at cap $p+1$. If every edge of $P$ is critical, $|P|>4p$ and $p\ge3$, we obtain

$$
 M(2p+1)\ \ge\ |P|+M(p)+p+6. \tag{3}
$$

These statements have no comparison or equality assumption. The relevant Lean declarations are `raised_merge` and `triple_merge`.

## 2. Two more vertices on the ordinary merge

Here are the construction and proof of (2). Use the actual $P$ with its $r$ new vertices $D$ as the first input of [39 §§1–3](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Balanced.md). On the right take a least-edge extremizer $Q$ at $q$. Every edge there is critical, since deletion would otherwise preserve cap. Erasing an edge gives a $(q+1)$-set containing both ends, hence $q-1$ anchors. Expose $cd$ on a four-cycle with its other two vertices as witnesses, or in the absence of a four-cycle take two other neighbours of a vertex $c$ of degree at least three. Such a vertex exists by $M(q)\ge4q-4>5q/2$ and the two-fifths independence bound for paths and triangle-free cycles. In both cases the witnesses $z,w$ are in the endpoint rows $C,D'$ and their neighbourhoods $R,S$ restricted to the exterior outside $C\cup D'$ are disjoint. Here $D'$ denotes the row of $d$, distinct from the new left vertices $D$.

Delete both exposed edges with their endpoints. Let $A,B$ be the left endpoint rows. Match the $k$ left anchors $x_i$ to any $k$ right anchors $y_i$, adding the edges $x_i y_i$ and independent $f_i$ with rows the unions of the old open neighbourhoods of the mates. These include the contacts to $D$. Put $X_F=\{x_i:y_i\in F\}$. The six sites are exactly those of 39.

| Site | Left | Right | Other sites adjacent |
|---|---|---|---|
| 0 | $A$ | $R$ | 125 |
| 1 | $B$ | $S$ | 034 |
| 2 | $X_S$ | $C$ | 03 |
| 3 | $X_R$ | $D'$ | 12 |
| 4 | $A$ | $C$ | 15 |
| 5 | $B$ | $D'$ | 04 |

Rows avoid internal edges, including the matching, and adjacent sites have disjoint rows. The matching itself creates no triangle by anchor independence. The cap is $p+q+1$ by 39, with $p+1$ on the left. In detail, replace each selected $f_i$ by an unused mate, preferring the left. All missed endpoint rows stay missed. Single sites permit one endpoint and pairs one on each side. In the only triples $034,125$, the right side can add two vertices, the witness and the endpoint opposite it. For $034$ a refill cannot reintroduce $R$ since $3$ excludes $X_R$, and likewise for $125$ with $S$. The left restores one endpoint.

**Additional rows.** Add two mutually nonadjacent vertices, with rows

$$
 D\cup\{2,4\},\qquad D\cup C\cup\{3,5\}.
$$

Each is independent. In particular $D$ contains no anchor and sees none of the six sites. Sites 3 and 5 miss $C$. In the ordinary merge without $D$, $C\cup\{2,3,4,5\}$ is a bipartite hit.

* If either new point is selected, $D$ is absent. The remaining old graph is precisely the merge on $P,Q$, of cap $p+q$.
* If both are selected, $C$ is missed and only sites 0 and 1 remain, an adjacent pair. In the refill $c$ is always available, and either remaining site if selected also pays for a left endpoint. The old selection has size at most $p+q-1$.

This proves the cap. The order is $(|P|+r-2)+(M(q)-2)+k+6+2$. Equivalently, first construct the ordinary merge, lift each left row by adjoining all $f_i$ for which it contains $x_i$, then join the $r$ new vertices to both new points on the other shore. This is the $K_{3,2}$ test on that same merge when $r=3$.

For (3) the three rows cover at most $3p$ vertices and their complement has size greater than $p$, so it contains an edge $ab$. Its criticality supplies $k=p-1$. Use $q=p$ in (2). In particular an improvement comes at the required rank itself.

## 3. Consequences at rank $p$

Assume only the last equality of (1) and $p\ge10$. The 35-vertex graph at eight and the four-point step give $m\ge4p+3$. Take any extremizer $P$ and thin it to an inclusion-minimal spanning subgraph of cap $p$. For now work in that subgraph. It admits no independent triple addition at cost one, by (3).

**Common top and common neighbour.** For distinct nonadjacent $x,y$, take independent supersets $U\supseteq N(x)$, $V\supseteq N(y)$. Some top avoids $U\cup V$. Otherwise the three rows

$$
 U,\qquad V,\qquad \{x,y\}
$$

work. Each other pair covers a closed neighbourhood and all three cover both, so an old selection missing all three can add both vertices. Any top avoiding $U\cup V$ must contain $x,y$. In particular the two vertices have a common top. If they lack a common neighbour one may take $U=N(x)\cup\{y\}$, impossible. This proves diameter two.

Consequently **no edge could have been thinned**. Adding any missing edge to this subgraph would create a triangle. The original extremizer itself is critical and maximal triangle-free, and the triple prohibition and common-top assertion hold for it. This argument works independently for every same-order modification preserving the cap. It does not assert criticality of a specified output at any other rank.

**Degree and traces after changes.** For every $v$,

$$
 m-1\le\sum_{w\in N(v)}d(w)\le p\,d(v),
$$

by covering the other vertices out to distance two and using neighbourhood independence. Thus $d(v)\ge5$. More generally, a hit of size $\delta$ leaves an extremizer at $p-1$, since the remainder has that order and cap. At $\delta=5$ no such hit can be a closed neighbourhood.

For every independent row $W$ and every vertex $v\notin W$ with a neighbour $w\in W$, **some top through $v$ misses all of $W$**. Otherwise use $N(v),N(w),W$. A top missing an open neighbourhood contains the centre, so each pair hits. A near-top missing the three rows omits $v$ since $v\in N(w)$ and can take $v$, again impossible. Thus deleting any maximal independent set leaves every remaining point covered by old tops. In particular this holds when deleting any one top. Taking $W=N(y)$ and any $v$ at distance two from $y$ recovers their common top.

The same-order version is useful on a fixed retained graph. Remove $v$ and write $E=P-v$. Every independent $H\subseteq E$ hitting the independent $p$-sets of $E$ may serve as the new row of $v$. Then $H$ must be maximal independent in $E$ by diameter two, and every $x\in H$ has a private $p$-set of $E$ meeting $H$ in exactly $x$ by edge criticality. Moreover each $y\in E-H$ lies in a $(p-1)$-set of $E-H$ by the common top through $v,y$. These are simultaneous tests for each proposed row.

## 4. The expansion family and the five-point boundary

For a cap-$j$ input $J$ expose $cd$ and use $C,D',R,S$ as in §2 on this input. In $E=J-\{c,d\}$ add adjacent $r,s$ with rows $R,S$ and two induced edges $u_0v_0,u_1v_1$ with rows

| $i$ | $u_i$ | $v_i$ |
|---|---|---|
| 0 | $C+r$ | $D'+s$ |
| 1 | $C+s$ | $D'+r$ |

By [65 §2](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md) this graph $J^+$ has order $|J|+4$ and cap $j+1$. Indeed the only independent triples on the six sites are $r,v_0,u_1$ and $s,u_0,v_1$, recovering two old vertices via their respective witnesses. The two-edge exposure in §5 uses exactly these edges, with no subsequent edge minimization.

**Upper input.** For every rank-$p$ extremizer $J$, (1) makes each such $J^+$ extremal. Every four-point hit of its tops leaves a rank-$p$ extremizer. Thus **every four-point hit induces a graph of independence at most two**, since three independent points of the hit would be an independent addition to that extremizer. The only possibilities are two disjoint edges, a four-vertex path and a four-cycle, by triangle-freeness and the absence of an isolated vertex. For instance the complementary four sites to $u_i,v_i$ induce two disjoint edges and deleting them recovers exactly $J$. All four-point hits in *any* rank-$(p+1)$ extremizer obey this test.

There is also a test on the actual $E$. Retain $u_0,v_0$ as $c,d$. The four further rows are $R+c,S+d,C,D'$. The only edges on their four vertices are the first pair and the last pair. If every independent $p$-set of $E$ meets $R\cup S$, there must exist independent $(p-1)$-sets in **both** $E-(R\cup S\cup C)$ and $E-(R\cup S\cup D')$. Indeed the first two rows then hit $J$'s tops together. Either one paired with either of the last two also hits, since the corresponding sites are independent in $J^+$. Apply the triple prohibition to the first two with either remaining row. It forces the missing near-top. This uses no assertion that a new site edge is critical.

**Lower input.** Now assume $\delta=5$. Let $T$ be any rank-$(p-1)$ extremizer.

1. No independent addition of four points to $T$ costs at most one. Otherwise add one more vertex joined exactly to the four. It is triangle-free, and using that vertex leaves only $T$ available. This realizes $M(p)=|T|+5$ with a vertex of degree four, contrary to §3.
2. Suppose three independent rows do give an addition at cost one. Their union must dominate $T$. Otherwise the two rows $\{x\},N(x)$ at an undominated $x$ are disjoint from their union. Join these two new vertices completely to the three, obtaining a $K_{2,3}$ over $T$ at cap $p$. The singleton row again yields degree four. More generally take any bipartite hit disjoint from the three rows and use its two colour classes instead. For each of the six cross edges, some old top must miss exactly the two rows of its endpoints. Indeed deleting that edge in the rank-$p$ extremizer forces a $(p+1)$-set using both ends and no other site. Each pair of rows on either shore hits. In particular **three pairwise disjoint closed neighbourhoods are impossible in $T$**, by the rows in 65 §5 with a singleton on the two-vertex shore. At rank $2p$ the same distance test already contradicts (1) by order. At $2p+1$ it would only give a bound at $2p+2$.
3. Consider **any** triangle-free graph $L$ of order $m-1$, cap $p$, with two induced disjoint edges and $p-2$ common independent anchors missing their four ends. This includes $T^+$ on an exposure with $p-2$ anchors. It has no independent hit. An extra point on that row gives order $m$ while retaining the two edges and all anchors. By 65 §3(1) with right input at $p$ this gives $2m+p+6$ at $2p+1$. The same proof forbids two disjoint independent rows each hitting all independent $p$-sets after removing a single vertex outside the four ends and chosen anchors. Restore two adjacent vertices using those rows. These statements apply unchanged after any rewiring preserving the stated hypotheses. In particular, on deleting either independent shore of the six sites of $T^+$ and any independent old set missing that shore's rows, a $p$-set must remain. For example after deleting $r,v_0,u_1$ and such a set $W\subseteq E-(C\cup D'\cup R)$, some nonempty subset $F$ of $s,u_0,v_1$ leaves an independent $(p-|F|)$-set in $E-W$ avoiding all rows of $F$. The empty choice is impossible by the old cap.
4. An independent addition of four points at cap $p+1$ to this $L$ must meet **every** edge having $p-1$ anchors, in the sense that at least one row contains an endpoint. Otherwise (2) gives $(m-1)+m+(p-1)+4+4=2m+p+6$. This applies to both induced edges, using one end of the other as an additional anchor. It combines the expansion and ordinary constructions at the same rank.

We do not assume every edge of an arbitrary lower extremizer is critical. The statements using exposed anchors apply on exactly the graphs carrying them. One can always first choose a critical spanning subgraph at the lower rank, then use the witness choice of §2 in that subgraph.

## 5. A simultaneous test on the two expanded inputs

Assume $\delta=5$. Use **either order** of a lower and upper input as in §4, expanded on legal exposures. Fix $p-2$ old independent anchors on each side outside the two original closed neighbourhoods, with any bijection. Denote the expanded graphs by $L,K$ and their caps by $\ell,h$ respectively, so $\ell+h=2p+1$. The left ends are $a_i,b_i$ with rows $A_i,B_i$ and the right ends $u_i,v_i$ with rows $C_i,D_i$ in the respective retained graphs. Right outer rows are $R,S$. Apply the matching rule of §2 to the retained graphs, including all contacts to $r,s$ on either side. Insert the following sites for each $i$.

| Site | Left | Right | Internal neighbours |
|---|---|---|---|
| 0 | $A_i$ | $R$ | 125 |
| 1 | $B_i$ | $S$ | 034 |
| 2 | $X_S$ | $C_i$ | 03 |
| 3 | $X_R$ | $D_i$ | 12 |
| 4 | $A_i$ | $C_i$ | 15 |
| 5 | $B_i$ | $D_i$ | 04 |

Add $03,12,20,31$ from copy 0 to copy 1, reading the two digits in that order. This is the graph of 65 §3. Its proof only needs the chosen matching to fit. In particular it works with $p-2$ pairs also when $K$ is the lower expansion. Indeed the rows are independent, adjacent ones are disjoint, and the cross matching blocks two triples. With no triple restore one endpoint per represented side in each copy. If $034$ occurs, refill to the left on $R$ as in §2. All $C,D',r,s,R$ on the right are missed. Restore $a_i$ on the left, and on the right restore $r$ and the corresponding member of $v_0,u_1$, taking both members if the other copy needs a right endpoint. A left endpoint in the other copy remains available when called for. For $125$ use $S,b_i,s,u_0,v_1$. This gives cap $\ell+h$ and the order is

$$
 (|L|-4)+(|K|-4)+(p-2)+12=(m-1)+(m+4)+p+2=2m+p+5.
$$

So every such graph is extremal. Here is a test stated entirely on the two retained pieces.

For each copy independently cross out either $24$ or $35$. Choose **any** independent old sets $U,V$ on the respective retained graphs such that

* no matched pair has both ends in $U\cup V$,
* $U,V$ avoid all the rows of the crossed-out sites, and
* every matched anchor has no neighbour in the chosen set on its own side.

For instance, in each matched pair one can put either end in $U\cup V$ provided it misses the crossed-out sites. This uses the independent anchor lists. There must be a simultaneous choice of one entry per copy from the following lists. The last column gives the points to add back in $L,K$ respectively. Here $-$ means none.

| Cross out | Remaining site choice | Add back |
|---|---|---|
| either | empty, 0, 1 | $(-,-),(a_i,-),(b_i,-)$ respectively |
| 24 | 3, 03, 15, 35 | $(-,v_i),(a_i,v_i),(b_i,v_i),(b_i,v_i)$ |
| 35 | 2, 04, 12, 24 | $(-,u_i),(a_i,u_i),(b_i,u_i),(a_i,u_i)$ |

The choices must avoid all four cross edges. **With the same pair of choices**, there must be independent retained sets $I,J$ avoiding $U,V$ respectively, occupying no matching edge, and missing every row of the chosen sites. Adding back the table entries to $I,J$ must give tops of $L,K$ of sizes $\ell,h$. Thus the alternatives can be checked against actual maximum-set traces, including the contacts of the outer witnesses and the redirects. There are 37 pairs of choices for each of the four ways of crossing out sites before the old-set tests.

To prove this, take all $f_i$, both pairs of crossed-out sites and $U\cup V$. Their union is independent by the hypotheses and the cross matching. An extremal graph of cap $k$ has a $k$-set missing every given independent set, since otherwise an extra vertex on that row raises its order at unchanged cap. Use this fact at $2p+1$. There are no $f_i$ to refill and no triples left. A singleton 4 or 5 would allow two restorations instead of one, exceeding $\ell+h$. All other choices are in the table and permit exactly the indicated count of restorations, forcing both caps attained. Conversely any such solution gives the required avoiding top in the doubled graph. Failure of just one test gives an independent hit, hence $M(2p+1)\ge2m+p+6$.

For $\delta>5$ this doubled graph is short of the equality by $\delta-5$. A single hit no longer suffices. The unrestricted three-row obstruction, the upper-input consequences, and [the witness test](Witnesses.md) still apply. The degree-four contradiction after adding five vertices to $T$ likewise needs $\delta=5$.

## 6. Handoff to 94 and replay

Use (2) for arbitrary caps with a specified exposure and (3) for critical inputs. In the six-constraint residual impose the conclusions of §3 on **every** $p$-extremizer. At $\delta=5$ also impose §4 on the lower input and the simultaneous §5 test on both orders. The first unresolved implication is whether these inputs force an independent triple addition at $p$, a four-point independent addition on the lower extremizer at cost one, or a failing joint trace test. No such implication or general comparison is proved.

**Lean.** [Return92.lean](Return92.lean) proves the actual graph construction for an independent set whose deletion lowers the cap (the `Drop` hypotheses). [Three92.lean](Three92.lean) proves (2), (3) and the triple prohibition with criticality and $4p<M(p)$ as explicit inputs. [Pairs92.lean](Pairs92.lean) proves the row test, common-top assertion and diameter-two conclusion on critical inputs. The passage to all extremizers, the other trace arguments, the 65 coupled input and the witness supplement are paper results. [Audit92.lean](Audit92.lean) checks ten declarations in `Erdos151.RamseyRelative.Gap.Return92`.

**Replay.** Use Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3, Bash, Git and GNU patch. [Inputs.txt](Inputs.txt) lists every historical input by commit, Git blob and path. From a repository with the listed Git objects run

~~~bash
d=RamseyRelative/Parallel/92-equality
python3 -B "$d/check.py"
bash "$d/replay.sh"
~~~

The alternative `bash "$d/replay.sh" --staged` reads the pinned files from the corresponding paths in an isolated overlay, checking the same hashes. This is the mode used here. Only the temporary Capacity copy gets the old compatibility patch. [Replay.txt](Replay.txt) records the run. The build uses the Std chain through [59](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Merge.md). [77's verification scope](../77-synthesis/Checks.md) covers the earlier numerical inputs separately.

**Finite controls.** [check.py](check.py) compares all bit masks against ordered extensions and also counts by branching on a high-degree point. It checks the doubled table, the exceptional set of the witness supplement with two independent restoration tests, and eight actual 23-vertex examples of (2), all of independence seven. The examples use three disjoint edges on the left and the eight-cycle with antipodal edges on the right. They test the construction without claiming extremality. No finite outcome is a solver premise in Lean.

**Provenance.** The refreshed `research/rr-77-synthesis` and the supplied reference were both `2769369847204c86047042aa5c5c99864268f210`. Direct Git transport failed TLS verification. The GitHub connector created the previously absent `research/rr-92-equality` at exactly that commit. The isolated local source snapshot and older papers were read through the connector with exact pins and blob checks. Besides the references above, the inputs include [60 §§2,5](../60-synthesis/Bridge.md), [59 Credit](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Credit.md) and [69](https://github.com/Drefetr/open-math-agents/blob/e4864bf5430e5c46b351187b459ea82e0151e535/RamseyRelative/Parallel/69-return/README.md). Only `RamseyRelative/Parallel/92-equality/` is part of the change.
