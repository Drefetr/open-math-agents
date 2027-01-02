# Balancing the two ends of a marked edge

There is a switch at **every** marked edge, with no bound on the chromatic number of either link. It gives two restrictions in the same graph.

* Exact maxima outside the edge must connect groups of contacts so that their marked degrees balance. This holds for **every choice of a pair of blockers per maximum**. It gives disjoint assignments of marked contacts, even when the two degrees tie.
* After those connections are made, the actual erasure witnesses must force inconsistent parity. When the edge has a single tip there must be a path between its two sides through the connections, for every choice.

The switch uses the exclusive-neighbour components of [PivotRedistribution](PivotRedistribution.md). The common contacts here are part of the marked edge under test. We first keep that edge and let the support on the two sides of a tip change independently. We then erase the edge. This avoids the star-colouring hypothesis of [ContactSwitches](ContactSwitches.md).

## 1. One graph and one exterior

At the least failing cap $C$ take a four-clique-free graph $G$ of maximum order $L(C)>M(C)$, minimize the number of marks, then maximize the triangle count and finally **maximize** the sum of squared marked degrees. Here $M(C)$ is the maximum triangle-free order at independence at most $C$. A mark is an edge in a triangle. Safety forbids triangles and edges in no triangle. One can minimize bare edges last. The arguments also work at any fixed failure order with these tie-breaks.

Take any marked edge $xy$, ordering its ends by marked degree $g(x)\ge g(y)$. Use
$$
 W=V(G)-\{x,y\},\quad D=N(x)\cap N(y),\quad
 A=(N(x)\cap W)-D,\quad B=(N(y)\cap W)-D.
$$
The tips $D$ are independent. Let $\mathcal K$ be the components of $G[A\cup B]$, including isolates. A switch flips any collection of components, changing every exclusive contact in them to the opposite endpoint. Keep $G[W]$, both contacts to every tip, and for now $xy$.

The exterior forbidden sets remain identical. In fact an exterior edge supported by an endpoint still has such support and conversely. Adjacent exclusive points flip together, and at a tip both contacts are kept. No four-clique appears. A triangle in one new link away from the other endpoint would have all its exclusive points in a single component and would already have been in one old link. A four-clique using both endpoints would need adjacent tips. An exclusive contact retains its marked or bare status at its new owner. Both contacts at a tip stay marked by $xy$.

Call a subset of $W$ safe here if it avoids the original bare edges and triangles, with tips frozen in $G$. Record two lists of **items**, originally owned by $x$ and $y$. For $x$ take each bare neighbour singleton in $A$ and each edge in $G[A\cup D]$. Use $B$ for $y$. Each item has an exclusive point and so belongs to exactly one component. Its owner flips with that component. It fires on $T$ if all its points belong to $T$.

## 2. All switches keeping the edge

Let $\mathcal T$ be the safe $C$-sets in $W$. Both owners have a firing item on every $T\in\mathcal T$, by the cap. After a switch keeping $xy$, cap at most $C$ is equivalent to both colours still firing on every $T$.

Indeed only an excess with a single endpoint can be new. For a selection taking both, the tips are excluded by $xy$, and the union of both lists of items is unchanged. The single-end test is exactly the two-colour condition.

For each $T$ choose **any** two firing items of opposite original owners. Join their components by an equality, allowing a loop, and contract all equalities. Call the resulting groups $P$. Every union of groups may flip freely with the edge kept. Define
$$
  w(P)=\#\{\text{marked contacts from }x\text{ into }P\}
       -\#\{\text{marked contacts from }y\text{ into }P\}.
$$

**Balance theorem.** For every pair choice and every group,
$$
        0\le w(P)\le g(x)-g(y),\qquad \sum_P w(P)=g(x)-g(y).       \tag{1}
$$
Flipping just $P$ transfers $w(P)$ units of marked degree from $x$ to $y$ and changes no other marked degree. It preserves total marks and cap. The change in the square sum is $2w(P)(w(P)-g(x)+g(y))$, proving (1). The sum follows by cancellation of the common contacts and the edge itself.

In particular, for each such compression one may inject **all** marked $y$-contacts in $B$ into distinct marked $x$-contacts in $A$, within their own groups. At a tie it is a bijection. A path in the group may use original exclusive edges and the chosen pairs across maxima. No disjointness of these paths is asserted.

Here is a version without choosing the pairs. Whenever a union $U$ of original components has negative weight, there is one exterior maximum whose firing items at one owner lie **entirely inside** $U$ and at the other **entirely outside**. Otherwise flipping $U$ keeps both colours everywhere and improves the square sum. In particular disjoint negative groups need at least half as many distinct witnessing maxima, since each owner has a nonempty firing list on any maximum.

### Which cross edges really need tying?

There is a stronger version even when the private neighbourhood is connected. Form a smaller graph $J$ on $A\cup B$. Keep all internal edges on each side. Keep a crossing edge $ab$ if any of the following holds:

* $ab$ itself is bare,
* either exclusive contact at its ends is bare,
* $a,b$ have a common neighbour in $A\cup B\cup D$.

Use the components of $J$ instead for the pair choices and contraction above. Then **every omitted crossing edge has both ends in one contracted group**, for every pair choice. Thus the exterior maxima must supply any missing connections. In particular if $J$ has $k$ components and the full private graph has $k_0$, there must be at least $k-k_0$ distinct exterior maxima. A spanning forest of the necessary joins gives that many different maxima with their own two firing items.

To prove this, first allow the restricted components to flip with $xy$ kept, respecting the chosen pairs. All old items still follow their owners because same-side edges were kept. An omitted crossing edge can now get both ends at one owner. Every such new triangle has three already marked contacts, counting the moved contacts at their new owners. No old support was lost on the exterior and no originally bare contact changed status. A new four-clique with one endpoint would have to use such a coalesced edge and a third point of $A\cup B\cup D$ adjacent to both ends, excluded by the last rule. Two endpoints still have independent common tips. A double selection gains no freedom since all old items persist, and each single-end test is secured by the chosen pair.

The old triangles are preserved in number. Triangles on one pivot move with their item and those on both pivots stay. Thus a single coalescence strictly increases the triangle count at unchanged order, cap bound and marks. Flipping one contracted group would do this if an omitted edge crossed groups. This proves the assertion. In particular after contraction the reduced and full constructions have the same groups for the same item pairs, so (1) applies unchanged. The full-component switches used in (1) never change the triangle count.

## 3. Erasing after the switch

Use the following fixed traces on the same exterior:
$$
 \mathcal D=\{T\cap D:\ T\subseteq W\text{ safe},\ |T|=C-1,\
                   \text{no item fires on }T\}.
$$
Each trace is nonempty, since otherwise both endpoints could have joined $T$ originally. This list can include sets which did **not** survive the original erasure. One must include them because a switch can restore support at a tip.

For any component assignment keeping cap in Section 2, call $d\in D$ split if its exclusive neighbours now see both owners. After erasing $xy$, a tip contact is bare precisely when that side has no exclusive neighbour of the tip. No other surviving edge changes status, since triangles using $xy$ only touched tip contacts. Hence an excess exists **exactly** when one trace in $\mathcal D$ consists entirely of split tips. Indeed a single endpoint cannot give an excess by Section 2, and a double excess needs $C-1$ old points with no item. Conversely the witnessing $T$ for any all-split trace takes both endpoints. This is an exact test for all switches preserving cap before erasure.

Fix any compression from Section 2. For each distinct trace choose one tip in it. Keep one Boolean variable $f_P$ for each group and one $b_d$ for each chosen tip, identifying repetitions. Give each exclusive point $a$ original owner bit $o(a)$, zero for $x$, one for $y$. Impose
$$
              f_{P(a)}\oplus b_d=o(a)
           \qquad(a\in N(d)\cap(A\cup B)).                         \tag{2}
$$
This makes each chosen tip unsplit. Isolated variables impose no requirements. Thus for **every** compression and every tip choice the signed incidence multigraph in (2) must contain a cycle with odd label sum, including possible parallel edges. Otherwise propagate bits from a root in each component. The switch followed by erasure then preserves cap with strictly fewer marks. Conversely for this compression a successful erasure yields a consistent choice by picking one unsplit tip per trace. The parity test is exact within the compression.

For a single tip $d$ this requires a group containing both an $A$-neighbour and a $B$-neighbour of $d$. Thus for **every** pairing there is a connecting path. The same conclusion holds if one fixed tip belongs to every trace. In the general case the odd cycle uses distinct chosen tips and distinct groups. It can be lifted by paths inside those groups, using distinct maxima on the equality edges because each maximum supplied just one pair. Its distinct tip nodes can likewise be assigned distinct traces that chose them. These are common-graph certificates, not a claim that their union is safe.

## 4. Arbitrarily complicated links and a necessary switch

Take any two disjoint connected triangle-free graphs $A,B$, each with at least two points, and designate $a\in A,b\in B$. Use $x,y,d$ forming a triangle, join $x$ to all of $A$ and $y$ to all of $B$, and join $d$ to $a,b$. Give each point $p$ of $A\cup B$ a private leaf $l_p$. Finally add $w$ adjacent to $x,l_a,l_b$ only. Write $m=|A|+|B|$. This is four-clique-free. The links at $x,y$ contain the prescribed graphs and require no colouring in the argument.

The rank is $C=m+2$. At most one of each point and leaf is selectable, at most two of $x,y,d$, and selecting $w$ excludes $x$. To exceed $C$ with $w$ one would need $y,d$ and a full set of $m$ choices. This forces $b$ since $l_b$ is excluded, contradicting the triangle $ydb$. All leaves with $x,y$ attain $C$. Erasing $xy$ alone fails on all leaves with $x,y,d$, since both contacts to $d$ retain support.

Every exterior maximum takes $w,d$ and all $m$ choices, thus $a,b$ in particular. Such maxima exist by taking all remaining leaves. Pair the bare item $w$ with $db$ on each. The component $A$ is free to flip. Move it to $y$. Both colours still fire, while $d$ now sees only one owner on its exclusive neighbours. Erasing $xy$ succeeds. The exterior constraints and both high-chromatic subgraphs are retained. These controls are below Ramsey order. They test an erasure that needs a prior change of ownership, not universal descent.

### A witness can appear only after switching

Use two exclusive components, the edges $pp'$ and $qq'$. Give $p,p',q$ to $x$ and $q'$ to $y$. Keep $xy$ and two common tips $d_0,d_1$, with $d_0$ adjacent to $p,q$ and $d_1$ to $p',q'$. Add one private leaf to each exclusive point. Finally add adjacent points $r_0,r_1$ with $r_j$ adjacent to $d_j$ only besides the other $r$. No other edges occur.

The graph is four-clique-free. Rank is seven. The four leaf pairs pay at most four, and the tips with the $r$ points pay at most two since the $d_jr_j$ edges are bare. With both endpoints one can take no tip and at most one $r$. Both endpoints, all leaves and one $r$ attain seven. There is no exterior seven-set. Each singleton trace $\{d_j\}$ occurs on the four leaves, $d_j$ and $r_{1-j}$.

The first tip is split exactly when the two component bits differ, the second exactly when they agree. Thus one of the two singleton traces always yields an excess after erasure. Initially only the second singleton can do so. Testing only initially surviving witnesses would incorrectly accept a one-component flip. The signed cycle uses two tips and two groups. This local obstruction is below failure order.

[Finite checks](pivot_balance.py) compare the two tests with recomputed forbidden sets. The unresolved configurations have to pass both (1) and the signed-cycle test for every choice. In particular a single large component of $J$ containing neighbours on both sides can obstruct alignment without using any exterior maximum. The argument does not rule that case out.
