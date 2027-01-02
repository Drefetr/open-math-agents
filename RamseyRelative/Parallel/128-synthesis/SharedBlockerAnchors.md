# One Ramsey anchor for a group with shared neighbours

The empty contact records in [RamseySplitTraces](RamseySplitTraces.md) can occur when every label pair has a common neighbour. We give a different construction in that regime. Spend one template vertex per group. There is no upper bound on the number of common neighbours. Failure now requires **two blocked labels and disjoint blockers in the same selection**, with a qualification about which label owns each blocker. At a smaller cap an order surplus forces many such records simultaneously.

## 1. Installation

Let $H$ be four-clique-free of safe rank at most $r$. Safety excludes bare edges and triangles. Partition an independent label set $P$ into $b$ nonempty groups $P_i$. Use any triangle-free graph $Q$ with independence number $b$ and independent anchors $a_1,\ldots,a_b$. We may use $|Q|=M(b)$, the largest triangle-free order at that independence bound.

Keep $H$ and the nonanchors of $Q$. For each $x\in P_i$ install an independent site $z_x$ with neighbourhood
$$
 R_x\ \cup\ (P_i-\{x\})\ \cup\ N_Q(a_i),\qquad
 R_x=N_H(x)-N_H(P_i-\{x\}).
$$
Here $N_H(S)$ is the union of the open neighbourhoods. In contrast to [AnchorFibres](AnchorFibres.md), the anchor itself is removed and **all** shared contacts within its group are omitted at the copies. Each peer contact is bare by the definition of $R_x$. Template contacts are bare. The only new triangles consist of one site and an edge of its exclusive row, already tipped by $x$. The row is triangle-free by four-clique exclusion in $H$. Hence the output is four-clique-free and safety on old sets is unchanged. The order is
$$
                       |H|+|Q|-b+|P|.                              \tag{1}
$$

## 2. Joint restoration price

Take any safe output selection. Write $T$ for its old part, $J$ for its nonanchors, $S_i$ for the labels of selected sites in group $i$, and $g$ for the number of nonempty $S_i$. Then $|J|+g\le b$ by adjoining the corresponding anchors to $J$. If $|S_i|\ge2$, **no** old point of $P_i$ lies in $T$, by the bare peer contacts.

For each $x\in S_i$ in such a multiple group record all original blockers at $x$ in $T$:

* a selected bare neighbour singleton,
* a selected pair spanning a link edge at $x$.

Each contains a point outside $R_x$ shared with some other label of $P_i$. Otherwise a selected bare neighbour would still be bare at the site, or a selected pair would complete a triangle there. The other label need not have a selected site.

Let $h$ count the multiple groups. Form a hypergraph with edges $\{x\}\cup B$ for every recorded blocker $B$ at $x$. A cover pays either by abandoning a label or by dropping old points. If its minimum size is $\tau$, the output selection has size at most
$$
                           r+b+\tau-h.                             \tag{2}
$$
Indeed ignore each singleton group's site, drop the paid points of $T$ and insert every unpaid label of a multiple group. The result is safe in $H$ because all old blockers were covered and the labels are independent. Its size is $|T|+\sum_{|S_i|\ge2}|S_i|-\tau$ using a minimum cover. Add back the number of singleton groups and $|J|$ to get (2). The cover is common to all groups but can change with the selection.

In particular the installation works at cap $r+b$ whenever these covers cost at most $h$. One unit suffices within a group if all its blockers have a common point, or if just one label is blocked. Both decisions may depend on the same actual $T$.

## 3. Small physical obstruction and packing

A group costing more than one has a certificate on **two selected labels and at most four points of $T$**. The blockers have no common point, and at least two labels are blocked. A pairwise intersecting family of singletons and edges either has a common point or contains a triangle of edges. The latter is impossible in $H[T]$. Choose disjoint blockers. If they have different owners we are done. Otherwise take a blocker of another owner. If disjoint from either, use that pair. If it meets both, it is a pair inside their union. Record all three. Thus it would be incorrect to insist that the disjoint pair itself always has distinct owners.

For an actual example take a path $a,b,c,d$ and independent labels $x,y,z$ seeing respectively all four, $b,c$, and $a,d$. Give $z$ a private leaf $w$. The graph is four-clique-free of rank five. Without $z$ the path and $w$ attain five, and taking $x$ limits the selected path to two points while taking only $y$ of $x,y$ limits it to three. Taking $z$ rules out $a,d,w$. In one group use $T=\{a,b,c,d,w\}$ and select the sites of $x,y$, giving seven points against a budget of six. The only disjoint blocker pair is $ab,cd$, both owned by $x$. The third label makes the end contacts shared even though its own site is absent.

These certificates can be screened locally. For two labels in one group take two or three such blockers with safe union $U$ disjoint from the group. Require that both sites pass $U$, meaning that $U$ avoids the isolates and contains no edge of each exclusive row. These tests are necessary by the installation, and sufficient for the two sites to coexist with $U$. The test does not assert that $U$ extends to a large selection.

Two packing conclusions use different quantifiers.

* If (1) exceeds the maximum order at cap $r+b$ by $s>0$, any transversal of local certificates by old blocker points and installed sites has size at least $s$. Delete a smaller transversal **after** installation. A surviving excess was already safe before deletion and gives a certificate avoiding the transversal by (2). Hence a maximal disjoint packing has size at least $\lceil s/6\rceil$. The selections witnessing different records may differ.
* If a single output selection has size at least $r+b+d$ with $d>0$, it contains at least $\lceil d/6\rceil$ physically disjoint certificates. Indeed greedily take a maximal packing among its actual certificates. Pay every used old point and abandon every used label at cost at most six per certificate. Among the remaining unhit blocker constraints each group now costs at most one, since another certificate would be disjoint. Thus $\tau\le h+6|\text{packing}|$, giving the claim by (2). Here all labels are distinct and outside $T$, and all blocker points coexist in $T$.

At a least failing cap $C$, suppose $r+b+d-1<C$ and (1) exceeds $M(r+b+d-1)$. Smaller-cap comparison forces the **second** conclusion. This uses the actual rank of the output without extrapolating any individual Ramsey jump. If $r+b=C$ use the maximum order $L(C)$ for the first conclusion.

## 4. A test at every vertex of a maximum-order graph

Take $G$ of order $L(C)$, choose any $v$, put $H=G-N_G[v]$, $r=C-1$, $b=1$ and take $Q$ to be an edge. Every intrinsically safe set of $H$ can take $v$ in $G$. For every independent $P$ in $H$ with $|P|>\deg_G(v)$ the installation gains $|P|-\deg_G(v)$ vertices. Thus in one actual safe $T$ of $H$ there must be a certificate as in Section 3. In fact it occurs with a set $S$ of at least two passing labels satisfying
$$
      T\cap P=\varnothing,\qquad |T|+|S|\ge C+1.
$$
The nonanchor is excluded when a site is used. Without a site the old cap plus one suffices. The first packing conclusion also applies with $s=|P|-\deg_G(v)$.

At equality $|P|=\deg_G(v)$ the same single-witness conclusion holds if $G$ minimizes marks at maximum order and the number of nonisolates summed over the exclusive rows is less than the marks lost on passing to $H$. This sum counts all new marks exactly. These tests need no designated maximum of the original graph.

## 5. Separation from deleting all common neighbours

Take $b$ disjoint copies of the complete tripartite graph with part sizes $p,p,1$, $p\ge3$. Use the first part of each as one group. Every pair in a group has $p+1$ common neighbours. All exclusive rows are empty. Every blocker is a pair containing the singleton of that component, so (2) gives cap at most $2pb+b$ and order
$$
                         b(2p+1)+M(b)+b(p-1).
$$
The old rank is $2pb$ since a safe set uses at most two parts per component. The bound is attained by taking the second part and singleton in each component and all sites.

Even allowing arbitrary preliminary deletion and rechoosing all labels, the separated-fibre bound of AnchorFibres with the same $b$ can add at most $M(b)+b^2$ **net**. In any surviving component with two or more parts, independent labels lie in one part and every two have a common neighbour, allowing at most $b$ labels there. To leave just one part costs at least $p+1$ deletions for at most $p$ labels. Sum over components. Thus the new gain exceeds that bound by an unbounded amount for fixed $b$. This compares those two constructions only. The input is below Ramsey order.

[Checks](shared_blocker_anchors.py) test the installation and the joint price on actual selections. The open step is to exclude the simultaneous blocker certificates, or to find a sufficiently large independent pool without them, at first-failure order.
