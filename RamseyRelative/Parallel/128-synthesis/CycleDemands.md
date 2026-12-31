# Prescribing a cycle with branches

**Theorem.** In a graph of maximum order at its safe cap take labels at pairwise distance at least three. Prescribe a cycle of length at least four on them. Each demand asks for a three-edge path between its endpoints. All internal vertices must be distinct. Failure has exactly two possible forms.

* **Forced choices.** One demand has a unique path. Select its two internal points and one neighbour of each remaining label. Every available path on every demand uses at least one of these selected points.
* **Parity.** At each label just two neighbours participate. Across each demand the options are a perfect matching of the two pairs of neighbours. Traversing a path and switching to the other neighbour at its end gives a permutation around the cycle with no fixed point.

Each condition suffices for failure. In the first case the unique path spends two points and all other paths need one each. Here and below the choices in the first condition are existential.

**Marked case.** If all edges incident to the labels and all middle edges between consecutive neighbourhoods are marked, the cycle always routes. This applies to cycles of arbitrary length at least four in a graph without bare edges. There is also a conclusion in the opposite regime. With marks minimized at maximum order, an even cycle on unmarked labels always routes if even one demand has a marked middle edge.

The proof allows trees attached at the cycle vertices. In that case the classification applies to classes of available neighbours defined in section 2. The first regime above is stated for the plain cycle. The second also works with branches when all labels are unmarked.

## 1. One order inequality

Write $L(C)$ for the maximum order of a four-clique-free graph with safe rank at most $C$, where safety forbids bare edges and triangles. Use order $L(C)$ throughout, as in [DistanceRecovery](DistanceRecovery.md). No value of $C$ or of $L(C)-M(C)$ is prescribed.

Let the demand graph be a cycle of length $m\ge4$ with arbitrary trees attached. A port is a neighbour of a label. Port sets of different labels are disjoint and outside the labels. Each allowed middle edge is a pair of ports in the two corresponding sets. Use all middle edges, or restrict to any [fixed obstruction projection](PrescribedForests.md#1-joint-statement) before starting. For a set $D$ of ports, let $h(D)$ count demands whose entire list is hit by $D$. Then
$$
                              h(D)\le |D|.                         \tag{1}
$$

Delete $D$. For each blocked demand the surviving pair of rows is legal with statuses frozen in the original graph. This means their union contains no original bare edge or triangle and every original bare neighbour of either label is isolated in that union. We show how to gain a site per blocked demand.

Use singleton sites for all labels with their trimmed neighbourhoods. When the whole cycle is blocked, join its singleton sites in a cycle and for each edge $i,i+1$ add a site requesting both, joined just to singleton $i-1$ (cyclic indices). A site takes the union of its requested rows. This graph of sites is triangle-free with disjoint rows across each adjacency. Each independent selection requests at least its own cardinality in distinct labels. Indeed, if all pair sites occur no singleton can occur. Otherwise the selected pair edges form paths. An endpoint of a selected edge cannot occur together with the other endpoint as singletons. In a path of at least two edges every vertex except the last two in cyclic order is excluded as a singleton by the following edge site. Thus at most one singleton occurs per path, and isolated labels pay for themselves.

If the cycle is incomplete start with just singleton sites. In either case each remaining blocked demand joins different components when processed. Join its singleton sites and add a site on their union adjacent to all their former site neighbours. The two components have disjoint port sets. The [forest construction](PrescribedForests.md#3-paying-for-all-ranks-and-blocked-demands-in-one-graph) therefore preserves the site conditions and the counting rule. In particular a selected new site can be exchanged for a missing endpoint in the previous site graph.

As there, installing the rows gives a four-clique-free graph. Every site edge is bare, surviving old bare edges stay bare and all requested labels can return together to the selected exterior. The order gain is $h(D)-|D|$, proving (1). If all labels are unmarked and marks minimized, equality implies **every port in $D$ is unmarked**. All installed contacts are then bare and deleting a marked port would strictly decrease marks.

## 2. Removing the branches without freezing a routing

At cycle vertex $i$ let $B_i$ denote the attached tree rooted there, including $i$ but no cycle edges. By the [prescribed forest theorem](PrescribedForests.md) each tree routes completely. Write $P_i$ for the root ports. For $U\subseteq P_i$ let $f_i(U)$ be the maximum number of tree demands routable while avoiding $U$. Define
$$
                r_i(U)=|U|+f_i(U)-|E(B_i)|.
$$
This is the minimum **net cost** of a deletion in this tree containing $U$, counting one credit per blocked tree demand. Indeed apply the forest cut formula after removing $U$ from the available ports. The minimizing deletion may include ports at descendants.

Here are details of the local rule. Give each child a list of root ports that reach some child port avoidable by an optimum in the child's own subtree. Let $N(S)$ denote the union of lists for a child subset $S$. By the [branch recursion](PrescribedForests.md#combining-branches) the child subtrees contribute their full optima and the additional gain is a maximum matching to root ports outside $U$. To see why, any suboptimal child solution can drop its incoming edge and recover a full child optimum without loss. The matching deficiency formula gives
$$
                 r_i(U)=\min_S\big(|N(S)\cup U|-|S|\big).            \tag{2}
$$
This function vanishes at the empty set, is monotone and increases by at most one per added port. It is submodular. For minimizers at $U,V$ use the union and intersection of their child sets as candidates at $U\cup V,U\cap V$. The union of the counted sets is exact and the intersection contains the new intersection candidate.

Discard ports of singleton cost zero. They cannot be spared by a full branch routing. Among the others identify two ports if their joint cost is one. This is an equivalence relation by submodularity on overlapping pairs. A whole class costs one by repeated union, and all discarded ports together cost zero. Two surviving ports can be spared simultaneously exactly when their classes differ, since this is equivalent to $f_i(\{x,y\})=|E(B_i)|$ for distinct ports.

Replace each cycle list by its pairs of surviving classes, forgetting multiplicities. A cyclic choice with different incoming and outgoing classes at every label is equivalent to a full routing. Each chosen pair can use an arbitrary realizing physical edge, and the two ports at each label can then be spared by a single branch solution.

For any set $Q$ of classes, let $h_0(Q)$ count reduced cycle lists hit completely. Then
$$
                         h_0(Q)\le |Q|.                              \tag{3}
$$
In each tree delete all discarded root ports and all ports of selected classes, extending this deletion to attain its minimum net cost. By (2) and submodularity the summed net cost is at most $|Q|$. All counted cycle demands are blocked physically. Apply (1). At equality in (3) the combined physical deletion is tight in (1), so in the unmarked-label minimal case every discarded port and every port of a selected class is unmarked.

## 3. Exact classification on the cycle

Work with the reduced lists, writing a class simply as a value. In a consecutive sequence of demands, require neighboring choices to use different values at the shared label. On an open sequence the two ends are unconstrained, even when they represent the same label.

**Every open sequence of at most one lap works.** Otherwise take a shortest failing interval. Propagate the possible arrival values from the first edge. Two or more possible arrivals permit every choice on the next edge. This would restart the calculation there and contradict shortestness. Thus after each edge except the last there is a unique possible arrival $x_j$. Every option on an intermediate edge either departs from the preceding $x_{j-1}$ or arrives at $x_j$. Every first option arrives at $x_1$ and every last option departs from the preceding value. The interval therefore has all its lists hit by fewer values than edges, violating (3). An empty list violates (3) directly.

**If any finite interval fails**, use the same shortest-interval argument on the periodic sequence. Its length $l$ exceeds $m$. The arrival $x_m$ must block every option on edge $m+1$. Indeed if $l>m+1$ and any option survives, its arrival is $x_1$ because this repeats the first edge. Restarting at edge $m+1$ now gives the same possible arrivals and a shorter failure. Hence $l=m+1$. The first edge has only the pair $(x_m,x_1)$, and $x_1,\ldots,x_m$ hit the whole cycle. This is the forced case.

**Otherwise arbitrarily long intervals work.** Finiteness gives a periodic solution on some positive number of laps, by repeating a state at the same phase and following the segment between occurrences. Minimize the period in laps. If a single lap fails, at every label the arrival at any visit must equal the departure at every different visit. Otherwise one can splice those visits to obtain a shorter closed solution. Three or more visits would make all departures equal and force an arrival equal to its own departure. Thus the period is two, using two different values at each label, each once as arrival and once as departure.

There are no additional pairs on any edge. Removing its two occurrences leaves two runs of $m-1$ edges, each of which could be closed into one lap by an option avoiding the arrival at its tail and the departure at its head. Those two forbidden tail values are distinct across runs, as are the two forbidden head values. To fail on both runs an option must agree with one run at the tail and the other at the head. There are only two such pairs, already used. This gives the perfect matchings of the parity case. Following each matching and switching to the other value gives a full lap exactly when the composite fixes a value.

Conversely a forced pattern spends at least $m+1$ distinct selected values out of $m$ available, and the parity pattern fails by its permutation. A failed cycle therefore costs exactly one demand at maximum order, since dropping any cycle edge leaves a forest.

## 4. Consequences for actual marks

For the first regime of the theorem use all physical paths and no branches. Each port is its own class. If both endpoint neighbourhoods and all edges between them have only marked contacts to the labels and across the two rows, the only possible obstruction to their union is a triangle. Some obstruction must exist, since an already legal demand violates (1) with empty deletion. A crossing triangle supplies two distinct middle edges sharing a port. If this holds at every demand, no demand is a singleton and the parity pattern is impossible. In fact the same conclusion needs only two options on every demand and two sharing a port on at least one demand.

For the second regime take all labels unmarked, minimize marks at maximum order, and use all options. The forced pattern gives equality in (3) by selecting its $m$ values. For even $m$ the parity pattern also gives equality by taking both values on alternate vertices. In either case all discarded ports and all selected classes consist of unmarked points by section 2. Every cycle option meets one of them. Thus every physical middle edge on the cycle is bare. One marked middle edge suffices to force success. For odd parity cycles the alternating deletion is unavailable, so the same argument is not asserted there.

## 5. Limits of the cut alone

Both failures survive the abstract cut inequality. The parity construction uses two ports per vertex and perfect matchings with the specified twist. Each blocked demand costs at least two incidences, each deleted port pays at most two incidences. For the forced construction use values zero and one, a single pair $(0,0)$ on one edge, and $(0,1),(1,0)$ on each other edge. All zero values certify failure. Blocking $s$ edges needs at least $2s-1$ incidences, hence at least $s$ deletions. Both systems are realizable by joining labels to their private ports and installing the listed middle edges, giving triangle-free graphs for $m\ge4$. These examples have no maximum-order claim.

[Checks](cycle_demands.py) test the recovery sites, both obstructions, and comparison with direct routing after branch choices. The classification is a paper proof. It leaves open whether maximum order forces additional constraints on the surviving patterns or excludes the concentrated case of the original comparison.
