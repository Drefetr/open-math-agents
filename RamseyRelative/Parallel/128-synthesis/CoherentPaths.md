# Routing a whole path inside one selection

The [pooled network](ExchangeFlow.md) pools edges before computing flow. Here we route first, then match the endpoints. **Every resulting path has a single actual witness for all its steps.** Distinct paths may have different witnesses and may reuse intermediate resources. In the strict balance branch there is also a fractional packing respecting all the physical capacities, and a full integral endpoint matching with a bound on the total number of intermediate steps.

A family in Section 4 has full pooled flow with every label in a maximum. The new construction gains an unbounded number of vertices by deleting one common endpoint.

## 1. Separate the selections before routing

Delete $k$ vertices from a four-clique-free graph $G$ of safe cap $C$, and recompute bare edges and triangles in the remainder $H$. Let $I$ index disjoint independent classes of identical open neighbourhoods, of sizes $w_i$. Use a safe base $T$ disjoint from them and write $O$ for the ordinary vertices outside the labels and $T$. Give each label an integer request $h_i\ge0$, with $h(B)=\sum_{i\in B}h_i$ and $b=h(I)$.

Each maximal safe selection $S$ takes whole classes. Write $A=A_S$ for those present, $d=C-|S|$ and $r_S=h(A)-d$. Work only with $r_S>0$. In this selection choose disjoint sets
$$
 R_i(S)\subseteq (T-S)\cap N(i),\qquad |R_i(S)|=w_i+h_i\quad(i\in A).
$$
This is the only omission hypothesis. Ownership can change across selections. Existence is a capacitated bipartite matching test inside each $S$.

Make the network of ExchangeFlow on this selection alone. The source feeds each $i\in A$ up to $h_i$, and $i$ feeds each of its assigned points with capacity one. For every forbidden clique in $S\cup\bigcup R_i(S)$ choose one assigned point $t$ and one vertex $y\in S-T$ of the clique. Both exist by safety of $S$ and $T$. Join $t$ to the entry of $y$ with capacity $b+1$ unless $y$ belongs to the owner of $t$. Each entry has capacity one to its own label, or to the sink for ordinary vertices.

**The local flow is at least $r_S$.** In a minimum cut write $B$ for the source-side labels, $u_i$ for the number of sink-side assigned points at $i\in B$, and $Z$ for the entries crossing to the sink side. The cut costs
$$
                 h(A-B)+\sum_{i\in B}u_i+|Z|.
$$
Remove $Z$ and the labels of $B$ from $S$, restoring the source-side assigned points of $B$. A surviving conflict would have its chosen point restored and its chosen entrant removed, by the high-capacity arc or the owner rule. The resulting safe set has size $|S|+h(B)-\sum u_i-|Z|$, proving the bound. Fix **any** $r_S$ integral paths, discarding cycles. All their assigned points, intermediate entries and ordinary terminals are distinct within $S$.

## 2. Global recovery and a more general payment

Create a bipartite graph with label capacities $h_i$ and unit capacities on $O$. Record $iy$ for each chosen path starting at $i$ and ending at $y$. Retain its whole witness. If the maximum matching size is $f$, order
$$
                         |G|-k+b-f                                  \tag{1}
$$
is attainable at cap $C$.

Indeed let $B$ attain $b-f=h(B)-|N(B)|$ by the capacitated matching cut. Give each label in $B$ its requested extra copies and delete $N(B)$. In every active $S$ at most $d$ source units were unused. Hence at least $h(A\cap B)-d$ distinct points of $N(B)$ occur together in $S$. This pays the entire excess. Inactive selections already fit. The independent-class projection of [VariableCopies](VariableCopies.md) gives the cap since induced deletions cannot create a safe selection that was forbidden before. A full matching at $k=0$ is therefore necessary at maximum order for **every** simultaneous choice of the local path lists.

If each assigned point has one fixed owner across selections, we can additionally require distinct first points. Use a network from the source to the label (capacity $h_i$), then to its possible first points (unit capacity), then to the ordinary terminals of the chosen paths with that first point (capacity $b+1$), then to the sink (unit capacity). A minimum cut pays for labels outside $B$, first points cut at labels in $B$, and terminal set $Z$. Reduce the requests in $B$ by their counts of cut first points, truncated at zero, and delete $Z$. In each local path list delete the paths starting at cut first points. At most that many units per label have been lost, so the same argument gives (1) with the new flow value. The first point determines the label, hence each arc to a terminal still gives a whole path.

**Paying inside paths.** Give every request a distinct token at its label and use distinct tokens on its local paths. A path may be hit by its token, a pair $(i,t)$ specifying an assigned point and its owner along the path, an intermediate entry, or its terminal. A hitting set of cost $q$ over the recorded paths gives order at least $|G|-k+b-q$. Charge a token or an owned point by subtracting one unit from its label's proposed size $w_i+h_i$, and an intermediate entry by subtracting one from its class. Truncate sizes at zero. Delete the paid terminals. In $S$ all charged labels on a path are present. The local lists have disjoint resources, so each hit can pay for a different unit. To see that truncation is harmless, charge a path only once. At label $i$ at most $h_i$ paths start and at most $w_i$ others pass through, so at most $w_i+h_i$ distinct paths can charge that label. This pays $r_S$ in every active selection.

The same proof allows fractional resource payments covering each path to total at least one. It gives a fractional class weighting. At $k=0$, a fractional cover cheaper than $b$ thus rules out unit-load balance in [ClassLoads](ClassLoads.md) for whole twin classes and a base consisting of whole classes. In that case the fractional obstruction of that paper must occur.

## 3. What unit loads buy

Suppose $k=0$ and nonnegative masses on actual maxima give every physical vertex load one. This holds in the strict balance branch for whole classes. For every maximum $S$ with positive demand the local list saturates all its requests. Weight those lists by their masses. Each request is served to weight one, and each intermediate entry and ordinary terminal is used to weight at most one because it must be present. An owned point $(i,t)$ has load at most one by presence of $i$. This proves fractional packing with one witness per path. For fixed owners it also respects physical point capacities.

Charge each path its number of intermediate entries. Total fractional charge is at most $\sum_i w_i$. A minimum-cost integral endpoint matching costs no more by integrality of bipartite flow, using a cheapest recorded path per edge. The same conclusion holds for the distinct-first-point network with fixed owners, using the cheapest path on each first-point-to-terminal arc. One may use only **maximum** selections in this conclusion. For the expanding layer in ExchangeFlow, $b=\Theta(C)$ and $\sum_i w_i=O(C/g)$ with $g=\log C/\log\log C$. Thus even with the one-selection restriction all but $O(C/g)$ matched paths can be direct in this branch. This application inherits the preprint used by the expanding-layer argument.

The integral endpoint matching does not impose unit capacity on later intermediate points shared across different selections. The pooled flow does, with the different limitation that a path may change selections. The fractional packing above imposes both restrictions simultaneously.

## 4. Full pooled flow can miss a common payment

For $p\ge2$ take an independent base $T$ with one point $t$ and pairs $a_i,b_i$ for $1\le i\le p$. Give singleton label $i$ neighbours $a_i,b_i,t$. Give an ordinary vertex $z_i$ neighbours $a_i,b_i$ and every label other than $i$. Finally add a leaf $y$ at $t$. No other edges occur. This is triangle-free.

The rank is $C=2p+1$. Without labels use at most two points per pair and its $z_i$, and one of $t,y$. With a single label $i$ only $z_i$ among the $z$ vertices is possible. Its unique maximum consists of $i,z_i,y$ and all other base pairs. With $l\ge2$ labels no $z$ is possible, and at most $l+1+2(p-l)=C-l$ points occur.

Give every label request one. The only active selections are the single-label maxima. In any fixed disjoint assignment of two omissions per label at least one of $a_i,b_i$ is assigned to $i$. Its edge to $z_i$ gives full pooled flow, even if $t$ is assigned to one label. Such assignments exist by using the private pairs.

Now in the maximum for $i$ use $R_i=\{a_i,t\}$. The local network can still reach $z_i$ but needs just one path. Choose the path via $t$ to $y$ in every selection. The endpoint matching has size one. Delete $y$ and double every label. The gain is $p-1$. Directly, a selection with $l\ge2$ represented labels now has at most $2l+2(p-l)=2p$ points. With one it has at most $2+1+2(p-1)=C$. The example is below Ramsey order. It uses both selection-dependent ownership and the freedom to retain just the necessary paths.

[Checks](coherent_paths.py) compare local cut requirements, endpoint matching, internal payments and the actual output rank. The outstanding step is to force a cheap common payment at first-failure order.
