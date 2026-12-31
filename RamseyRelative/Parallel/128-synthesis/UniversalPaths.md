# Arbitrary multipartite matching inside one maximum base

The [fixed-owner obstruction](PathParity.md) admits an adaptive repair. Here even fully adaptive ownership can force an arbitrarily large ratio between the required count and the integral packing. The construction also gives an exact cap formula for a family of changes of multiplicity in the original graph.

## 1. Representation theorem

Let $\mathcal E\ne\varnothing$ be any finite set of tuples taking one member of each of the disjoint nonempty levels $V_0,\ldots,V_d$, $d\ge1$. Write $b=|V_0|$. There is a triangle-free graph with a maximum independent base $T$ and singleton labels as in [CoherentPaths](CoherentPaths.md). Sources $V_0$ request one each, all other labels request zero. The ordinary vertices outside the base are precisely $V_d$.

* Each active selection has just one source, deficit zero and a unique required path. Every tuple occurs, and its path visits exactly its tuple in order, with an owned base point between consecutive members. This holds for **every** permissible adaptive choice of omitted points and routes.
* Integral and fractional whole-path packing numbers are the respective matching numbers of $\mathcal E$. The minimum payment by individual path resources is its transversal number.
* Double the sources in $B\subseteq V_0$ and delete $Z\subseteq V_1\cup\cdots\cup V_d$. For $C=|T|$ the new safe rank is exactly
$$
 C+\mathbf1\{\exists e\in\mathcal E:\ e_0\in B,\ e\cap Z=\varnothing\}. \tag{1}
$$
Consequently the best cap-preserving gain among these operations is $b-\tau(\mathcal E)$. This uses the actual modified graph.

## 2. Construction

Call the level members main choices. Put a point $p_x$ in the base for each nonterminal $x$, a dummy $a_i$ per source $i$, and a spare point $t$. Call this set $P$. Sources see their dummy and own point. Every later member sees all points $p_x$ of the immediately preceding level and also its own point if nonterminal, or $t$ if terminal.

For each tuple $e$ reserve the points
$$
 K_e=\{a_{e_0},p_{e_0},p_{e_1},\ldots,p_{e_{d-1}}\}.
$$
For each $z\in P-K_e$ add a separate main choice $F_{e,z}$ adjacent to $z$. Its pattern $D_e$ consists of the tuple and all these fillers. In particular every pattern has a filler at $t$.

Call two main choices incompatible if no pattern contains both. For every incompatible pair $x,y$ put in three private paths $x-u-v-y$ of length three, with arbitrary orientation. Add $u$ to the base and make $v$ a zero-request label on each path. All nonterminal main choices, including fillers, are labels. There are no further edges. The graph is triangle-free and $T$ is independent. The private paths impose a penalty while keeping a maximum base. Their second internal points protect the ownership argument below.

## 3. Exact optimization

For any set $D$ of main choices let $N_P(D)$ be its base contacts in $P$ and $q(D)$ its incompatible pair count. With exactly $D$ represented the best size relative to $C$ is
$$
 \sigma(D)=|D|-|N_P(D)|-3q(D).
$$
Indeed each private path supplies one internal vertex unless both ends occur. Doubling represented sources in $B$ adds $|B\cap D|$ and deleting $Z$ restricts to $D\cap Z=\varnothing$. A maximum takes all available twins of any represented choice. Removing an endpoint of an incompatible pair improves even the doubled score by at least one. The same holds for the score with **all** sources doubled, which tests activity. In fact any incompatible set has all-doubled score at most zero once the compatible upper bound of one below is established.

Compatible sets take at most one member per level. Without fillers, match a source to its dummy, each intermediate to its own point and the terminal to $t$. A present source has its own point unused, giving strict slack. With a filler the set lies in its unique pattern. Match the source to its dummy, each later member to the preceding member's point and every filler to its sole point in $P$. This matches the whole pattern bijectively to $P$. Equality for a subset containing the source requires the next member to cover its point, and so on until the terminal. The terminal forces the filler at $t$. Each later member also forces the fillers at every unused predecessor point it sees.

There is one harmless freedom here. Dummies of absent sources have no contact with the tuple, so their fillers need not occur. All fillers at unused **level points** are forced. It follows that $\sigma\le0$ with equality attainable at the base, and a positive all-doubled score requires an original maximum containing a whole tuple. Conversely every full pattern extends to such a maximum. This proves (1) and describes every active selection, since activity is exactly positive all-doubled score for the original selection. Taking a transversal amounts to forgoing the sources outside $B$ and paying $Z$, proving the gain formula.

## 4. Why adaptation cannot help

In an active selection every private path supplies exactly one internal point. If $u$ is omitted then $v$ is present and must own $u$, its only base neighbour. Thus no main choice can use a private path to gain a free point. Every present filler must own its single point in $P$. The source must own its dummy and own point. Inductively each intermediate must own its own point since all points of the preceding level are already taken. These assignments are feasible.

At the dummy there is no non-self exit. At each owned level point of the tuple the only non-self exit in the selection is the next tuple member. In particular no filler at a used point occurs. This forces the entire path. Each additional point row of this path duplicates the incidence of its owner. All other used rows correspond exactly to level members, proving the packing and payment statements. This example uses selection-dependent ownership. It does not require that a single disjoint system of owners works across selections.

## 5. No constant approximation from the local hypotheses

For any prime $p$ use $p+1$ levels indexed by the field elements and a final infinity level, with $p$ choices each. Use the $p^2$ tuples
$$
               e_{a,b}(x)=ax+b,\qquad e_{a,b}(\infty)=a
$$
over the prime field. Two slopes that differ give one common finite entry, and equal slopes give the same last entry. Integral routing has value one. Every member occurs $p$ times, so weight $1/p$ on each tuple packs $p$ and every transversal costs at least $p$. One level suffices. Thus (1) permits zero net gain at best even though $p-1$ requested paths are missing. At $p=2$ this recovers the parity pattern with adaptive ownership blocked.

These controls are far below Ramsey order. In fact with $m$ main choices and $q$ incompatible pairs their order is $|P|+m+6q$, against $C=|P|+3q$. The main choices with no incompatible partner are mutually compatible and hence number at most $|P|$ by Section 3. The rest number at most $2q$. Thus the order is at most $2|P|+8q=O(C)$, and the controls fail maximum-order extremality for large $C$ by Ramsey growth.

They also fail the square tie-break in a direct way when the doubled sources and deleted terminals are singleton twin classes. For the field example they are singletons since each has an incompatible partner in its level and hence private neighbours, and each has at least two neighbours in $P$. No internal vertex has two neighbours in $P$, and base vertices have none. Double all sources and delete the terminal level. Equation (1) preserves cap and order while the sum of squared class sizes increases by at least $2p$. This distinguishes the local obstruction from an obstruction in the [square-maximizing graph](ClassLoads.md).

## 6. Strict payment and simultaneous withdrawals

Keep just $b$ of the $p$ values at the first level $x=0$, with $2\le b<p$, and keep all tuples starting at those values. Construct the graph anew. Two paths still always intersect. Each source now occurs $p$ times and each later member occurs $b$ times. Weight $1/p$ on each tuple again saturates the sources with strict slack elsewhere. More decisively, for every nonempty $B$ the $p|B|$ tuples starting there can be covered away from the sources only at cost at least $p$, since each later member hits exactly $|B|$ of them. A whole later level achieves this. Thus every nontrivial cap-preserving operation in (1) **strictly loses order**.

Even withdrawing any $p-b$ later members simultaneously leaves a fractional packing saturating every source. Each source loses at most $p-b$ tuples. Give its surviving tuples equal shares of one unit. Each share is at most $1/b$ and each later member lies on at most $b$ such tuples. This applies to withdrawals of path resources, with a level point counted as its owner. For each fixed $b$ the withdrawal tolerance can be arbitrarily large. Taking $b$ growing and $p>2b$ gives both unbounded tolerance and unbounded packing ratio. The assertion concerns the recorded paths, without recomputing selections after graph deletions.

## 7. An actual recovery outside the tuple payments

Every incompatible pair has three parallel paths $x-u_i-v_i-y$. The three $u_i$ are independent with closed neighbourhood of order seven, consisting of those vertices, their three partners and $x$. Delete these seven vertices. Every surviving independent set can take all three back, so the remaining rank is at most $C-3$. Adjoin a disjoint eight-cycle with opposite pairs joined. This is triangle-free of independence number three, since an independent four-set on the cycle would alternate and contain an opposite pair. The resulting order increases by one. This works for every instance with even one incompatible pair, including the entire strict family. It is the [independent pool return](PoolTransfers.md) applied to the vertices enforcing incompatibility.

More generally take any family of $q'$ incompatible pairs, with a vertex cover of size $c$ among the main choices. Orient the notation on each triple of paths from a covered endpoint (this need not agree with the base orientation). The $3q'$ first internal vertices are independent with closed neighbourhood of order at most $6q'+c$. Thus $q'$ disjoint copies of the eight-vertex replacement give a simultaneous gain at least $2q'-c$. No control of the rank of a residual spanning subgraph is used. The strict test in Section 6 concerns just the indicated sources and level payments. It misses these other returns.

[Checks](universal_paths.py) test the rank, adaptive owners, routes and copy formula by eliminating the private path interiors. The outstanding problem is to use extremality to force a cheap transversal or a profitable change beyond (1) for actual expanding layers. The example excludes an argument solely from local path feasibility, a maximum base, and full fractional packing.
