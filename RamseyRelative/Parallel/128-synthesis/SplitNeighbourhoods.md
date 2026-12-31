# Splitting neighbourhoods for Ramsey recovery

[Expanding triples](ExpandingTriples.md) needed sites that do not occur together too cheaply. Here **all the centres can be the same vertex**, even when a single selection contains the entire eligible region. We replace the deleted vertices using a triangle-free graph whose colour classes have different contact rows. The resulting obstruction counts local traces of actual near-maxima on shared contacts. It works even when there is no large eligible region.

## 1. A finite test with arbitrary centres

Use a four-clique-free graph $G$ at safe cap $C$. Delete $k\ge1$ vertices to obtain $H$ and recompute triangles and bare edges there. Write $\partial S=C-|S|$ for an intrinsically safe set (one containing neither type of conflict), and $a_x=\min_{S\ni x}\partial S$. Choose a triangle-free graph $Q$ on $k+1$ vertices with $\alpha(Q)\le b$, properly coloured with $p$ colours. Suppose there are $q\ge p$ candidate centres $x_i$ in $H$ with $a_{x_i}\ge b$. Repetitions are allowed. All neighbourhoods below are in $H$.

Assign each vertex in the union of the neighbourhoods to one incident index. The resulting disjoint rows are $J_i\subseteq N(x_i)$. Call a row successful if attaching one vertex with exactly that row prevents it from accompanying every safe $S$ of deficit less than $b$. Equivalently, for each such $S$, the row contains an isolated vertex of $H[J_i]$ in $S$ or an edge with both ends in $S$.

**Any $p$ successes gain one vertex at unchanged cap.** Give each colour a different successful row and attach each vertex of $Q$ to its colour's row, keeping all edges of $Q$ and $H$. A row induces a triangle-free graph whose edges already have a tip at its centre. Adjacent sites have disjoint rows. Thus no four-clique arises, no old bare edge gains a tip, and every edge of $Q$ stays bare. A safe selection using sites takes at most $b$ of them. Even one selected site forces the old part to have deficit at least $b$. The order is $|G|-k+(k+1)$.

## 2. An obstruction on shared contacts

For index $i$ write $D_i$ for its private neighbours (incident only to $i$), $U_i=N(x_i)-D_i$ and $r_v$ for the number of incident indices at $v$. For every safe $S$ with $\partial S<b$, form the following family of sets.

* Take singletons for the bare neighbours of $x_i$ in $S$.
* Take pairs for the edges of $H[S\cap N(x_i)]$.
* Remove $D_i$ from each set. If any set becomes empty, discard this record. Otherwise keep just the inclusion-minimal sets.

Write $\mathcal A_i$ for the distinct resulting families, optionally retaining only those minimal under inclusion of their upward closures in $2^{U_i}$. A row containing any member of a record blocks its selection, since private vertices are assigned automatically. Hitting in this sense a smaller upward closure suffices for every larger one. Newly isolated contacts may also block a selection. The test uses only guaranteed blockers.

Every retained record $A$ has transversal number at least
$$
                   a_{x_i}-\partial S+1\ge a_{x_i}-b+2.                 \tag{1}
$$
Indeed $x_i$ is absent. Removing a transversal from $S$ permits inserting $x_i$, which proves the inequality. Removing private points from the obligations can only increase this cost. In particular if $|U_i|<a_{x_i}-b+2$ the index succeeds automatically.

For a record let
$$
 P_i(A)=\min_{\mathcal M\subseteq A\ {\rm disjoint}}
             \prod_{B\in\mathcal M}\left(1-\prod_{v\in B}r_v^{-1}\right).
$$
At [maximum order](DistanceRecovery.md), necessarily
$$
 \boxed{\displaystyle
   \sum_{i=1}^q\min\left(1,\sum_{A\in\mathcal A_i}P_i(A)\right)
                \ge q-p+1.}                                          \tag{2}
$$
Assign each vertex independently to a uniform incident index. The events of completing disjoint obligations are independent for this one index. Thus its failure probability is at most the indicated truncated sum. Every assignment must have at least $q-p+1$ failures by Section 1. Taking expectations proves (2), with no independence between indices.

In particular take $q=2p$. At least $2p/3$ indices must have inner sum at least $1/4$, since otherwise the left side is at most $p$. At each such index every record has a matching of size at least $(a_{x_i}-b+2)/2$ by (1) and maximal matching. Thus each of these indices needs at least
$$
             \tfrac14\exp((a_{x_i}-b+2)/(8p^2))                         \tag{3}
$$
distinct records. When all its contacts are bare the bound is $\tfrac14\exp((a_{x_i}-b+2)/(2p))$ using all singletons. These records are distinct even after private points have been removed. Counts at different indices need not add as distinct selections.

## 3. One vertex and the scale of the obstruction

Repeat one centre $x$ for all $2p$ indices. The record families coincide across indices, so the factor $1/4$ in (3) can be replaced by $1/2$. Write $d=a_x$ with $1\le d\le k$. For absolute constants and
$$
                      d^2\ge K k\log(2k)
$$
one can take $b=\lfloor d/2\rfloor$ and $p=O(k/d)$. Hence a single link must exhibit at least
$$
          \tfrac12\exp(\Omega(d^3/k^2))
     \quad\text{or, for a bare centre,}\quad
          \tfrac12\exp(\Omega(d^2/k))
$$
distinct minimal records. In particular a deficit linear in $k$ forces exponentially many records for either type. The same estimates apply to a positive fraction of any list of $2p$ centres of deficit at least $d$, with records restricted to shared points.

Here are details of the template estimate. Use the classical [triangle-free Ramsey bounds](https://arxiv.org/abs/1302.6279) $M(t)=\Theta(t^2/\log(2t))$. A triangle-free graph of order $M(t)$ has a colouring with $O(t/\log(2t))$ colours. Indeed on each dyadic size range $(s/2,s]$ greedily remove independent sets of size $\Omega(\sqrt{s\log(2s)})$ by the upper bound on $M$, using $O(\sqrt{s/\log(2s)})$ colours. Summing gives the assertion. Set $r=k/d$ and $t=\lceil A r\log(2r)\rceil$ for a sufficiently large absolute $A$. Increasing $K$ guarantees $t\le b$. Replace each vertex of a triangle-free extremizer at $t$ by $\lfloor b/t\rfloor$ independent copies with complete adjacency between adjacent fibres. The independence number is at most $b$, and the order is at least a constant times $bt/\log(2t)$, exceeding $k$ for this choice of $A$. Restrict to $k+1$ points and keep the colouring. This argument needs no four-clique-free independence preprint.

## 4. Dense co-occurrence can defeat all copying and still pay

For $d\ge1$ let $H$ have shores $A,B$ with all cross edges, $B$ independent. Use either of these choices.

* $A$ is independent of size $2d$ and $|B|=d$.
* $A$ consists of $2d$ disjoint edges and $|B|=d$.

In both cases $C=|A|$ is the rank, attained by $A$. A selection meeting $B$ can take at most $C-d$ vertices in total, with equality possible containing **all** of $B$. Hence the independent-copy formula of ExpandingTriples permits at most $d$ extra copies anywhere in $H$. In the second case all contacts at $B$ are marked.

Instead partition $A$ equally into two rows, keeping each edge together. Either row succeeds at $b=d$ since a compatible selection in $A$ loses at least $d$ points. Attach $Q=K_{d,d}$ by its two colours. This recovers $2d$ points. Taking $G$ to be this output minus one site gives the deletion experiment with $k=2d-1$ and cap exactly $C$ (the set $A$ stays safe). These graphs are below Ramsey order for large $d$. They separate the mechanisms without claiming extremality.

The remaining gap is to force a profitable assignment for some deletion at Ramsey order. The argument does not ensure large individual deficits or exclude exponential trace families. [Checks](split_neighbourhoods.py) verify the row construction, probability bound and controls.
