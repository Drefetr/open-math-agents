# Forcing from tight selections, one support round at a time

The local conclusion of [ForcedRows](ForcedRows.md) can hold at **every independent opening** with every vertex marked and order $\Theta(C^2/\log C)$, even when all marks can be discarded together. Section 3 gives such graphs. We first replace the local condition by one which they all fail. It couples the closure to [CriticalPayments](CriticalPayments.md) without borrowing any witnesses from future rounds.

## 1. Pay only for actual excesses

Fix an independent pool $I$ in a four-clique-free graph $G$ of safe rank $C$, any preliminary deletion $Y$ outside it, and $W=V(G)-(I\cup Y)$. Safety excludes triangles and bare edges. Keep the induced exterior $G[W]$ fixed. Write $L_i$ for its subgraph induced by the original neighbours of $i$ there, and $B_i$ for its vertices originally joined to $i$ by bare spokes. Put $D_0$ equal to the set of edges of exterior triangles.

For $D\supseteq D_0$ use the exterior family
$$
 \mathcal S(D)=\{S\subseteq W:G[S]\text{ is triangle-free and }E(G[S])\subseteq D\}.
$$
Here $D$ will be exactly the exterior edges with support in one graph. Every member is originally safe. Keep lists $P_i$ of pairs from $E(L_i)$, initially empty, and write
$$
 A_P(S)=\{i:S\cap B_i=\varnothing,\ P_i\cap E(G[S])=\varnothing\}.
$$

Run the following steps at round $t=0,1,\ldots$.

1. Extend the current lists by **any inclusion-minimal set of additions** from $E(L_i)\cap D_t$ making
$$
                |A_P(S)|\le C-|S|\qquad(S\in\mathcal S(D_t)).       \tag{1}
$$
   All available pairs suffice, since then every answering root can be returned simultaneously in $G$. Do not discard the previous rounds' entries.
2. In each $L_i$ run the local test of [ForcedRows §2](ForcedRows.md#2-the-local-problem-at-a-tentative-active-set-d) with demanded edges **only** $P_i$. Write $F_i$ for its forced vertices. In brief, a bare start forces its neighbours omitted, and every demanded neighbour of an omitted vertex bare. A nontrivial demand component is forced if every start in it forces adjacent bare vertices. Retain its vertices marked and use the simultaneous bare orientations of all other nontrivial components. Keep $B_i$ bare.
3. Set $D_{t+1}=D_0\cup\bigcup_i E(L_i[F_i])$. Stop if $D_{t+1}=D_t$.

The forced sets grow by monotonicity in the **listed** pairs. Thus the exterior supports grow. At every step the new rows realize exactly $D_{t+1}$, since no bare point has a retained neighbour in its row. In particular $\mathcal S(D_t)$ always uses one actual graph, initially just the induced exterior. A strict step adds an exterior edge, so termination is finite. Finding the minimal extensions may require solving a large selection problem.

At termination every output-safe selection has exterior part $S\in\mathcal S(D_t)$. Every occupied root belongs to $A_P(S)$, because each listed pair is blocked by a bare spoke or retained as a triangle. This proves cap at most $C$. There is no need for every selection to project safely into $G$.

Reserve every root with $B_i=P_i=\varnothing$, and double every other root with $B_i=\varnothing$ whose listed endpoints induce a bipartite graph in $L_i$. Use adjacent sites seeing opposite shores. These changes leave the supported exterior unchanged. For each $S$, all reservations and every occupied label are still counted by $A_P(S)$, and each double contributes at most one. Thus with $e$ reservations and $b$ doubles the output has rank at most $C-e$ and order $n-|Y|-e+b$. All new contacts at doubles are bare. At the least failing cap, for $e>0$ this forces
$$
                  |Y|+e-b\ge n-M(C-e),                             \tag{2}
$$
where $M(a)$ is maximum triangle-free order at independence at most $a$. For $Y=\varnothing$ in a minimum-marked first failure the single rows alone force **every originally marked spoke** to be in a forced component at termination, for every run. Otherwise there is a strict mark reduction at unchanged order. This also holds if minimal extensions are chosen only for some rounds and arbitrary feasible extensions for the others.

## 2. Certificates that cannot refer forward

For every new entry $xy\in P_i$ there is an $S\in\mathcal S(D_t)$ with $S\cap B_i=\varnothing$ such that
$$
 P_i\cap E(G[S])=\{xy\},\qquad |A_P(S)|=C-|S|\le |I|-1.             \tag{3}
$$
Indeed removal of this entry alone violates (1), increasing its left side by one. Lists in (3) are those just after step 1 of this round. The actual exterior selections have size at least $C-|I|+1$. At positive rounds **each such selection contains an edge of $D_t-D_{t-1}$**. Otherwise the previous lists already suffice on it even before the other additions. That edge has an actual tip with both ends forced in the preceding step. At initialization all selected edges have tips in $W$.

The simultaneous matching argument also survives at each round. For each nonanswering root choose one point of every one of its blockers in $S$ (listed pairs or bare singletons). The resulting lists of points admit distinct representatives for all nonanswering roots. Indeed deleting all chosen points for any $j$ such roots increases the answer count by at least $j$ and stays in $\mathcal S(D_t)$. Tightness and (1) require at least $j$ deletions. Thus on one tight selection no two sole blockers can share a point.

In particular at $Y=\varnothing$ with any marked root, **the very first minimal extension must already force a component**. Otherwise $D_1=D_0$ and the process ends without any marked spokes. Every demand of that component has (3) on the induced exterior, regardless of how many later rounds would have been available. Counting all link edges with exterior tips would give no such guarantee. Distinct entries may have different witnesses, and the answers to thinned lists need not be returns in $G$.

## 3. An all-opening obstruction at Ramsey scale

Use the [45-point control](RankThree.md) $H$ with circular distances $4,7,8,9,13,16,19$. The small finite fact used here is the following. For any independent set $J$ through $p$ in $H$, the link of $p$ restricted to edges with a tip outside $J$ is connected, spans its 14 neighbours and is nonbipartite. Indeed it suffices by translation and monotonicity to test maximal $J$ through zero. [The check](live_forcing.py) verifies this directly. Thus every spoke is forced immediately even with all of $J$ opened.

Take any triangle-free graph $R$ of order $N$ with independence $a$, where $N\ge45a$. Make 45 layers indexed by $H$, each a copy of $R$ on the same $N$ column positions. Permute each layer so that one chosen maximum independent set occupies its own block of $a$ positions, disjoint across all layers. Put a copy of $H$ down every column. There are no other edges.

Triangles are confined to columns. The layer edges are bare and every column edge is marked. The graph is four-clique-free. Every safe selection uses at most $a$ points per layer, and the chosen blocks attain the sum since each column meets them at most once. Thus
$$
                       C=45a,\qquad n=45N.
$$
Taking $N=M(a)$ gives the claimed order of growth for large $a$ by [Ramsey growth](RankLoss.md). There is no assertion of the first-failure constant.

For every independent pool and every root in it, apply the finite fact to the pool's intersection with its column. All marked spokes are locally forced at initialization in ForcedRows. Yet the empty lists already satisfy (1) in every opening without deletion. Indeed $S\cup A_\varnothing(S)$ contains no layer edge and hence has size at most $45a$. The new process strips all opened marks at once. Even removing all column edges globally leaves rank exactly $C$.

This separates the two tests at the correct asymptotic scale. It also explains the remaining gap. The scale and local support do not force a profitable opening. A genuine failure needs the tight selection certificates across all openings, and we have not excluded them.

## 4. Credit the root that restored the support

A preferred policy is to add every pair inside the previously forced vertices of its own link for free before minimizing the remaining additions. This changes no forced set by itself. The previous construction already retains these pairs as triangles, and the forced set is least. Ignore these automatic entries in (3). Every other addition still has (3) with the automatic entries included in the lists.

For such a new witness $S$ at a positive round let $J$ be all roots whose previously forced vertices induce an edge in $S$. At least one exists by the new support requirement. They are all blocked and none is the pivot of the new entry. Therefore
$$
                    |S|\ge C-|I|+|J|+1.
$$
In particular a singleton opening never needs a second paid round. More generally a positive round needs a selection with more than $C-|I|+1$ points even if arbitrarily many of its new edges come from the same site.

There is also a physical restriction on the new support. On the same $S$ let $P^-$ be the lists before this round's automatic additions, $K=A_{P^-}(S)-A_P(S)$ and $H$ the graph on $S$ of edges in $D_t-D_{t-1}$. For **every** vertex cover $X$ of $H$,
$$
 |X|\ \ge\ |K|+|A_{P^-}(S-X)-A_{P^-}(S)|
       \ \ge\ 1+|J\cap A_{P^-}(S)|.
$$
Indeed the previous inequality (1) applies on $S-X$ and the current one is tight on $S$. The new pivot is in $K$ along with every previously answering member of $J$. In particular if a single point kills all new support, every restoring root was already blocked and remains blocked even after deleting that point. This restriction uses actual simultaneous blockers, including bare contacts.

**Why this choice matters.** Here is a construction in which plain minimal extensions can take arbitrarily many rounds, whereas automatic credit stops all further forcing. Take $m\ge2$ independent roots. The first sees a seven-cycle and a chord joining two vertices at distance three. For each subsequent root take the preceding chord as its incoming edge. Between its ends draw a path of length six with fresh internal vertices. The root sees all seven path points. Add an outgoing chord joining positions 1 and 4 on this path (positions start at 0), except in the last block. Consecutive blocks intersect in just the shared edge. Write $L$ for the union on the path and cycle vertices. It is triangle-free by edge gluing. Give each initial cycle edge and each path edge a private exterior tip with a private leaf. No chord receives such a tip.

For each nonedge between distinct vertices of $L$ add a private length-three path between its ends, keeping the nonedge absent. The new path edges and leaf edges are bare. No triangle uses a new path vertex, and the only triangles are on a root or private tip with a link edge. Write $h$ for the number of added paths plus the number of leaves.

For fixed selected link points $X$, auxiliary vertices contribute at most $h$ minus the number of nonedges in $X$, attained by taking all leaves and optimizing separately on the paths. Indeed each path allows one internal point unless both ends are present. Thus the largest exterior size at $X$ when its edges are supported is
$$
                 h+|X|-\#\{\text{nonedges in }X\}.
$$
Removing one endpoint per nonedge leaves a clique, so this is at most $h+2$, and at most $h+1$ without a selected link edge. Any link edge blocks at least one root in the original. The original cap is therefore $h+m+1$, attained with a singleton $X$ and all roots.

Consequently (1) is exactly the requirement to list every supported link edge **at least once** among its owners. Necessity uses $X$ equal to its two ends with optimal auxiliary points. Sufficiency follows from the same bound. Initially the first cycle is forced. Each later demanded path can retain its odd positions bare, since the incoming edge joins two even positions and the outgoing chord joins opposite parities. Thus only the first outgoing chord gains support. Listing each new chord at its downstream root forces the next seven-cycle, continuing through all $m$ blocks. Each new entry has the displayed two-end witness. In contrast listing the first chord at its upstream root costs nothing there and allows all downstream rows to retain only bare spokes. Both policies obey minimality for this example. The separation concerns the forcing procedure below extremal order.
