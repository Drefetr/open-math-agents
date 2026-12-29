# Shared core, private responses and the actual walk

Use [Eight §3](../48-synthesis/Eight.md) with $h$ repetitions and exactly three roots. We give the details for the interface here. All terminology and signs refer to the original marking. In particular a marked pair that loses its last triangle on deletion stays marked.

## 1. Signals

Use the separated positive and negative senders of [Forced §1](../../DegreeThree/Forced.md), with minimum distance four between signal endpoints on different signals. Each is K₄-free, admits a good signing, and forces equality or inequality of its two signal signs. Inversion gives both allowed assignments. The cited paper construction uses a K₄-free edge-Ramsey seed, partite amplification, identification of centres and a chain of adjacent senders.

Take three disjoint copies of two pentagons sharing one hub, with cyclic signs $01010$ and $10101$ starting at the hub. Cone each copy to its own root, with no edges among roots. Prescribe every rim edge relative to **one** fresh reference edge by $h$ separate senders, all interiors private. No sender meets a root. A private vertex can see old vertices on at most one signal. Consequently every clique using a private point is confined to its sender, and root links are triangle-free. Drop every edge lying in no triangle. This changes no signing constraints. In particular a signal cannot disappear since flipping it alone in its sender would then preserve a good signing.

Call the resulting K₄-free core $Q$, with $q$ vertices and $\ell$ triangles, and let $M$ be its nonroots. The prescribed signing extends on $M$, and every good signing there has the prescribed rim signs up to simultaneous inversion. For **each** rim edge in each sender, flipping that signal alone would create a monochromatic triangle there. Thus each rim has $h$ different centres in $M$ whose two legs have sign opposite the rim.

A rim of sign $i$ forbids both incident spokes taking sign $i$. Each root has exactly ten rim clauses, five of each sign. Normalise by global inversion. Giving the hub spoke sign 0 propagates alternating spoke signs around the first pentagon until the closing conflict. Sign 1 fails on the second. After dropping any one clause the intact cycle can be given alternating spokes except for equal endpoints of its closing edge opposite that edge's sign. Properly two-colour the remaining tree starting from the hub. Thus the formula is minimal, and $M$ with even one root is noncolourable. Every further contact added at a root is bare.

## 2. A private set $Y$ sharing all of $Q$

Use one marker $p_x$ adjacent to each $x\in Q$. Use a full binary tree as an indexing device only. Make one leaf per triangle, adjacent to that triangle's three markers. Each internal node contributes two adjacent points, each seeing the leaves in its own child subtree. Write $D$ for this private graph of markers, leaves and pairs. These edges and all new core contacts are bare.

The safe cap on $Q\cup D$ is at most $q+\ell-1$. With no leaf use at most one per core-marker pair and per internal pair. With $j>0$ leaves exactly $j-1$ branching nodes lose both ends. At least one core-marker pair is empty since a selected leaf excludes three markers and its triangle cannot all occur. For a triangle $A$, its leaf, a compatible end per internal pair and all markers outside $A$ give a set $D_A$ of size $q+\ell-3$ with only the triangle's edges in $D_A\cup A$.

Order the coordinates $O$ of $D$ as singleton parts, except for all three root markers in one last part. Write $D_P$ for the union of parts indexed by $P\subseteq O$ when describing patterns, and use triangle subscripts above only for core triangles. Add $b_0>|D|+12q+10$ independent extras per part to make groups $G_i$. Put $c=b_0|O|+q+\ell-1$. For each proper $P\subsetneq O$ introduce an independent pattern set $Z_P$ of size
$$
 c-b_0|P|-\alpha(D[D_P]).
$$
Assign one point to each core vertex and split the surplus as evenly as possible among the roots. In each pattern each root gets at least $3q$ surplus. Each point sees its assigned vertex $x$ and all of the group at the first omitted part, except for $p_x$ if present.

At each coordinate use a complete bipartite switch with shores 0 and 1 of equal size $l_i$, larger than the entire nonswitch order including $Q$. Its group sees shore 0, and each pattern set sees the shore opposite its membership bit there. There are no other edges. The marker exception and opposite lists at the first omission prevent triangles. Each group is independent, and no outside point sees both shores. Write $Y$ for all added points off $Q$, and
$$
 k=c+\sum_i l_i.
$$
Choose $k$ odd, increasing both shores of one switch by one if needed. All copies share $Q$ and use the same sizes, with no edges between copies.

**Cap and private covers.** A safe set in $Q\cup Y$ has size at most $k$. An empty switch suffices by size. Otherwise the occupied shores give a pattern $P$ of 1-bits. Only groups in $P$ and the matching pattern set can contribute. For the full pattern use the selector bound with all extras. Otherwise the groups give at most $b_0|P|+\alpha(D[D_P])$ and matching each core point to a distinct assigned point bounds $Q$ together with $Z_P$ by $|Z_P|$.

Every $y\in Y$ belongs to a host-independent $k$-set $F(y)$ inside $Y$ containing a neighbour of **each** core point. Use full chosen shores. For the full pattern take all extras, all markers and one per internal pair. For a proper pattern take the available extras, a maximum on $D_P$ and all of $Z_P$. The empty, full and single-coordinate patterns cover switches and groups (every part is independent). Each pattern set is covered in its own pattern.

**Response.** Fix either side of any terminal signing. Suppose the pairs in $Y$ and between $Y$ and $M$ are intact. Inside $M$ allow arbitrary changes preserving the presence or absence of each rim edge on the side. For any independent row on $Y\cup M$ there is a disjoint independent $k$-set there.

Choose opposite to a touched switch shore. At untouched switches choose 1 precisely when the group misses the row. Thus all chosen shores and available groups miss the row. For the full pattern, at any specified root $a_0$ some opposite rim $xy$ has both endpoints outside the row. Otherwise assign the side sign to the row's link contacts and the opposite elsewhere. Independence handles the present clauses and coverage the opposite clauses, a contradiction. Take the chosen shores, all extras and $D_{\{a_0,x,y\}}\cup\{x,y\}$.

In a proper pattern start with the private cover just described. Only $Z_P$ can conflict. A touched switch rules that out, so assume none is touched. The first omitted group was hit. A conflict requires that its only hit is $p_x$ and that the row contains an assigned point for $x$. For a nonroot replace that unique conflict by $x$, absent from the row and compatible since its marker is omitted. For a root only the final group was omitted, and the row misses every extra and every other root marker. Return to the full construction at that root. The only two core points ever used together in a response are endpoints of an absent rim.

**Present rim.** For a present rim $xy$ and any opposite centre $z$, take the full pattern with all extras, chosen shores and $D_{\{x,y,z\}}\cup\{x,y,z\}$. This gives $k+1$ points with sole original side edge $xy$.

## 3. Liveness and scores

The outer construction gives each core vertex exactly $h$ more bare contacts in $W$ and none to the index classes or five-cycles. All marks lie in $Q$. At every prefix of root deletions each remaining root is live by taking a minimal noncolourable marked witness inside that root and $M$. It must use that root since $M$ admits a good signing. No point outside $Q$ is live.

For marked degree $M'$ into the current live set and bare degree $B'$ into the remaining set, [Baseline](../../../Cap18Research/Lean134/sources/Baseline.lean) gives payment $2M'+4B'$ and shortfall $2(C-8-B')-(M'-8)$. By [AdaptiveCap](../../../Cap18Research/Lean134/sources/AdaptiveCap.lean) minimising the adaptive score maximises $3M'+2B'$. We have $M'\le q-1$. The markers and base assignments give equal bare contributions, and even one layer gives each root at least $3q$ more bare contacts than any nonroot. All these contacts persist. Both optimisations strictly prefer roots to all other live vertices.

In [Trace19](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean), `route_suffix`, with two or three roots left, the first trial fails because another root survives. It consumes no deletion. Whichever adaptive minimiser is chosen, its deletion leaves a witness, so these are two nonterminal steps. With one root left the first trial succeeds and pays the last deletion. The live witness supplies the applicable order and energy floors by `trace_floor`. This checks the actual recursion, for every tie, with terminal labels exactly the host minus its three roots.
