# Common maxima by exchanging missing vertices

**Theorem.** Let $H$ be a smaller extremizer, or the graph left by deleting any marked vertex from a minimum-marked first failure. Prescribe any independent set $A$ of unmarked vertices of $H$. On $A$ draw one edge per simple path of length three in $H$ between two of its vertices, retaining parallel edges. If each component has at most one cycle, **one intrinsic maximum contains all of $A$**. More generally the total positive excess of edges over vertices bounds the deficit of a largest selection through $A$. For a pair there is a sharper bipartite matching formula.

Here a marked vertex is incident to a triangle, and an unmarked vertex is in no triangle. A smaller extremizer is four-clique-free with intrinsic safe rank $k<C$ on $M(k)$ vertices.

The construction also handles arbitrary safe requests by using the real mixed conflicts. Section 5 gives a simultaneous test on a deletion of any size. All claims use the original symbolic order function $M(k)=R(3,k+1)-1$.

## 1. Paying for a change of selection

Use [the first-failure hypotheses](StructuralGuide.md) on $G$ of order $M(C)+1$. All conflicts in $H$ are computed intrinsically, including newly bare edges. Write $s(H)$ for the largest size of a safe set in $H$, meaning a set containing no bare edge or triangle. The two cases in the theorem have the following property at $k=s(H)$.

> Every graph-independent row $R$ misses some safe $k$-set.

For $|H|=M(k)$ and $k<C$, add one fresh vertex joined just to $R$ and use smaller-cap comparison. For $H=G-v$ with a marked edge at $v$, the same construction loses marks at unchanged order, so has rank at least $C+1$. Thus $k=C$ even for the empty row. All new edges are bare.

Let $A$ now be **any safe set** of $H$. Fix an independent $R$ disjoint from $A$. For safe $S$ outside $A\cup R$ define
$$
 \begin{aligned}
 a(S)&=\max\{|P|:P\subseteq A,\ S\cup P\text{ safe}\},\\
 t(S)&=\min\{|Y|:Y\subseteq S,\ (S-Y)\cup A\text{ safe}\},\\
 e_A(R)&=\max_S\big(t(S)+a(S)-|A|\big).
 \end{aligned}
$$
The empty test gives zero. The first two quantities use the same mixed forbidden sets, covered on opposite sides. Only $S$ inside $N(A)$ need be tested, since other points belong to no mixed conflict. Safety here still uses all of $H$.

For any safe $T$ missing $R$ take $S=T-A$. Replace its portion in $A$ by all of $A$, removing $t(S)$ points outside. The result misses $R$ and has size at least $|T|-e_A(R)$. In fact this is the exact worst loss when keeping the old exterior except for deletions, by taking $a(S)$ old points of $A$. Hence the two order cases above give
$$
 k-\max\{|T|:T\text{ safe},\ A\subseteq T,\ T\cap R=\varnothing\}\le e_A(R).       \tag{1}
$$
Unlike [direct attachment to all neighbours](CommonRequests.md), this allows the maximum itself to change. A missing request pays for one deletion. Simply counting the contacts with $A$ would lose that saving.

## 2. A graph test for arbitrary safe requests

For every bare pair or triangle meeting both $A$ and its complement choose one exterior representative in it. Keep the records with multiplicity. Join two records when their representatives are adjacent in $H$. Let $D$ be any vertex cover of this graph on records. Use the representatives of records outside $D$ as the independent row $R$.

Pack records of $D$ whose intersections with $A$ are pairwise disjoint. If $b$ records of $D$ are left unpacked, then $e_A(R)\le b$. Indeed consider a safe old set missing $R$. Each conflict created by filling $A$ has its exterior part selected, so its record belongs to $D$. Each such packed record has a missing request, distinct across the packing. Removing one representative per active record costs at most the number missing plus $b$. For a record containing two requested points it matters that either could be missing.

A simple way to construct $D$ for independent $A$ is to assign each edge of the record graph to the label (the point in $A$) of either end. Put that end in $D$. Keep at most one assigned end per label for the packing. Repetition of the very same record does not cost extra. Equivalently, project each record-graph edge to its two labels, allowing loops and parallel edges. In each connected component assign a spanning tree away from its root. If an additional edge exists, choose the root at one of its endpoints and assign that edge to the root. This leaves at most
$$
                  \sum_K (|E(K)|-|V(K)|)_+                         \tag{2}
$$
unpaid records. Here $K$ ranges over the projected components. A loop can serve as the additional edge. This proves a sufficient test with no limit on component size.

## 3. Unmarked requests and surplus neighbours

Suppose all points of the independent $A$ are unmarked. Each record is now a bare pair. Adjacencies of records give exactly the length-three paths in the theorem, counted without orientation. A loop would make a triangle at an unmarked vertex. Formula (2) proves the theorem.

There is a stronger test using the actual neighbours rather than their repeated records. Put $W=N_H(A)$ and $D=W-R$ for an independent $R\subseteq W$. Then
$$
 e_A(R)=\max_{S\subseteq D\ \mathrm{safe}} (|S|-|N_H(S)\cap A|).       \tag{3}
$$
Indeed every selected neighbour must go and precisely the adjacent requests are unavailable. Thus only safe subsets need satisfy Hall. If every subset satisfies Hall, a single matching of $D$ into $A$ suffices. In general the matching can depend on the selected subset.

For an independent pair $u,v$ of unmarked vertices put the common neighbours in the row. This loses nothing in (3), since they are isolated in $H[W]$. Let $P,Q$ be the private neighbours on the two sides. Let $F$ be the bipartite graph of **all** edges between them, and $F_0$ the subgraph of intrinsically bare ones. For a vertex cover $D$ of $F$ write $p=|D\cap P|$, $q=|D\cap Q|$. The best price in (3) is
$$
 \min_D \max\{0,\ p-1,\ q-1,\ p+q-\nu(F_0[D])-2\}.                 \tag{4}
$$
The row is $W-D$. Each shore alone is independent. Across both shores there are no internal triangles, and a largest safe subset has size $p+q-\nu(F_0[D])$ by bipartite matching and cover duality. If this maximum lies on a single shore, the corresponding one-shore term already dominates. A marked crossing edge obstructs the row but does not forbid a selected pair.

In particular a nonextendible pair forces either three vertex-disjoint edges of $F$ or two vertices of degree at least two on the same shore. Indeed zero price requires covering $F$ by at most one vertex per shore. If neither obstruction occurs, select the unique high-degree point on each side where present. Remaining edges form a matching. With two high-degree points there can be no remaining edge, since both centres can be matched to noncentres and the remaining edge is disjoint from those choices. With one high-degree point at most one edge remains, and with none at most two remain. These are exactly the obstructions to this cover, not a converse for extension.

## 4. Sharpness of the exchange price

For $d\ge1$ take the five-cycle with consecutive independent classes of sizes $1,d+1,d+1,1,1$ and complete joins along the cycle. Request the first and fourth singletons. The rank is $d+2$. Every independent row misses a maximum, since a row lies on at most two nonconsecutive classes and there is a nonconsecutive pair disjoint from those classes with one large class and one singleton. The only possible selection containing both requests has size two. Here $F=F_0=K_{d+1,d+1}$ and (4) gives exactly $d$. The example establishes sharpness for the row property, not first-failure order or necessity of (2).

The cycle condition is sufficient only. On the eight-cycle with opposite chords, the requests 0 and 2 have three length-three paths, yet both occur in the maximum $\{0,2,5\}$. The checks verify the row property directly.

## 5. A simultaneous order test

Delete any nonempty $D$ touching a mark in $G$, and put $H=G-D$. On $|D|$ new sites use a triangle-free graph $Q$ with independent rows $R_i$ in $H$ disjoint across its edges. All added edges are bare. Minimum markedness forces a nonempty independent set $I$ of sites and a safe set of $H$ of size at least $C+1-|I|$ missing $R_I=\bigcup_{i\in I}R_i$.

After seeing $I$ we may choose **any** safe request $A_I$ outside $R_I$. The exchange calculation still applies to this union of rows even when it is not independent. It gives a safe selection containing $A_I$, missing $R_I$, of size at least
$$
                        C+1-|I|-e_{A_I}(R_I).                       \tag{5}
$$
Consequently it suffices for descent to specify, for every nonempty independent $I$, a set $P_I\subseteq D$ of size at least $|I|+e_{A_I}(R_I)$ that can join every such selection in $G$. It suffices to test selections meeting (5). The rows must be fixed in advance but both the requests and the returned points can vary with $I$. With $|D|\le M(d)$ one may take $Q$ with independence number at most $d$. The price uses the actual selected size, without charging $d$ at every test.

For example with one deleted marked vertex $v$ take an independent set of unmarked requests in $H$ whose neighbours include all original bare neighbours of $v$ and hit every edge in its link that still has a tip in $H$. No maximum through these requests can exist because $v$ could join it. Thus their length-three graph must have a component with more edges than vertices, and every neighbour cover in (3) must have a safe Hall shortage. More generally the avoiding row itself may cover some blockers. No existence of a suitable dominating request set is assumed.

[Checks](request_exchanges.py) compare the exchange prices with direct selections. A universal choice meeting the last test is still open.
