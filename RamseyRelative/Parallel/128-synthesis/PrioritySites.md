# Recovering roots after a priority merge

A missing required pair in [PriorityReturns](PriorityReturns.md) can pay for an additional vertex. The key is to **read the other roots' contacts before restricting the private graphs**. They give a simultaneous fallback of one site per root. Two sites are possible on a bipartite part of a link, even if the whole link is not bipartite. The resulting cost of shared deletions admits an integral version of the [repeated-contact LP](CutTariff.md).

## 1. Keep the earlier contacts

Let $G$ be four-clique-free, of safe rank $C$. Safety excludes original bare edges (edges without a common neighbour) and triangles. Take a nonempty safe set $A$ of $m$ roots, a deletion $Y$ outside it and $W=V(G)-(A\cup Y)$. Require that no triangle meets $A$ twice and $W$ once. This is automatic for independent roots. For adjacent roots put their common neighbours in $Y$.

For each $i\in A$ suppose we have a spanning subgraph $L_i$ of $G-Y-i$ with these properties.

* Each original forbidden clique still on its vertex set contains a bare edge of $L_i$ or survives as a triangle.
* Every edge on $W$ tipped by $i$ is bare in $L_i$.

In particular private return graphs as in PriorityReturns suffice when each private deletion outside its own root lies in $Y$. Restrict to the common deletion first. The conditions here also allow bare neighbours of $i$ in $W$. They will be single-point vetoes. Existence of these private graphs is a hypothesis.

Choose any order. A graph decides each available original edge it erases or keeps bare, leaving marked edges undecided. Use the first decision, default keep, on $G[W]$ to obtain $K$. **Compute decisions in the full $L_i$.** On any triangle in $W$ the first deciding graph erases a side and keeps a bare side, or no graph decides and the triangle remains. So every decided keep is bare in $K$, and every $K$-safe set is originally safe.

For $j\in A$ put in $D_j$ all original bare neighbours in $W$ and all $v\in W$ for which the first decision on $jv$ strictly before $j$ is a keep. Let $F_j$ consist of edges on $W$ tipped by $j$ that are missing in $K$.

**Prefix lemma.** $D_j$ is independent in $K$ and covers $F_j$.

Indeed for $uv\in F_j$ the erasure precedes $j$ by the second hypothesis. In the prefix before $j$ all graphs contain the vertices of $juv$. The first decision on this triangle keeps a bare side, necessarily a spoke since $uv$ is erased. Conversely if two of the decided-kept spokes have adjacent ends, the first decision on that triangle must erase the edge between their ends. An originally bare spoke cannot occur in such a triangle. This proves both assertions. Recomputing decisions after removing the other roots could lose the prefix argument.

## 2. A single smaller-cap graph

Optionally delete any further $Z\subseteq W$, and write $K'=K-Z$. For each $j$ keep the following demands on $W-Z$.

* Singletons are original bare neighbours of $j$.
* Pairs are surviving members of $F_j$.

One may discard any demand contained in no $K'$-safe set of size at least $C-m+1$. Call the retained family $\mathcal D_j$. For a nonempty pair-only family let $U_j$ be its union. Use the following rules.

1. With no demands, reserve $j$ for unconditional return on the large sets. Install no site.
2. With only pairs and $G[U_j]$ bipartite, install two adjacent sites. Join each to its own colour class.
3. Otherwise install one site joined to $D_j-Z$.

There are no other site edges. Write $e,b$ for the numbers of roots under rules 1 and 2. The graph has order and safe rank bounded as follows, with $n=|G|$.
$$
 \boxed{\quad n-|Y|-|Z|-e+b\quad\text{vertices},\qquad s\le C-e.\quad}       \tag{1}
$$

All new contacts are bare by independence of the rows and disjointness within each double. No old support changes. In particular the graph remains four-clique-free. A safe set has at most $m-e$ sites. If its old part $T$ has size at most $C-m$ we are done. Otherwise return every reserved root and the root of each occupied site. A selected site excludes at least one point of every retained demand of its root, by the prefix lemma or the colouring. Discarded demands cannot occur. Every other tipped edge survives bare by its owner's decision or an earlier keep. The condition on two roots excludes the last possible mixed triangle. Thus all these returns work together in $G$, proving (1).

The exact test for **two disjoint independent rows in $K'$ each hitting every retained demand** is no singleton and bipartiteness of
$$
 K'[U_j]\ \cup\ \{\text{retained pairs}\}.
$$
Every demand edge must have one end in each row, forcing all its endpoints into the colouring. Conversely the shores work. Without discarding demands this graph is exactly $G[U_j]$, since every original edge there is tipped by $j$. With discards the smaller test can improve rule 2. In particular a nonempty star of lost pairs always earns the extra site in the absence of singletons, by triangle-freeness of the link.

## 3. Joint physical price

At the least failing cap take $n>M(C)$, where $M(t)$ is the largest triangle-free order at independence at most $t$. For $e>0$, smaller-cap comparison forces
$$
 |Y|+|Z|+e-b\ \ge\ B_e=n-M(C-e).
$$
For $e=0$ the analogous bound with $B_0=0$ needs maximum order at cap $C$. In particular if all bare neighbours of the first root are deleted, it is reserved and $e+b\le |Y|+|Z|-1$ by $M(e)\ge 2e$ and disjoint union. The stronger price $B_e$ may be much larger.

Here is an exact common-payment optimization for fixed certificates. Start before $Z$ with $e_0>0$ reserved roots and $b_0$ doubles. For each remaining root $j$ fix a bundle $Q_j\subseteq W$ whose deletion allows rule 1 or 2. One can include the singleton demands and a transversal of the odd cycles of the exact test graph. Reuse the previous discards, since induced restriction can only shrink the safe family. Any superset of the bundle still works.

For a subfamily $J$ pay $Z=\bigcup_{j\in J} Q_j$. Credit one per newly eligible root. An extra reservation in place of a double costs two vertices but earns at least two in Ramsey price by disjoint union with an edge. Hence, for $h$ remaining roots,
$$
 \boxed{\quad |Y|+e_0-b_0-B_{e_0}\ \ge\
 \max_J (|J|-|\bigcup_{j\in J} Q_j|)=h-\nu.\quad}                    \tag{2}
$$
Here $\nu$ is maximum matching size between roots and their bundle points. The inequality follows from $B_e-B_{e_0}\ge 2(e-e_0)$ and $e+b\ge e_0+b_0+|J|$. The equality is Hall deficiency. Equivalently maximize $\sum p_j-\sum t_v$ in the unit box with $t_v\ge p_j$ on bundle incidences. Threshold all variables together at a uniform level. Expected integral surplus is the LP value, so there is no rounding loss. This optimizes the unit credits for the given bundles, without claiming optimal choices of odd-cycle transversals or a fixed-cardinality rounding theorem.

## 4. Controls and scope

Take a central triangle with one private root on each edge, joined to its ends. For each private graph remove its root and erase the other two central edges. The remaining central edge and the other roots' spokes are bare. The original rank is four (all roots and one centre, or at most two centres and two roots). All three central pairs cannot simultaneously be bare on the three centres. In every order the first root is reserved and the other two have one live pair each. Formula (1) gives seven vertices at rank three from six at rank four. Disjoint repetition gives the same gain per copy in every interleaving.

For a genuine limitation take a cone on a pentagon and an isolated root. Use the apex as the other root. The isolated root's private graph erases the rim, keeping all spokes bare. The apex's private graph keeps the rim. With the isolate first, the entire rim is lost and live, and the prefix row is the whole rim. Two disjoint rows fail.

For a shared bill instead add a single new point adjacent to just the two later roots of the central triangle example. The rank remains four. Taking that point excludes both later roots and allows at most two centres and the first root. Before deletion there is one reservation and two single sites. Both bundles consist of the new point alone, so the matching deficiency is one. Either upgrade credited alone breaks even on this bill. Taking both gains one over the baseline at the same reduced cap.

These controls are below first-failure order. The unresolved issue is to obtain private graphs and sufficiently many cheap upgrades in one extremizer. The matching measures the cost of enforcing chosen upgrades. It does not prove they must pay. See [the finite checks](priority_sites.py).
