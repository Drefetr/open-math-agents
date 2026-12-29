# Marked descent on the same remainder

Use the notation of [the owner theorem](README.md). Only §3 onward uses a failure. All references to marked edges in a new graph use its own triangles.

## 1. The marks left by edge erasure

For any graph $A$, partially color its marked edges red or blue so that **each triangle meeting any color contains both colors**. Call this a partial signing. Let $K(A)$ be the marked edges that are blank in every partial signing.

**Erasure lemma.** $K(A)$ is the least possible set of marked edges among spanning subgraphs $B\subseteq A$ in which every $B$-safe selection was $A$-safe.

**Proof.** Delete blue edges. Red edges become bare, originally bare edges stay bare, and each destroyed triangle retains a red edge. Conversely for any such $B$, an original bare edge must remain by the two-point test. Color deleted edges blue and newly bare edges red. Each destroyed triangle must retain a bare edge by the three-point test. Every triangle meeting red was destroyed, so this is a partial signing.

The union of two colorable supports is colorable. Apply the first coloring and then the second only on the blank edges. A triangle already touched retains both colors. All other triangles see the second coloring unchanged. By finiteness, one signing leaves exactly $K(A)$ blank. Each of these blank edges belongs to an all-blank triangle, since otherwise we could color that edge alone in addition. Thus exactly these edges remain marked after deleting blue. In any other allowed erasure these edges cannot be deleted or become bare. $\square$

In particular $K(A')\subseteq K(A)$ for a subgraph $A'$ of $A$. Restrict any signing of $A$ to the edges marked in $A'$. All surviving triangles keep their colors. A nonempty $K(A)$ contains an unsignable graph, since a signing of its entire edge set would extend the maximum-support coloring.

**Reinforced links.** For any vertex $v$ use as vertices the $u$ with $vu\in K(A)$. Join $u,w$ if $vuw$ is a triangle of $K(A)$ and $uw$ belongs to a second triangle of $K(A)$. Every component is nonbipartite.

Indeed start from a signing leaving exactly $K(A)$ blank. If a component were bipartite, even an isolate, color the corresponding spokes by its two shores. An all-blank triangle touched in this way now has opposite spoke colors if its opposite edge had a second all-blank witness. In every remaining touched all-blank triangle color the opposite edge against a colored spoke. That edge has just this one all-blank triangle, so the choices are consistent. Triangles previously touched still have both colors. This enlarges the support, a contradiction. In a $K_4$-free graph the link is triangle-free, so every nonempty component has at least five vertices. In particular every positive degree in $K(A)$ is at least five.

## 2. Reduction to one representative per group

Take the repeated optimum from Theorem 4. Let $J$ consist of $T$ and one vertex $x_i$ per group, with precisely its assigned row and **no** edges among these representatives. Thus $J\subseteq R$. Put $K=K(J)$, $s_i=\deg_K(x_i)$, $s=\sum_i s_i$ and $k=|K|-s$. Write $H$ for the actual site output.

**Copy lemma.** $K(H)$ consists of the $k$ old edges of $K$ and all three replicas of each of its $s$ spokes. In particular

$$
 |K(H)|=k+3s=|K|+2s.
$$

Every triangle of $H$ is old or a replica of a one-root triangle of $J$. A partial signing on $J$ therefore lifts. Conversely choose any one copy per root and disregard the site edges, which are bare. This recovers $J$ as a subgraph and we may choose the representative of any specified spoke. Monotonicity gives the reverse inclusion. This also proves the formula with unequal positive numbers of surviving copies, weighting $s_i$ by their multiplicities, when trimming only sites.

For any **fixed** trim, the repeated optimum from Theorem 4 minimizes the surviving marked set even after optimal safety-preserving erasure. Indeed its triangles are contained in those of every feasible unequal-row output, and containment survives a common trim. To compare $K$, discard bare edges of the trimmed graphs temporarily. This leaves precisely their triangle edges and does not affect partial signings. Now apply monotonicity. Thus the rule optimizes this entire restricted procedure. It does not bound arbitrary rewiring or certify optimality among graphs constrained only by their caps.

For a spoke group, the reinforced graph $D_i$ of §1 at $x_i$ has vertices in $Z_i$ from Theorem 4. Its second witnesses are **old** points of $T$, since owners are disjoint. In particular $D_i$ is a subgraph of the intrinsically marked edges of $T$ on $Z_i$. The $D_i$ are vertex-disjoint. A bipartite intrinsic link on all forced contacts of group $i$ suffices for $s_i=0$, regardless of marks supported solely by copies.

## 3. The cost-nine obstruction

Assume the least failing cap $C$, order $n=M(C)+1$ and, **from here**, minimum $m(G)$ at this order and cap at most $C$. Then $m(G)>0$ by triangle-free comparison and $K(G)=\mathcal M(G)$ by the erasure lemma. Let $R$ be an induced remainder of order $n-9$ and cap at most $C-2$, and use four safe roots. A feasible design has $d=|X|\ge2$ by the smaller-cap argument of [§5](README.md). At $d\le3$ the 16 sites give order $n+3-d$ at cap at most $C$.

Put $\delta=m(G)-|K|$. It counts every original marked edge outside $K$ exactly once. For **each** choice of $3-d$ vertices $Y$ to trim,

$$
 m(G)\le |K(H-Y)|\le |K(H)|-|\{e\in K(H): e\cap Y\ne\varnothing\}|. \tag{4}
$$

The left side uses minimum marks on the trimmed and then erased graph. Intrinsic safety after trimming implies safety before trimming, and §1 handles the erasure. The right side uses monotonicity. At $d=2$ a site in group $i$ has $K(H)$-degree $s_i$, and an old vertex has its $K$-degree plus two if it meets a spoke. Substitution gives exactly (3) of the report. With no erasure the same reasoning gives the version with $\mathcal M(J)$. In particular an **upper** estimate on the surviving mark count by any exhibited erasure already suffices for strict descent.

Here are usable consequences.

* At $d=3$, if $\delta>0$ then $2s\ge\delta$ and at least one $D_i$ contains an odd cycle of length at least five. If $s=0$, the only possible tie has $K=\mathcal M(G)$, with every marked edge entirely on $T$. No loss of marks was assumed just from the order loss.
* At $d=2$ we must have $s>0$. Otherwise either $\delta>0$ already gives a contradiction or one can trim an endpoint of a surviving mark. Thus the maximum old degree in (3) is at least seven. In particular $2s\ge\delta+7$ and $2s\ge\delta+\max_i s_i$.
* At $d=2$ trim **any one old point** $y$. The copy lemma now applies to $J-y$. Its uncolorable edges are a subset of $K-y$. If no spoke survives in $K(J-y)$, (4) is impossible because $s>0$ and $k<m(G)$. The new reinforced graphs are subgraphs of $D_i-y$, so the disjoint union of the $D_i$ stays nonbipartite after any one vertex deletion. Even deleting a second witness outside the rows must leave some reinforced odd cycle after recomputation.

**The eight-point bound.** Every triangle-free graph on at most seven vertices becomes bipartite after deleting at most one vertex. If its shortest odd cycle has length seven, it is a chordless spanning cycle. Otherwise take a pentagon, with at most two outsiders. Each outsider has at most two cycle neighbours. For an outsider with two, avoid deleting their common middle vertex on the cycle. Its neighbours then have the same color on the remaining path. These at most two exclusions suffice if the outsiders are nonadjacent or one has no cycle neighbour. For adjacent outsiders their cycle neighbourhoods are disjoint. If a cross-pair of neighbours is adjacent on the cycle, also avoid deleting those two vertices. This ensures opposite colors for the outsiders. If there is no adjacent cross-pair and both neighbourhoods are nonempty, each is a singleton since the two non-neighbours of a cycle vertex on the pentagon are adjacent. Delete the middle of the two-edge path between the singletons. They now have opposite colors. This proves the claim, hence $s\ge8$ at $d=2$.

**Specialization to [79 §2](https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/README.md).** If the return deletes endpoints and a nonempty hit of their tips, it deletes a triangle. Each of its vertices has marked degree at least five in $G$ by §1 and minimality. Hence $\delta\ge 3\cdot5-3=12$. It follows that **$s\ge10$ at two deletions and $s\ge6$ at three**. In the two-deletion case, if only one group survives then $s\ge12$ by the site trim. More generally if $h$ removed vertices have positive marked degree, counting their distinct incident marked edges gives $\delta\ge\lceil5h/2\rceil$ and $\delta\ge5h-\binom h2$. Here “removed” means vertices outside $R$ or in $X$, whose incident edges cannot belong to $J$. The stronger triangle bound may be used together with either one.

All these inequalities concern one and the same return and assignment. Smaller-cap induction supplies only order. No full signing, separation of the host, or gain of nine for two ranks enters the argument.
