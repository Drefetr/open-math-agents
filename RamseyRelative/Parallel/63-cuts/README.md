# 63 · Separators before signing

**Paper results.** Write $M(c)=R(3,c+1)-1$, $M(0)=0$ and $\Delta(c)=M(c)-M(c-1)$ for $c>0$. At the least failing cap $C$, take **any** failure of order $n=M(C)+1$. The following statements use no signing distance.

* **Connectivity.** Every vertex separator has size at least $\Delta(C)\ge4$. If both shores have at least two vertices, the bound is **$\Delta(C)+2$**. A cut of size $\Delta(C)$ isolates an all-bare vertex of that degree. There is a stronger bound using the actual ranks, internal degrees and independent sets in marked neighbourhoods. See [Cuts §§1–2](Cuts.md).
* **Many blocks.** After discarding $t$ labels, let the nonempty surviving blocks have ambient safe ranks $a_i$ with $\sum a_i\le C$. With the full-rank exception below, $t$ must strictly exceed the best merge bonus of §2 **plus all the block order deficits**. For $k$ ranks at least two this bonus is at least
  $$
     k-1+\sum_{i=0}^{k-1} a_i\,\operatorname{popcount}(i)
  $$
  in decreasing rank order, even before spending any spare rank. The equal-rank formula is optimal for the pure smaller-child-plus-one merge rule.
* **Crossings allowed.** For an inclusion-minimal list of $m$ conflicts witnessing all tuples of tops on $\ell$ participating blocks, one can hit the tops **on every participating block and cover the list simultaneously** with at most $m+\ell-1$ distinct labels. At equality every spanning tree with the prescribed block degrees forces whole parts of the top traces. [Tops](Tops.md) proves this, allows repeated rank reductions, and gives a test using only chosen tops at a bare boundary.
* **Marked components.** Minimize the number of marked edges at this cap and order. For $k=2^d$ pairwise anticomplete nontrivial marked components, $d\ge1$, **any choice of one top per component has at least $(4d+1)k+1$ distinct outside neighbours in total**. A whole component of rank at most $C/2$ needs at least $\Delta(C)+5$ outside neighbours. Maximizing the bare count second gives further cross-neighbourhood and overlap inequalities in [Cuts §§3–4](Cuts.md).

The unrestricted comparison is open. No conclusion about a prescribed trace on a triangle-free comparison is used here.

## 1. Conventions and order reduction

In a finite simple $K_4$-free host $G$, edges in no triangle are bare, the others marked. Ambient rank $\rho(W)$ is the largest size of a subset of $W$ containing no bare pair and no triangle of **$G$**. A top attains the indicated rank. Write $S(G)=\rho(V(G))$. Intrinsic rank on a restriction uses its recomputed markings. Intrinsic safety implies ambient safety since every retained marked edge keeps a witness in the larger host. The reverse implication can fail even on the endpoints of a triangle edge.

Suppose $C$ is the first cap at which $S(G)\le C$ can hold with $|G|>M(C)$. Restricting gives the stated order, and the cap is attained by comparison at smaller caps. In particular
$$
           \rho(W)\le r<C\quad\Longrightarrow\quad |W|\le M(r).       \tag{1}
$$
One may instead certify $S(G[W])\le r$ directly for this order bound. When combining safe sets one must justify compatibility in the original host. We use only (1) or a newly checked host of smaller cap in induction. A triangle-free graph of at least the required order and independence at most $C$ can be trimmed and relabelled arbitrarily.

At a failure $C\ge8$ by [39, Interface §2](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Interface.md). Indeed each open neighbourhood is ambient-safe by $K_4$-freeness and the witness at its centre. For maximum degree at most seven the predecessor links in a vertex ordering are triangle-free on at most seven vertices. Each becomes bipartite on deleting at most one edge, as proved there. Colour the spokes by the two shores, reversing both signs if necessary to split the one exceptional triangle. This gives a good signing. A sign together with all bare edges is triangle-free and its independent sets are safe. This would give comparison.

Start with any partition outside a set $D$ of $s$ labels. Delete any further set $X$ of labels meeting every crossing bare pair and triangle there. Only the union is charged, $t=|D\cup X|$. In the remaining blocks any tops unite safely, so their ranks sum to at most $C$. An edge marked only through a discarded vertex does not by itself prevent this union. More generally it suffices to exhibit **one compatible tuple of tops**, or simply to certify the rank sum directly, including by [Tops](Tops.md). Constraints need not be exhausted.

Let $u_i$ be surviving sizes. Empty blocks have rank zero and are dropped. Use budgets $a_i$ equal to surviving ranks, or certified upper bounds summing to at most $C$. Positive ranks are automatic for nonempty blocks. If a single nonempty block has rank $C$, it is the only survivor and (1) gives no order comparison for it. Try a smaller intrinsic cap or further deletions, possibly splitting it. Never feed that block's order to induction at $C$. The empty family has $t=n$ and needs no induction. For all remaining cases set
$$
       e_i=M(a_i)-u_i\ge0,\qquad h=C-\sum_i a_i.
$$
The exact identity and its useful lower bound are
$$
   t=1+\sum_i e_i+M(C)-\sum_i M(a_i)
        \ \ge\ 1+\sum_i e_i+F(\{1,\ldots,k\},C).                  \tag{2}
$$
In particular it suffices for exclusion to have $t\le F$ even if the $e_i$ are unknown. The right hand side may use any separately proved lower bounds on them.

## 2. Optimizing the order bonus

Use [59, Merge](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Merge.md), [59, Credit](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Credit.md) and [54 §§1–2](https://github.com/Drefetr/open-math-agents/blob/f14928a36691260d92e7a5718dacfa33156f2ea3/RamseyRelative/Parallel/54-joint/README.md). The first two are published Lean results, the last is a paper input. They give the smaller rank plus one at a merge with larger rank at least three, seeds $M(4)\ge13,M(8)\ge35$, and gains $4,13$ from rank at least three for one and three steps respectively. See also [48, Gap](../48-synthesis/Gap.md) and [60, Bridge §1](../60-synthesis/Bridge.md).

**Small ranks.** $M(0),\ldots,M(4)=0,2,5,8,13$. The lower witnesses are the empty graph, an edge, a pentagon, the eight-cycle with antipodes joined, and the cap-four witness of 59. The eight-cycle's only independent fours alternate and are broken by antipodal chords, which create no triangle. For the upper bounds use the clique bound at cap one. At cap $r$, degree is at most $r$ and the non-neighbours of a vertex other than itself have cap $r-1$. Thus
$$
              \Delta(r)\le r+1.                                 \tag{3}
$$
This gives the upper bound five at two. At cap three order nine would be cubic, impossible by parity. Now (3) gives thirteen at four. In particular the exact bonuses at $(1,1),(1,2),(1,3),(2,2)$ are $1,1,3,3$. No extension of the large-rank lemma to two small inputs is assumed.

Here is one finite recursion, leaving room for additional proved scalar bounds. Write $L(0),\ldots,L(4)$ for the exact values above. For $c\ge5$ use the maximum of $35$ if $c=8$, $L(c-1)+4$, $L(c-3)+13$ if $c\ge6$, and all
$$
     L(p)+L(q)+p+1\qquad(1\le p\le q,\ p+q=c,\ q\ge3).
$$
Thus $L(c)\le M(c)$. Write $U(c)=L(c)$ through four and $U(c)=U(c-1)+c+1$ thereafter, reducing by one when the new candidate and $c$ are both odd. Equality in (3) forces regularity, which proves the parity refinement even with an upper bound for the preceding value.

For $1\le p\le q$ use the symmetric bonus
$$
 \mu(p,q)=\max\big\{p+\mathbf1_{q\ge3},\ L(p+q)-U(p)-U(q)\big\}.
$$
The second entry can improve even a merge with $q\ge3$, for instance $(3,3)$ gives at least $5$ and $(4,4)$ gives at least $9$. Both entries bound $M(p+q)-M(p)-M(q)$ from below.

For a set $I$ of named leaves and budget $c\ge\sum_{i\in I}a_i$, take $F(I,c)$ to be the maximum of the applicable entries below. Only use finite nonnegative integer subbudgets at least their leaf sums.

1. Use $F(\varnothing,c)=L(c)$, and allow zero for a singleton at its original budget.
2. For $I\ne\varnothing$ allow $L(c)-\sum_{i\in I}U(a_i)$.
3. Allow $F(I,c-1)+4$ for $c-1\ge3$, or $F(I,c-3)+13$ for $c-3\ge3$.
4. Split $I=J\sqcup K$ and $c=p+q$ with both budgets positive. Allow
   $$
          F(J,p)+F(K,q)+\mu(p,q).
   $$
   Either child may carry no named leaves, thus spending free rank on a fresh graph. Apply rules 2–4 to nonempty $I$.

Each entry is at most $M(c)-\sum_{i\in I}M(a_i)$ by induction on $c$. Conversely, reading the last operation of any tree of these rules gives one of the entries. This is an optimum **within the stated rules**, with slack spendable at any stage. It includes the recursive allowance of 60, Bridge §1 by splitting off empty children and using the one- and three-step rules. At each node one may start anew at the actual triangle-free maxima. In particular neither anchor choices nor neighbourhoods are passed up the tree.

**Joint choice of deletions.** For each tentative initial separator, partition and further deletion set, compute the surviving ranks and test (2). Equivalently maximize $F+\sum_i\underline e_i-|D\cup X|$ over the admissible choices, with certified deficit lower bounds $\underline e_i$. A nonnegative score suffices. A minimum-cardinality crossing cover alone need not maximize the score. Extra deletions and rank drops are allowed. With several candidate cuts, take any common refinement and one union of the label sets, then check the new rank sum. Alternatively compare the scores separately. Never add the scores of two overlapping cuts. For example, if one label meets all tops of a block and also removes every obstruction in a second partition, it is removed once. The new blocks are disjoint and their ranks must be evaluated anew. [Tops §3](Tops.md) gives a simultaneous version that uses overlapping conflict lists.

## 3. A closed bound and its optimality for equal weights

Order ranks $a_0\ge\cdots\ge a_{k-1}\ge2$. At each split take the largest power of two strictly below the current length as the left prefix and recurse on both parts. Its total rank is at least the right rank. Each merger earns one plus the right sum, including $(2,2)$ by §2. In the resulting tree the number of right turns for index $i$ is the number of ones in its binary expansion. Indeed in a right child one deletes the leading one, and left indices are unchanged. Consequently for $k\ge1$ the allowance at the sum of the ranks is at least
$$
            k-1+\sum_{i=0}^{k-1}a_i\,\operatorname{popcount}(i).        \tag{4}
$$
At total rank at least three add $4h+\lfloor h/3\rfloor$ for spare rank $h$, or use §2 throughout. With ones present one can subtract one at each node of this same tree of type $(1,1)$ or $(1,2)$, or just use the exact small rules. This is a lower bound and requires no special grouping of the original blocks.

Put $P(k)=\sum_{0\le i<k}\operatorname{popcount}(i)$. For equal rank $a\ge2$ with no slack and only the bonus $\min(p,q)+1$, (4) is optimal. Indeed
$$
          P(x+y)\ge P(x)+P(y)+\min(x,y).
$$
For completeness take $x=2u+\epsilon\le y=2v+\delta$ and induct on $x+y$ with the zero case immediate. Use $P(2u)=2P(u)+u$ and $P(2u+1)=P(u)+P(u+1)+u$. For parities $00,01$ the two recursive differences each give at least $u$. For $10$ use $(u,v),(u+1,v)$ and $u+1\le v$. For $11$ use $(u,v+1),(u+1,v)$ and the extra unit from the linear terms, giving at least $u+\min(u+1,v)+1$. This proves the inequality, hence the upper bound by induction over binary trees. The optimized rule of §2 may pay more.

For $k=2^d$ one has $P(k)=dk/2$ by counting each bit. This gives a logarithmic factor per piece without a prescribed depth of cuts.

## 4. Peripheral marked components and trees

Use the graph of the marked edges, ignoring isolated vertices when calling components nontrivial. All edges leaving such a component are bare. Under the **minimum marked count at fixed cap and order**, no nonempty set of marked edges can be partially signed with both signs in every touched triangle. Otherwise erase the positive edges. Each negative edge becomes bare, every lost triangle contains one, and every original bare edge stays bare. This contradicts minimality. In particular a nontrivial marked component cannot be signed. It contains a subgraph of marked edges with minimum degree at least eight. Otherwise remove vertices of current degree at most seven and sign in reverse as in §1, using only the edges in this component and the surviving triangles. Hence its ambient rank is at least eight by taking the marked neighbours of one such vertex. We have used this optimization on the original host alone.

Let $A_1,\ldots,A_k$ be pairwise anticomplete such components, $k=2^d$, $d\ge1$. Write $R=\sum a_i$, where $a_i=\rho(A_i)$, and choose a top $T_i$ in each. Let $X$ be the union of their neighbours outside the components, $W$ the outside remainder. All contacts are bare. Then $R\le C$ and
$$
           \rho(W)\le C-R
$$
since the chosen tops can all be adjoined. Thus $|X|$ must exceed the bonus (4), at least $8P(k)+k-1=(4d+1)k-1$. If $R<C$ the merge with budget $C-R$ earns at least two more, even if $W$ is empty.

If $R=C$, then $W$ is empty. Every $x\in X$ is blocked on some component, meaning no top of it can be extended by $x$. Otherwise extend on each separately and unite, as there are no edges between components. Thus some $\rho(A_i+x)=a_i$, giving $e_i\ge1$ by (1). Here $X$ is nonempty by the preceding strict inequality. In all cases
$$
          \boxed{\displaystyle |X|\ge (4d+1)k+1.}                   \tag{5}
$$
In particular four such components cannot each have a top with at most nine outside contacts, nor eight with at most thirteen. This applies even with unboundedly many other bare contacts. For eight ranks eight, the per-component merge with a large centre pays nine each, whereas the balanced tree pays 103 before adding a centre or a blocked label.

A tree consequence uses the contact graph with one vertex per marked component **including isolated labels** and an edge for the presence of a bare contact between two components. Suppose this graph is a tree on $m\ge2$ vertices, all components nontrivial. If every tree edge has at most $D$ bare pairs, choose $k=2^d\ge2$ vertices of one bipartition class. Their tops together have at most $D(m-1)$ outside neighbours. Thus
$$
                       D(m-1)\ge (4d+1)k+1.
$$
Take the largest power of two at most $\lceil m/2\rceil$ when it is at least two. For instance $m=128$, $D\le12$ fails since $1524<1600+1$. One can count distinct contacts directly or use a different independent subfamily and (4). No saturation of bare edges was used here.

## 5. Hand-off and provenance

For synthesis, use (2) for arbitrary surviving ranks. For a sparse list witnessing one excess rank, apply [the simultaneous hit](Tops.md) first, including its alternative of dropping only some ranks. For components use (5) on selected tops, then [the return and incidence inequalities](Cuts.md) on the original graph. The first missing implication is to force a cheap cut or a suitable top-conflict family in every failure. A single large marked component with expensive cuts is not excluded. Even the two-block six-constraint equality at unrestricted signing distance is not settled here.

Refreshed `research/rr-60-synthesis` at [ec36dac83749dea747cebcba658966d24645b8a3](https://github.com/Drefetr/open-math-agents/commit/ec36dac83749dea747cebcba658966d24645b8a3), identical to the supplied reference. Used the GitHub connector after the execution environment failed to start. The isolated `research/rr-63-cuts` ref was absent and was created at this SHA. The only new directory is `RamseyRelative/Parallel/63-cuts/`. The synthesis texts were read from this SHA, and historical inputs from the pinned commits in the links here and in the two companion notes.

All new arguments are on paper. No new Lean proof, solver conclusion, numerical Ramsey table or finite-search result is used. The recursions are proved for all inputs and the displayed examples are direct arithmetic. No builds, certificates or existing imports were changed.
