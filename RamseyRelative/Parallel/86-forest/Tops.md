# Simultaneous transversals at excess two

These are paper arguments using [63, Tops §§1–2](https://github.com/Drefetr/open-math-agents/blob/d14140d844702593c9aad92b248ca8e4cbdc2b38/RamseyRelative/Parallel/63-cuts/Tops.md). Throughout, blocks are disjoint. Crossing constraints may be just a witnessing list. There is no signing or optimization hypothesis.

## 1. Projecting the covering list

After setting aside $s$ vertices, suppose the ambient ranks $a_i$ of the blocks sum to $C+2$. A near in block $i$ is any ambient safe set of size $a_i-1$, including those that do not extend. An index has a nonempty part in each of its participating blocks. It occurs when **all** those parts are present. Take an inclusion-minimal list $F$ covering every tuple of tops except that one arbitrary block takes a near. In other words, require every choice of the exceptional block and every near there. All-top tuples are then covered by containment. The full list of crossing bare pairs and triangles has this property by the cap. A sublist must be checked against these same families.

Let $m=|F|$ and let $k$ count blocks participating in $F$. For a participating block let $t_i,h_i$ be the minimum number of labels hitting its tops, respectively all its nears. We use $h_i$ only when $a_i\ge2$. A hit of all nears also hits all tops.

**Projection lemma.** Start with the participating blocks. At any stage with remaining nonempty set $B$, keep the indices meeting $B$, dropping their parts outside $B$. Choose some $P\subseteq B$ and require this projected list to cover the product with nears on *all* of $P$ and tops elsewhere in $B$. Take an inclusion-minimal subcover $H$ for this product and let $A$ be the blocks of $B$ that it touches. Require $P\subseteq A$. Record $P$, remove $A$ and continue. The empty choice of $P$ is always feasible. For $d$ stages and union $J$ of recorded pivots there is a single choice of at most

$$
                         m+k-d                                       \tag{1}
$$

labels hitting every listed constraint and hitting all near families on $J$ and all top families on the other participating blocks.

Indeed, the indices missing $B$ form a proper sublist of $F$. By minimality there is a singly-near tuple avoiding them. Keep its choices outside $B$. Any avoiding all-top tuple on the projection would complete this to an avoiding tuple with at most one near. This proves feasibility for $P=\varnothing$. For any admissible choice apply 63's simultaneous forest to $H$ on $A$, with the specified local families. The product is covered there since the omitted families are nonempty and have no occurrence conditions in $H$. One representative per forest edge hits the required families and all of $H$ at cost at most $|H|+|A|-1$. No index in $H$ meets a subsequent remaining block. Pay once for each leftover index, choosing one representative. Summing proves (1). No assertion of a projected near cover is needed except where explicitly tested.

Two useful consequences are as follows.

* Always $\sum t_i\le m+k-2$. Start with a minimal all-top cover. If it omits a participating block, use (1) with at least two stages. If it spans, it has at most $m-1$ indices. Indeed a minimal all-top list would have a tuple with a unique occurrence. Removing a label in that occurrence avoids everything, contradicting the singly-near hypothesis. For the spanning case the saving here is for hitting tops alone.
* If $i$ occurs in every all-top subcover, then
  $$
                       h_i+\sum_{j\ne i}t_j\le m+k-1.                \tag{2}
  $$
  Take $P=\{i\}$ at the first stage. Its subcover also covers tops and must involve $i$. The full list is hit too. More generally the same estimate holds if just one such minimal near subcover involves $i$.

A pivot cannot be freely prescribed. Take four disjoint pentagons with one extra point $x_i$ in each block and just two crossing edges $x_1x_2,x_3x_4$. Each rank is three, the total cap is ten and both edges are necessary to cover all singly-near tuples. All edges are bare. Each $t_i=1$, each $h_i=4$ since at most two points can remain with independence at most one. Thus even one near pivot and the other tops cost seven, exceeding $m+k-1=5$. This is a counterexample to a transversal inference alone.

**Comparison.** Drop two ranks on $J$, one on the other participating blocks and zero elsewhere, obtaining budgets $b_i$. Provided $k+|J|\ge2$ and all positive budgets are below $C$, a necessary condition for failure is

$$
  s+m+k-d\ge 1+F_{86}(b;C)+\sum_{\rm untouched}(M(a_i)-|A_i|),      \tag{3}
$$

where $F_{86}$ is the ordinary allowance of [Merge §4](Merge.md) including 63's rules on the positive budgets. The same test uses $m+k-2$ for the top-only variant above. Delete the transversal and apply order comparison in each participating block, including order zero at budget zero. There are $k+|J|-2$ spare ranks. Each comparison is independent. In particular (2) for several pivots does not authorize dropping all of them twice on one payment.

## 2. Two equal blocks

Take two blocks of rank $a=p+1\ge5$, $C=2p$, and $m$ crossing constraints covering all singly-near tuples. Here $m$ can count the originally supplied list, with each constraint meeting both blocks. **Comparison follows if $s+m\le a+4$. For $m\ge13$ it follows even at $s+m=a+5$.**

Write $u_i$ for block orders, $\delta=M(p)-M(p-1)$. Each near-versus-top product gives $h_1+t_2,h_2+t_1\le m+1$ directly by the two-block forest. The order inequalities are $u_i\le M(p)+t_i$ and $u_i\le M(p-1)+h_i$. Use

$$
 M(2p)\ge\max(2M(p)+p+1,\ 2M(p-1)+p+10)
$$

from the ordinary merge and 65. Failure gives

$$
 s+m\ge p+1+\max(\delta,9-\delta)\ge p+6=a+5.
$$

Equality in the final threshold forces $\delta\in\{4,5\}$ and equality throughout both order and transversal estimates, so $u_i=M(p)+t_i$ and $h_i=t_i+\delta$. See `near_pair` in [Forest86.lean](Forest86.lean).

We give the boundary details because they also apply to three blocks. In a covered product with every constraint touching every block, let the local transversal costs be $c_i$ with $\sum c_i=m+k-1$. Then **any** $c_i$ indices hit the corresponding local family by whole-part occurrence. Partition their complement into sets of $c_j-1$ indices on the other blocks. On each choose a local set avoiding full occurrence of its assigned parts, possible by the cost. A local set missing all $c_i$ parts would now avoid the whole list. Moreover every local set contains at least $m-c_i+1$ parts, and any specified $m-c_i+1$ parts occur together by avoiding the complement. If $c_i\ge2$, parts there are disjoint since two sharing a label in such a hit save one representative.

Apply this to the two orientations. In each block the parts are disjoint by $h_i\ge5$ and any $h_j$ parts occur in a top, where $j$ is opposite. One representative per part induces a triangle-free graph. It cannot have an independent $\delta$-set. Delete representatives of $t_i$ other parts, possible since $h_i\le m$. This leaves order $M(p)$ and rank at most $p$. Every surviving ambient $p$-set meets the proposed independent set by the $h_i$ rule. Attach a bare site on that row in the induced graph. All new edges are bare and the old induced markings stay unchanged. Intrinsic safety of the old selection implies ambient safety, so the new cap is at most $p$, impossible.

For $\delta=4$ nine representatives suffice by the independent four on nine triangle-free vertices. For $\delta=5$ and $m\ge13$ choose $i$ with $t_j\ge5$, since $t_i+t_j=m-4$. There are two disjoint independent fours by applying the nine-point bound twice. Delete $t_i+1$ other representatives, possible since $m-t_i-1=t_j+3\ge8$. At order $M(p)-1$ each four hits all surviving $p$-sets. Add adjacent sites with these disjoint rows. No triangle is created, at most one site can be selected and the order again exceeds $M(p)$.

## 3. Three equal blocks and rainbow triangles

Take three blocks of rank $a=p+1\ge5$, $C=3p+1$. Suppose $m$ triangles each with one vertex in each block cover all singly-near tuples. Then **$s+m\le2a+8$ suffices, as does $s+m=2a+9$ when $m\ge9$.**

For every pivot $i$ the one-product forest gives $h_i+\sum_{j\ne i}t_j\le m+2$. Use the same two bounds at $2p$ and merge with $p+1$, using the four-point increment there. This gives

$$
 M(3p+1)\ge 3M(p)+2p+7+\max(0,9-2\delta).
$$

Failure forces $s+m\ge2p+6+\max(\delta,9-\delta)\ge 2a+9$. At that last boundary $\delta=4$ or $5$, $M(p+1)=M(p)+4$, $u_i=M(p)+t_i$, $h_i=t_i+\delta$ for every $i$ and $\sum t_i=m+2-\delta$. All pivot products attain equality, so §2's whole-part rule applies. Each block has $m$ distinct representatives inducing a triangle-free graph since any three occur in a top ($m-t_i+1\ge\delta+1$). Again an independent $\delta$-set is impossible.

Suppose $m\ge9$. This excludes $\delta=4$. Also $t_i\le4$ by the order bound at $p+1$. At four, an independent four hits every top and permits one more site at full order. At three, two disjoint independent triples exist by taking one on six and another on the remaining at least six. They permit two adjacent sites at deficit one. Both contradict comparison. Thus $t_i\le2$, forcing $m=9$ and all $t_i=2$.

On any one block the nine representatives have independence exactly four. They partition into independent sets of sizes $4,3,2$. Indeed take a maximum four $A$. If the remaining five are bipartite, their components admit a split $3+2$ unless they form a four-leaf star (for disconnected graphs balance the two shores of each component, flipping components as necessary). For a star each point of $A$ must see a leaf to avoid an independent five, so the centre misses all of $A$, impossible. Otherwise the remaining five form a pentagon. Each cycle point sees at least one of $A$, while each point of $A$ sees at most two cycle points. Some cycle point has a single neighbour in $A$. Swap the two. Outside the new four there is a four-vertex path plus the point removed from $A$, missing both ends and seeing at most one internal vertex, which admits a $3+2$ split.

Now attach a three-vertex path to the original induced block, using the two-set as centre row and the four and three as end rows. All three rows independently hit every top. The end rows together hit every near since $h_i=7$. The rows are disjoint and independent, so all new edges are bare and old markings unchanged. This gives cap $p+1$ with three new sites at deficit two, a contradiction.

## 4. One excess unit and a forced star

At excess one take a minimal top cover with $\sum t_i=m+k-1$. In an incidence tree of the degrees supplied by 63 §2, fix $i$ with $|A_i|=M(a_i-1)+t_i$. Delete one representative from each of $t_i-1$ distinct edges of its star. Their parts are disjoint by equality. Let $K$ be the induced remaining block and $B$ the union of **whole** parts completing those same indices to a permitted star, over every possible completion. Then $|K|=M(a_i-1)+1$ and every ambient top surviving there contains $B$, since each permitted star covers the top family. Smaller-cap comparison forces an intrinsic $a_i$-set. In particular if a forced part lost a deleted representative, the equality was impossible.

The following test strengthens the witness condition and uses the link operation from [65 §6](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md). In $K$ or after any sequence of the reductions below, every two points in $B$ must be adjacent or have a common neighbour. **Every forced edge must stay marked, and its endpoint in the other endpoint's link must lie in a nonbipartite component**, in both directions.

Indeed an absent pair without a common neighbour can be made bare without creating any triangle. That kills all $a_i$-sets, impossible at this order. A bare forced edge already kills them. For a bipartite link component at a vertex $x$, keep the spokes to one shore and delete the spokes to the other. Every touched triangle has a retained spoke now bare, and no old bare edge is removed (use only components with an edge). Thus every safe selection after recomputation was safe before. If the component contained a forced edge's other endpoint choose its shore to keep that edge, now bare. The same monotonicity holds for deleting one sign in any partial signing splitting every touched triangle on its signed edges. Iteration preserves the forced set on every surviving $a_i$-set, and order forces such a set after every step. In particular a signable remainder cannot support a forced edge. The tests apply separately to each deletion choice, with no common optimizer assumed.
