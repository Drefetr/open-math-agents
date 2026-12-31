# Charging support loss to distinct exterior edges

**Result.** At Ramsey order there is a single near-maximum selection in which the three matchings of [Selection layers](SelectionLayers.md) still serve a computable number of labels when supporting tips must also be disjoint within each matching. The bound uses the actual number of available exterior edges. Falling short forces an ordered sequence of matchings in one triangle-free graph. Every step has different labels within its matching, exposes previously uncharged edges and exhausts all their exterior supports. In particular five groups are unnecessary for a quantitative forced change of selection, although the change bound differs from the earlier one.

## 1. One parameter for both conclusions

Use [one minimum-marked first failure](StructuralGuide.md) of rank $C$ and order $M(C)+1$. Fix an independent pool $P$ of size $p$, $1\le d\le p$, and an initial deletion $Y$ outside $P$. Write
$$
   H=G-(P\cup Y),\quad B=\Delta_d(C)-p-|Y|\ge0,\quad
   L=C-d+1,\quad m=p-d+1 .
$$
Here $\Delta_d(C)=M(C)-M(C-d)$. After any further deletion $D$ of at most $B$ vertices of $H$, smaller-cap comparison supplies an intrinsic $L$-selection $T$ of $H-D$. It is also safe in $H$.

A contact at $i\in P$ uses an original bare pair $ix$ with $x\in T$ or an original triangle $ixy$ with $x,y\in T$. In the latter case reserve a surviving tip of $xy$ in $H-D$. It is outside $T$. In either output each label is used at most once overall. Within each group the exterior endpoints and reserved tips must be pairwise disjoint.

* For three groups put $s=m$.
* For one group put $s=\lceil m/3\rceil$.

In both cases there are $s$ contacts before reserving tips by [the one-selection theorem](SelectionLayers.md#3-one-selection), taking the largest group in the second case. The argument also works with any better guaranteed starting bound. For example if the full record graph in $H$ is bipartite use two groups with $s=m$ or one with $s=\lceil m/2\rceil$.

Let $E$ be the set of edges of $H$ with a tip in $P$ in the original graph and at least one tip in $H$. Put $e=|E|$. On some intrinsic $L$-selection of $H$ we can serve, **with tips**, at least
$$
              \boxed{\min\{s,\lceil s(B+1)/e\rceil\}}.            \tag{1}
$$
Use $s$ when $e=0$. This counts endpoint edges once, regardless of the numbers of labels and tips on them. A stronger test below only counts certain triangle-free subgraphs. The order input is uniform over physical deletions. No graph produced by a different extremal construction enters the proof.

## 2. A failed assignment exposes a matching

Suppose at most $k<s$ contacts with tips are possible on every intrinsic $L$-selection of $H$. Necessarily $k\ge1$ since a single selected edge has a tip. This upper bound persists in all induced remainders, where tips are recomputed. Set $\lambda=s/k>1$.

Fix any eligible $D,T$ and start with exactly $s$ contacts in the allowed groups. In each nonempty group solve the bipartite matching problem from contacts to surviving tips, giving bare contacts their own private dummy. Every matched subfamily works because all the tips lie outside the entire selection. The sum of the matching sizes is at most $k$, so some group of size $g$ has matching size $b\le g/\lambda$.

Take a minimum bipartite cover. If it includes $c$ contacts, the remaining $g-c$ contacts see at most $b-c$ right vertices, and
$$
                     g-c\ge\lambda(b-c).
$$
After dropping bare contacts and their private dummies we have a nonempty family of pairs with at least $\lambda$ times as many pairs as distinct tips. Indeed $g>b$, and dropping each bare contact only increases the difference of the two cardinalities.

For a tip set $Z$ let $F(Z)$ be all group pairs whose entire nonempty surviving tip set lies in $Z$. Choose an inclusion-minimal nonempty $Z$ among the right vertices just obtained with $|F(Z)|\ge\lambda |Z|$. Write $F=F(Z)$ and $z=|Z|$. Then
$$
        1\le z\le k,\qquad |F|\ge\lceil\lambda z\rceil .
$$
The edges of $F$ form a matching on $T$, and their labels are distinct. For each nonempty $U\subseteq Z$ the pairs in $F$ having a tip in $U$ number at least $\lambda |U|$, strictly more for proper $U$, by subtracting $F(Z-U)$. Thus each tip supports at least $\lceil\lambda\rceil$ disjoint pairs with different labels. Hall also assigns $\lfloor\lambda\rfloor$ such pairs to each tip without reusing a pair across tips.

Delete $Z$. All of $F$ becomes bare. Every later intrinsic selection of size $L$ must omit at least one endpoint per edge and therefore replace at least $\lceil\lambda z\rceil$ points of $T$.

## 3. An ordered obstruction with a finite budget

Repeat until the cumulative tip deletion first exceeds $B$. The last step only records a forced deletion. We require no new selection after crossing the budget. Let the steps be $(T_i,F_i,Z_i)$, write $D_*=\bigcup_i Z_i$, $t=|D_*|$, and $q$ for the step count. Then
$$
             B+1\le t\le B+k,\qquad q\le B+1 .
$$

Every edge charged at step $i$ has all its tips in $H$ in $\bigcup_{j\le i}Z_j$, and some in $Z_i$. Its ends survive that step. Therefore no edge can be charged twice. In fact $F_*=\bigcup_i F_i$ is **triangle-free**. In a purported triangle take an earliest charged edge. The third vertex survives that step as an endpoint of another edge charged then or later. It would still support the earliest edge, impossible.

Consequently
$$
      e\ge |F_*|=\sum_i |F_i|\ge\lambda t\ge s(B+1)/k.           \tag{2}
$$
Taking $k$ equal to the optimal supported count when below $s$ proves (1). Furthermore $F_j$ has its ends in a set independent for $\bigcup_{i<j} F_i$. If an earlier edge had both ends there, it would be a surviving bare edge in $T_j$. This is a constraint on the ordering, even for pairs with multiple original supports.

**A static strengthening.** For any $D\subseteq V(H)$ let $E_D$ consist of edges in $E$ all of whose tips in $H$ lie in $D$. Do not discard edges merely because their ends belong to $D$, since an endpoint might be deleted later. For some $D$ with $B+1\le |D|\le B+k$, the graph $E_D$ must contain a triangle-free subgraph with at least $\lceil s|D|/k\rceil$ edges. For any $J\subseteq P$ at most $(B+1)|J|$ of those edges need rely on $J$, since each step uses distinct labels. More precisely at least
$$
                \sum_i (|F_i|-|J|)_+
$$
of the same edges have a label outside $J$. All these tests use the same $D$ and the same ordered family. For a cheap screen one may bound $|F_*|$ by the lesser of $|E_D|$ and the square of the number of incident vertices divided by four, by Mantel's inequality.

**Robustness at the first step.** Put $a=\lceil s/k\rceil$. Form a family on $V(H)$ of sets consisting of a tip and the ends of $a$ disjoint edges it supports with distinct labels. Require the ends together to occur in an intrinsic $L$-selection of $H$. The family has transversal number at least $B+1$. Apply section 2 after any proposed deletion of size at most $B$ and take any one of the forced tips. This gives at least $\lceil(B+1)/(2a+1)\rceil$ vertex-disjoint such sets by maximal packing. The centres are nonadjacent to the corresponding labels by four-clique exclusion. Different sets may use different selections.

## 4. A common certificate without enumerating selections

The following stronger sufficient test is polynomial for rational $\lambda\ge1$. It gives a single residual graph in which **every** intrinsic selection and every matching of contacts can keep at least a $1/\lambda$ fraction with distinct tips.

Initially use the same $E$. For $D\subseteq V(H)$ maximize
$$
                       |E_D|-\lambda |D| .
$$
This is a minimum cut. Use one node of profit one per edge and one node of cost $\lambda$ per possible tip, with implications from an edge to every one of its tips in $H$. Put profit arcs from the source and cost arcs to the sink. Give implications capacity greater than the total profit. A minimum cut selects precisely the edges supported entirely by the chosen tips, up to irrelevant zero-cost choices.

If a maximizing $D$ has $|D|\le B$, work in $H-D$. For every further set $Z$ of surviving tips, at most $\lambda|Z|$ surviving supported edges of $E$ have all remaining tips in $Z$, by comparison with $D\cup Z$. Thus in any selection and any group of $g$ disjoint contacts the tip graph has matching size at least $\lceil g/\lambda\rceil$. Indeed for a minimum cover paying $c$ contacts and $b-c$ tips or dummies, $g-c\le\lambda(b-c)$. With $\lambda=1$ one may even preassign distinct tips to all surviving supported edges of $E$ by Hall. The assigned tip of a selected edge is automatically outside the selection. This statement does not require that every such edge occurs in a selection.

### What the minimum cut optimizes exactly

Call $f(D)=|E_D|-\lambda |D|$. Each indicator that a tip set is contained in $D$ is supermodular, so $f$ is too. Maximizers are closed under intersection and union. Denote the least one by $D_0$. Resolve ties by scaling rational capacities to integers, multiplying by more than the number of tip vertices and adding one to each tip cost.

First allow deletion of tips only in their role as supports, keeping all endpoints. Require the remaining supported edges to satisfy the common capacity bound for every $Z$. This is equivalent to $f(D\cup Z)\le f(D)$ for every $Z$. Every feasible $D$ contains $D_0$, since
$$
 f(D\cap D_0)\ge f(D)+f(D_0)-f(D\cup D_0)\ge f(D_0).
$$
Thus $D_0$ is the unique least feasible deletion. At $\lambda=1$ this solves the common injection problem exactly. For larger rational $\lambda$ the condition is the fractional assignment criterion with unit demand per edge and tip capacity $\lambda$, by the same network cut with the residual tip lists. In particular the criterion is exact for physical deletion **restricted to tips** when no possible tip is an endpoint of a target edge. When endpoint deletions are also allowed this restriction matters even in that separated case.

For arbitrary physical deletion $D$ satisfying the residual common capacity condition, at least
$$
                        f(D_0)-f(D\cap D_0)
$$
edges in $E_{D_0}-E_D$ must meet $D$ at an endpoint. Indeed all the others have nonempty surviving tip sets contained in $D_0-D$, so at most $\lambda |D_0-D|$ of them survive. This charge is positive whenever $D$ misses any point of $D_0$. Conversely, for a candidate $D\subseteq D_0$ it suffices to check the common capacity condition on the surviving edges of $E_{D_0}$ alone. All edges outside that family can use the assignment outside $D_0$ unchanged. An oversized cut alone does not certify the ordered obstruction.

## 5. Localizing the ordered obstruction by repeated cuts

At the failure threshold $\lambda=s/k$ use the **greatest** maximizer instead, obtained by favouring larger tip sets in ties. This choice matters because equality in the ratio is enough to expose a matching. The following pruning procedure is polynomial.

Start with all possible tips as $R$. Keep only $E_R$, still using each edge's entire original tip list in $H$. Compute the greatest maximizing subset $Q$ of $R$ for $f$ on this instance. In $E_Q$ test each $z\in Q$ on the edges having tip $z$. Require both of the following.

* A matching of at least $\lceil\lambda\rceil$ such edges exists.
* These edges as a family have at least $\lceil\lambda\rceil$ distinct possible labels in $P$.

Use the survivors as the next $R$ until stable, calling the result $R_*$.

**Claim.** Every charged tip of section 3 belongs to $R_*$. To prove one round preserves them, suppose $D_*\subseteq R$ and process the steps in their original order. Assume all earlier tips belong to $Q$. If $U=Z_i-Q$ is nonempty then at least $\lambda |U|$ edges of $F_i$ have a surviving tip in $U$ by section 2. Each such edge belongs to $E_{Q\cup U}-E_Q$, since all original tips were deleted by this step. Thus $f(Q\cup U)\ge f(Q)$, contradicting greatest maximality. This proves $D_*\subseteq Q$. The two tests hold by the distinct labelled edges at each charged tip. Induction over rounds proves the claim.

Consequently $|R_*|\ge B+1$ and $E_{R_*}$ contains the whole ordered obstruction if the supported optimum is at most $k$. If either test fails, some one selection serves at least $k+1$ labels with tips. The pruning keeps the original tip lists. Simply erasing rejected tips from those lists would change the test.

## 6. Scope

For $n$ disjoint edges, give each its own independent label adjacent to its ends and give all edges one more shared tip $z$ with a private leaf. There are no other contacts. The rank is $2n+1$, since at most two points of each labelled triangle and at most one of the bare pair at $z$ may be selected. All edge ends with the leaf attain this after deleting the labels. One group before reserving tips serves all $n$ labels and one group with tips serves just one. Deleting $z$ costs one and loses exactly $n$ selected points. This realizes the local ratio $n$ and illustrates why reoptimisation at Ramsey order matters. It is below that order.

A star of exterior edges instead, all with one common tip and one common label, defeats the global injective preassignment when the tip must stay. Yet a matching of contacts uses at most one of the edges. This separates the common certificate from the actual matching test.

[Checks](tip_charges.py) test the local ratio, physical tip exhaustion, the cut and ordered charges. The unresolved case is a dense supply of supported pairs satisfying the simultaneous conditions of section 3. No universal descent follows from the count alone.
