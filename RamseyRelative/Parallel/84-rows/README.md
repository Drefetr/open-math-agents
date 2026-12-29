# 84 · Coupling the two shores

**The fourteen-vertex separator is excluded.** At a least failing cap, in order $M(C)+1$, any separator between two anticomplete unsignable shores has at least **15 vertices**, even with marked incidences at the separator. No optimization of the marked or bare edge count is needed. At fifteen with all incidences bare, **every ten labels force an odd cycle** in the conflict graph on the shore specified below.

The main input is stronger than the row test. Every unsignable domain of ambient safe rank at most eleven has order at most **51**. A checked triangle-free graph of order 52 has independence eleven. Thus the unrestricted $K_4$-free comparison holds through cap **11**. The graph theorems are paper results with selected Lean proofs and a separately checked finite lower bound.

## 1. Rank and comparison

A bare edge belongs to no triangle. A safe set contains no bare edge and no triangle. Let $S(G)$ be its maximum size. Use $\rho(D)$ for the same maximum restricted to $D$ with **ambient** markings. Call a maximizer a top. An unsignable domain means that its induced graph admits no signing of its edges splitting every triangle. Put $M(r)=R(3,r+1)-1$, $M(0)=0$, and $\Delta(r)=M(r)-M(r-1)$.

The proof in [Rank](Rank.md) counts contacts with an actual top $S$. Every outside point is blocked by $S$. If it has fewer than four contacts, counting a bare edge twice, the shortfall is paid by points of $S$ whose removal frees it. No point of $S$ pays more than two. At a witness vertex of degree eleven in the domain, take its whole neighbourhood as $S$. At smaller degree use the extension count of [61](https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md), retaining the degree loss on neighbouring vertices. The intrinsic excess of at least sixteen makes the sum impossible at order 52 or larger.

For the separator proof it suffices to use the following conservative deficit at budget $r$ for an unsignable domain. These are the bounds of [77, Bridge §1](../77-synthesis/Bridge.md) with the new one-unit deficit at eleven.
$$
 d(9)=6,\qquad d(10)=3,\qquad d(11)=1,\qquad d(r)=0\quad(r\ge12).
$$
Rank below nine is impossible. [Rank §5](Rank.md) gives the optional stronger values 10 and 6 at nine and ten. The deficit at eleven uses the [two independent checks](Checks.md) of the graph of Kolodyazhny. A signable graph already has a triangle-free comparison by keeping one sign and all bare edges. Thus any first failure has $C\ge12$.

## 2. Separator proof

Take a least failing cap $C$ and order $M(C)+1$, with $S(G)\le C$. This order can be reached by restriction since intrinsic safety implies ambient safety. Use smaller-cap comparison only for order. For every unsignable domain of rank at most $r<C$ we have
$$
                      |D|\le F(r):=M(r)-d(r).
$$
In particular the bound still holds for an enlarged domain containing the same witness, whenever the indicated rank bound survives.

Let $A,Z,B$ partition the host, with $A,B$ anticomplete and both unsignable. Write $t=|Z|$, $a=\rho(A)$, $b=\rho(B)$, $m=\min(a,b)$, $j=C-a-b\ge0$ and $e_A=M(a)-|A|$, $e_B=M(b)-|B|$. Both ranks are below $C$. By the two-block merge and the iterated four-point step of [77](../77-synthesis/README.md),
$$
             t\ge m+2+4j+e_A+e_B.                                  \tag{1}
$$
If $j=0$, at each $x\in Z$ at least one of $A+x,B+x$ retains its rank. Otherwise the two increases would unite through $x$ into a safe $(C+1)$-set. No mixed triangle is possible because $A,B$ are anticomplete. As (1) supplies a separator point, applying $F$ on the enlarged shore gives
$$
                      e_A+e_B\ge d(a)+d(b)+1.                      \tag{2}
$$
For $j>0$ just use $e_A+e_B\ge d(a)+d(b)$. Since $r+d(r)\ge12$, (1) gives $t\ge18$ for $j>0$ and $t\ge15$ for $j=0$. At $t=15$ we must have $j=0$, $m\in\{11,12\}$, $\max(a,b)\ge12$, equality in (2) and
$$
                         M(C)=M(a)+M(b)+m+1.
$$
Indeed $r+d(r)\ge13$ at nine and ten, and both ranks eleven would pay two deficits before enlargement.

**Direct application to the assigned case.** In the old fourteen-label equality, if $b=11$ then $B$ already contradicts the new deficit. If $a=11$, every $A+x$ has rank $a$ because $B+x$ exceeds $M(b)$ in order. Then $A+x$ contradicts the deficit. This covers both orientations without ordering the ranks.

## 3. The row tests and what survives at fifteen

[Rows](Rows.md) proves the complementary top test, independent enlargements of both hits including split rows, and simultaneous rank and matching constraints. In the assigned equality every family with an avoiding safe $(a-1)$-set has size at most **eight**, improving nine before the rank contradiction. The extra vertex in that argument is adjacent precisely to the tested labels on the $B$ side.

Here is the transfer to the new equality. Suppose $t=15$ and every incidence at $Z$ is bare. **Name the shores by deficit**, so that $|A|=F(a)-1$ and $|B|=F(b)$. This is possible by (2) with equality. Every bare-site installation on a shore in [Rows §§1–2](Rows.md) keeps its unsignable subgraph. Hence the proofs at the original budgets work verbatim with $F$ in place of $M$. In particular $Z$ is independent, the $A$-rows are pairwise intersecting independent hits, and no independent subset of $B$ hits its tops. Every pair of $B$-rows hits all those tops. For each fixed $x$ and each compatible extension of its $B$-row, there is one top missing the extension. It meets all fourteen other rows, and on the rows used in the extension it meets only exclusive endpoints towards $R_x$.

Write $P(Y)$ for the union of the $A$-rows on $Y$. If $P(Y)$ is covered by two independent hits, there is a safe $(a-1)$-set missing it. For **any** such avoiding set, add a centre adjacent precisely to $Y$ over $B\cup Y$ as in [Rows §3](Rows.md). The resulting cap is at most $b+1<C$, so
$$
             |Y|+1\le d(b)+\min\{\Delta(b+1),b-2\}.
$$
Here $|B|=M(b)-d(b)$, and the unsignable order bound at $b+1$ is $M(b)+b-2$ by [77, Bridge (1)](../77-synthesis/Bridge.md). Likewise $A+x$ has order $F(a)$ and rank $a$, so $\Delta(a)\le a-3+d(a)$. The equality merge shifted to $(a-1,b+1)$ gives $\Delta(b+1)\le\Delta(a)+1$. Therefore
$$
                  |Y|\le m-3+d(a)+d(b)=9.
$$
This applies to every bipartite induced family of the graph $L$ joining two labels when their $A$-rows jointly contain an edge. It also applies to any family whose rows can be divided pointwise between two independent hits. If $|Y|=9$, two independent subsets outside the union of its $B$-rows cannot jointly hit all $B$-tops, by the two-centre test of Rows §3. All these statements concern the same original rows.

## 4. Hand-off to 94

* Replace the budget-eleven deficit by one in [77, Bridge §§1–3](../77-synthesis/Bridge.md), **including after enlargement**. This also raises the required rank of a full-order unsignable block to at least twelve. For the component bound (4) there, the lower bounds on $w r+d(r)$ at weights $w=1,2,3$ are $12,23,33$ using just the conservative deficits. This gives **15, 52, 147** for two, four and eight components with the hypotheses of that bound. With Rank §5 the weight-three bound becomes 34 and the last number becomes 148.
* The first unresolved implication for the next bare cut is to force ten labels admitting a common avoiding $(a-1)$-set, or otherwise contradict the simultaneous constraints in [Rows §2](Rows.md). For rank twelve the contact sum here does not give a strict order deficit. No step forces a separator in a spanning unsignable component. The unrestricted comparison for arbitrary caps remains open.
* For a Lean continuation, prove the finite graph adapter for [`Graph.top_contacts`](Slots84.lean). Given a top $S$ and any disjoint $X$ in the same domain, prove the `Exchanges` fields by maximality, with $G.E$ the **ambient** adjacency. Then $4|X|\le2|S|+\sum_{x\in X}(|N(x)\cap S|+|N_{\rm bare}(x)\cap S|)$. Instantiate $S=N_D(v)$ at full degree. [`rank11_order`](Rank84.lean) takes the two degree cases and three aggregate witness identities as explicit hypotheses. [Checks](Checks.md) separates the checked results from the remaining adapters and gives the source pins and replay.

No assumption about diameter, criticality of bare edges, signing distance or a five-point consecutive gap enters the proof.
