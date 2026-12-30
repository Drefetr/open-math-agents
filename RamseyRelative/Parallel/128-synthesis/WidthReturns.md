# Treewidth, contact costs and simultaneous returns

**Result.** The active clause graph may depend on the exterior selection. A second graph, on variables and the selected exterior points themselves, gives a packing disjoint even on the triggering contacts. A comparison with any fixed base graph gives a separate alternative. Few disjoint contradictions force a matching of actual triangle contacts with distinct tips. Width alone cannot give that last conclusion.

We continue [adaptive returns](ForestReturns.md). Fix the common projection, delete $W$ consisting of $n$ matched pairs, and allow a further exterior deletion $Z$ with $2n+|Z|\le\Delta_b(C)$. Keep $m$ variables available for returns, $b\le m\le n$. All $2n$ points remain deleted. Put
$$
 L=C-b+1,\qquad q=m-b+1.
$$
In a first failure there must be a selection $R$ of size $L$ intrinsically safe in $G-(W\cup Z)$, by smaller-cap comparison and heredity. All conclusions below concern one such $R$. The same proofs apply to larger selections by restriction.

## 1. Two hitting numbers

Use the variable formula of [Forest returns, section 1](ForestReturns.md#1-deletion-size-and-return-count-are-separate). For clarity retain each way to activate each clause.

* A permanent predecessor implication uses two variables and no exterior point.
* An exterior binary clause uses two variables and one point of $R$ forming an original triangle with their indicated alternatives.
* A unit uses one variable and either one exterior point on a bare edge or two on an original triangle.

Discard tautologies. A clause with multiple sources can use any surviving one. Restrictions keep just the clauses with all variables and all triggering points retained.

A **variable core** is an inclusion-minimal unsatisfiable induced set of variables with $R$ fixed. Its hitting number is at least $q$, since otherwise at least $b$ variables can be used. The same bound holds for **labelled cores**, minimal unsatisfiable induced subsets of the disjoint union of the $m$ variables and $R$. Indeed if discarding $i$ variables and $j$ selected points makes the restriction satisfiable, we obtain a safe selection in the original graph of size
$$
               L-j+m-i=C+q-i-j.
$$
Thus $i+j\ge q$. This is a rank charge, not an additional graph deletion. The discarded exterior points may still support selected edges. Exterior safety is inherited in the original graph. This distinction permits the simultaneous charge even if discarded points are important elsewhere.

## 2. Width can depend on the surviving selection

Write $A_R$ for the ordinary graph of binary clauses on the variables. A variable core is connected in it. For labelled cores use a graph $D_R$ with the variables and $R$ as vertices. Connect the participants of each clause source by **any spanning tree**. In particular an exterior binary clause can use the path through its tip without an edge between the two variables. A labelled core is connected since its active clauses have all their participants inside it, and separated satisfiable parts could be combined.

For either graph take any tree decomposition of width $w$. Each vertex occurs in a connected nonempty subtree of bags and the ends of every graph edge share a bag. Hence the bags meeting a core form a connected subtree. A maximum disjoint packing of these subtrees has size at most the maximum number $\nu$ of disjoint cores. By the [subtree packing lemma](ForestReturns.md#2-the-packing-theorem) that many bags suffice to hit all subtrees. Their union hits the cores. Thus
$$
                q\le\tau\le(w+1)\nu,\qquad
                \nu\ge\left\lceil q/(w+1)\right\rceil.              \tag{1}
$$
For a forest use the sharper factor one directly on its vertices. All decompositions and routing choices may be made after seeing $R$. For $D_R$ the disjointness includes trigger points, but not the additional witnesses supporting edges of $R$.

If $p$ disjoint cores are guaranteed, at least
$[p-\lfloor(m-p)/h\rfloor]_+$ of them use at most $h$ variables, since each uses at least one and all use at most $m$ together. This applies to either graph.

## 3. Linear certificates independent of width

On $s$ variables an unsatisfiable 2-CNF has an unsatisfiable subformula of at most $2s$ clauses, with at most two units after minimizing. Thus its exterior trigger set can be chosen with at most
$$
                              2s+2                                  \tag{2}
$$
points. No bound on the number of possible sources of a clause is needed.

To prove this, take an inclusion-minimal unsatisfiable clause family. A binary clause gives the two usual implications and a unit gives the implication from its negation. There is a closed directed walk containing opposite literals. Otherwise collapse strongly connected components and declare each literal true if its component comes later than its opposite in a topological order. This respects every implication by its contrapositive. Conversely such a walk forces a contradiction.

Take a shortest such cyclic walk, counting the initial position once. If a literal occurs twice, its opposite is absent, since one of the two shorter closed segments would otherwise suffice. No literal occurs three times. Among the segments between consecutive occurrences at least one avoids both members of a fixed opposite pair on the walk, and deleting it preserves the contradiction. Thus each variable contributes at most two positions. The used implications alone certify failure, so minimality bounds the clause count by $2s$.

Three distinct units are impossible in the minimal family. Take satisfying assignments after dropping each of those three units separately. Their coordinatewise majority satisfies every clause, since falsifying a binary clause by majority would falsify it in at least one of the three assignments, and each omitted unit is true in the other two. This proves (2) by choosing one source per clause. For a labelled core every member must still occur, or minimality fails.

Consequently $p$ disjoint cores need at most $2m+2p$ trigger points together. Unlike that count, the number of additional support witnesses need not be linear. The proof never charges those extra witnesses as though they were implication edges.

## 4. How much width can contacts supply?

Take any base graph $A_0$ on the variables containing all permanent edges. It can also absorb any other interactions one wishes to allow at its width $w_0$. Let $E_*$ be the edges of $A_R$ outside the base. All have exterior triangle sources. For any vertex cover $K$ of $E_*$ add its vertices to every bag of a base decomposition. This covers $A_R$, giving
$$
        \operatorname{tw}(A_R)-w_0\le\tau(E_*)\le2\nu(E_*).         \tag{3}
$$
The second bound follows from the endpoints of a maximal matching. Thus width growth forces disjoint variable pairs, but their tips can coincide. If a single tip can activate at most $d$ disjoint extra pairs, a matching of size $l$ requires at least $\lceil l/d\rceil$ tips for $d>0$.

**A stronger charge when cores are scarce.** Form triples $(i,j,r)$ for every source of an extra edge, recording the two variables and the actual selected tip $r$. Denote their family by $\mathcal E$. Let $c=w_0+1$, improved to $c=1$ for a forest base, and $p_R$ be the maximum disjoint variable-core packing in the full formula. Then
$$
                   q\le\tau(\mathcal E)+c p_R.                    \tag{4}
$$
Indeed discard a cover of the triples, charging both variables and selected tips as in section 1. The remaining formula has graph inside $A_0$. Its variable cores each contain an original variable core since restoring the tips only adds clauses. Its packing number is therefore at most $p_R$. Hitting those residual cores costs at most $c p_R$. Together the two hits make the restriction satisfiable.

In particular if $l=q-cp_R>0$, the following conclusions hold simultaneously.

* At least $l$ distinct selected tips are necessary. For **every** assignment of each triple to either incident variable, the bipartite graph joining that variable to the tip has matching number at least $l$. Any cover of these assigned pairs covers the triples, so bipartite matching and cover duality applies.
* There are at least $\lceil l/3\rceil$ triples disjoint on both variables and tips, by taking a maximal disjoint family. The first matching alone does not guarantee disjointness of the unassigned ends.

The price is relative to the chosen base. Dense permanent clauses need not be supported by any exterior triangle. A single tip can increase ordinary width dramatically while contributing at most **one** to the first term of (4) if it accounts for every extra edge.

## 5. A joint deletion test with no bound on active width

Here is a constructive version of (4) that avoids guessing $p_R$. Choose a maximal disjoint packing of $j$ triples of $\mathcal E$, and temporarily discard their $2j$ variables and $j$ tips. All extra edges disappear. The remaining variable formula must have hitting number at least $q-3j$ by section 1. Consequently the **same** $R$ supplies the following record.

1. There are $j$ triangles on disjoint variable pairs with distinct exterior tips.
2. Outside those variables and tips there are
$$
                 p_j=\left\lceil [q-3j]_+/c\right\rceil
$$
   disjoint variable contradictions using only base edges and units, each with a certificate as in section 3. Their other exterior contacts may coincide with one another.

One can stop the packing as soon as $3j\ge q$ because then part 2 is empty. Hence $0\le j\le\min(\lfloor m/2\rfloor,\lceil q/3\rceil)$. If $p_j>m-2j$, that value of $j$ is impossible. The total number of trigger points is at most $t_j=j+2(m-2j)+2p_j$ when $p_j>0$, and just $j$ otherwise. This uses the actual sources of the triangle edges, even when the two alternatives are supported in multiple ways.

For a certificate that can be checked before choosing $R$, list the records above whose combined trigger set is intrinsically safe in $G-W$. Do not require maximality of the displayed triple packing or extension to a large selection. Include every support of the trigger set, with one actual exterior tip for each of its edges. A common deletion hitting all these supports at cost at most $\Delta_b-2n$ pays. Indeed a large survivor would realize one record with a surviving support. This argument covers arbitrary active widths. It may overcount records which cannot extend to a large selection.

A direct upper bound is obtained by repeatedly finding a record whose triggers remain intrinsically safe and deleting those triggers, recomputing witnesses after each step. The record source clauses remain frozen. If the sum of the chosen trigger counts fits the budget and no record remains, this constructs a paid deletion. Conversely, putting $t=\max_j t_j$ over the allowed counts, a first failure must supply at least $1+\lfloor(\Delta_b-2n)/t\rfloor$ successive records with disjoint trigger sets. Their supporting tips can overlap. If a uniform bound on one of the two widths in section 2 is available for all large survivors, the same procedure can instead use just the corresponding packs in (1) and (2).

**A second record with a smaller charge per tip.** If disjointness of both variable ends is unnecessary, fix any assignment of triples to incident variables as in section 4. A maximum bipartite matching of size $j$ supplies $j$ different tips and $j$ different assigned variables. A minimum cover of the same size, consisting of one endpoint per matched pair, eliminates all extra edges. After discarding those $j$ objects, the residual packing guarantee becomes $\lceil[q-j]_+/c\rceil$. If $j\ge q$, just retain $q$ matched pairs. Otherwise a record may guess which endpoint of each matched pair was charged. Require the base contradictions to avoid only those charged objects. The unassigned ends of triangles may repeat. This record costs at most $j+2m+2\lceil[q-j]_+/c\rceil$ trigger points, or just $q$ in the truncated case. The same joint support test works with this alternative family. No claim that the cheaper charge preserves full triple disjointness is needed.

## 6. One tip can buy arbitrary clause width

Start with the [same module and witnesses](ForestReturns.md#4-a-paid-family-with-no-tight-set-and-a-branch-requiring-both-losses) at $01$, with free points 2 and 7. For $2h$ indices, $h\ge1$, append paths
$$
                    7-a_i-d_i-v_i-u_i.
$$
Join 2 to every $v_i$. On the $v_i$ put a complete bipartite graph between two groups of $h$. There are no other new edges. The new triangles are exactly $2v_iv_j$ between groups, and the paths are bare. The graph stays $K_4$-free. Add all $a_i,v_i$ to $S$ and $d_i,u_i$ to $T$. The rank is $6+4h$ by the two disjoint bare pairs per path and the attaining selection. The witness survives edge erasure and the top survives opening the endpoints while avoiding their tips. The fixed old top forces $d_i$ via 7 and then $u_i$ via $d_i$, hence overlap is maximal. Match each $a_i$ to $d_i$ and $v_i$ to $u_i$.

Delete the $2h$ pairs $(v_i,u_i)$. Among their variables the permanent graph is edgeless. All fan triangles project via the free point 2 and the $d_i$ are outside the region. On the intrinsic exterior trace $R=\{2\}$, the active graph is $K_{h,h}$, while the labelled graph can be a star through 2. The ordinary treewidth is $h$. One shore plus one opposite point per bag gives the upper bound. Contracting $h-1$ disjoint matched edges gives a clique of size $h+1$ as a minor. Contraction preserves a width upper bound by merging the two overlapping bag subtrees, and the subtrees of a clique have a common bag by the subtree hitting lemma.

Thus even within the exchange construction no bound increasing with ordinary width alone can force many exterior tips. This trace is deliberately local. It is satisfiable and is not asserted to have size $L$. The family admits an affordable deletion, since all $u_i$ can always return and $\Delta_{2h}\ge4h$ by disjoint edges. It cannot be a first failure. The extra hypothesis of few cores **on a large surviving selection** is essential to the tip charge (4).

## 7. Scope and verification

The unresolved case is a permanent graph of high width, or simultaneous records in section 5 that resist all affordable common deletions. A large width on one arbitrarily chosen projection does not establish that resistance. The theorem applies for each choice, with no identification of the resulting exterior selections.

Run [width_returns.py](width_returns.py) with assertions enabled. The deterministic checks include 900 clause-minimal contradictions, 10,580 endpoint assignments from 300 abstract labelled systems, and the fan construction at $h=1,2,4$. The abstract systems test the combinatorial inequalities without assuming graphical realizations. The arbitrary-width results are paper proofs.
