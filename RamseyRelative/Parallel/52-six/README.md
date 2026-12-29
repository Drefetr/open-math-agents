# Six crossing constraints and three signing deletions

**Full comparison holds, including disjoint supports.** In fact it suffices that deleting at most three vertices permits a good signing. The roots need not be independent and no clause hypothesis is needed for this stronger statement. The new step is [a construction from two copies of one triangle-free graph](TwoCopies.md). It pays the entire order from just one signed side of the cost-three block after one deletion.

## 1. Statement and conventions

Let $G$ be a finite simple $K_4$-free graph. Call an edge bare if in no triangle, marked otherwise. A safe set avoids bare edges and triangles. Write $S(G)$ for its maximum size and $M(q)$ for the maximum triangle-free order at independence at most $q$. A comparison at cap $C$ means $|G|\le M(C)$, equivalently a triangle-free graph of order $|G|$ and independence at most $C$ by restriction and relabelling.

Assume $S(G)\le C$ and that for every integer $0\le q<C$ and every $K_4$-free graph $J$ with $S(J)\le q$ we have $|J|\le M(q)$. Partition $V(G)=U\sqcup V\sqcup D$ with $|D|=s$. Within $U,V$ use the **ambient** prohibitions of $G$. Suppose their maximum safe sizes are respectively $a,b\ge2$, with $a+b=C+1$ and $s\le\min(a,b)-2$. A top is a set attaining the respective maximum.

Suppose six listed bare pairs or triangles in $U\cup V$, each meeting both blocks, witness every pair of tops. That is, for every $U$ top and every $V$ top their union contains some listed constraint. Other constraints are allowed. A part of an index in a block is its intersection with that block. A trace records the indices whose **whole** parts are included.

A good signing assigns each marked edge one of two signs so that every triangle uses both. A side keeps bare edges and one sign. On restrictions one may freeze ambient marks or recompute them. The surviving triangles are the same, and a newly bare edge can be signed arbitrarily in the frozen version. Both sides of either convention are triangle-free and their independent sets are ambient-safe. Intrinsic safety on an induced subgraph implies ambient safety since any selected old edge still has a triangle witness. We use no converse.

**Theorem.** Under the hypotheses above, if comparison fails, then in **each** block deleting any set of at most one vertex leaves a graph admitting no good signing. Thus a deletion set permitting a signing of the remaining host must contain at least two points in each block. In particular comparison holds under all the three-root hypotheses of the question.

## 2. Reduction to the two orders

Here are the details of the reduction from [48, Six §1](../48-synthesis/Six.md), to specify precisely where induction is used. The small-cap signing lemma of [39, Interface §2](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Interface.md) gives $C\ge8$ in a failure. Use the proved [merge of 39 as checked in 48](../48-synthesis/Gap.md)
$$
 M(p+q+j)\ge M(p)+M(q)+p+1+4j
 \quad(1\le p\le q,\ q\ge3,\ j\ge0).
$$
In every use here the larger input rank is at least three. No stronger consecutive gap is assumed.

Write $u=|U|,v=|V|,\ell=\min(a,b)$. Let $t_U,t_V$ be the minimum numbers of vertices hitting all tops on their respective sides and $h_U,h_V$ the hitting numbers on trace indices. One vertex per hitting index suffices, so $t_U\le h_U$ and $t_V\le h_V$. The trace families cross-intersect. Any $h_U-1$ indices are avoided by some $U$ trace, which hits every $V$ trace. Thus $h_U+h_V\le7$.

By smaller-cap comparison on induced hosts,
$$
 u\le M(a),\quad v\le M(b),\qquad
 c_U=u-M(a-1)\le t_U,\quad c_V=v-M(b-1)\le t_V.
$$
The last two bounds delete a transversal first. A failure and the merge on $a-1,b-1$ with $j=1$ imply
$$
 \ell+4<s+c_U+c_V\le \ell-2+t_U+t_V\le \ell-2+h_U+h_V\le \ell+5 .
$$
Hence $s=\ell-2$ and $c,t,h$ agree block by block with sum seven. The merge at $a-1,b$ would pay if $c_U\le2$, and likewise for $V$. Name the cost-three block $U$, the cost-four block $V$. If $a>b$, the merge on $a-1,b$ pays $b+1=s+3$, so $a\le b$.

Every $U$ top uses at least four indices and every $V$ top at least three. Avoiding arbitrary sets of two or three indices, respectively, realizes **every** minimum trace. Every three indices hit the $U$ traces and every four hit the $V$ traces. Two parts sharing a vertex on one side would save a vertex on a hitting set including both, so the constraints are disjoint.

Fix one representative of each of the six parts in each block, arbitrarily. Each triple on either side is simultaneously ambient-safe. Hence the representative graphs are triangle-free and any edges on them are ambient-marked. The six on $U$ contain an independent triple. Either a vertex has three neighbours or one has three non-neighbours besides itself, two of which are nonadjacent.

A useful attachment is a fresh vertex with an independent neighbourhood in the **whole induced block** meeting all its tops. Its edges are bare and the old intrinsic markings stay fixed. This preserves the rank bound, and two such vertices with disjoint rows can be joined by a bare edge without any near-maximum test. The triple on $U$ meets every top, giving $u+1\le M(a)$ by smaller-cap comparison. If $a<b$, merging at $a,b-1$ now pays since $1+(a+1)=s+4$.

Consequently, with $m=M(a-1)$, failure requires
$$
 a=b,\qquad C=2a-1,\qquad u=m+3,\qquad v=m+4=M(a),
 \qquad |G|=2m+a+5.                                         \tag{1}
$$
Indeed $M(a)>v$ would pay by the merge at $a-1,a$. Two attachment tests follow immediately.

* The six representatives on $U$ cannot split into two host-independent triples, since both rows meet every top and $u+2>M(a)$.
* The six representatives on $V$ cannot contain a host-independent four-set, since that row meets every top and $v+1>M(a)$.

These tests hold for every choice of representatives. The representative edges in these tests are host edges, irrespective of sign.

## 3. One deletion in the cost-three block

Assume $U-x$ admits a signing, with $x$ arbitrary in $U$. Its sides have order $m+2$ and independence at most $a$. **For each side separately**, removal of any further point leaves order $m+1$ and forces an independent $a$-set. Its ambient trace uses at least four original whole parts.

**Deletion outside the parts.** On either side, the six representatives induce a star with possible isolates, allowing the empty graph. Indeed two disjoint edges would survive deleting a representative outside their endpoints. Among the five remaining representatives at most three could then be selected. Pairwise intersecting edges in a triangle-free graph share a centre.

If each sign has at most one edge there, the host has at most two, since the signs together cover every surviving edge. The six then split into two independent triples. For two disjoint edges split the endpoints of each and distribute the isolates. For adjacent edges put the centre opposite the two leaves and fill with isolates. Fewer edges are immediate. This contradicts the first attachment test.

Choose **one** side $H$ whose star has at least two edges. Discard its centre from the distinguished list, keeping it in the graph. Name the other five representatives $\ell_1,\ldots,\ell_5$, with $1,3$ two neighbours of the centre. They are independent in $H$. Every independent $a$-set of $H$ uses at least four of these five, except possibly for the exact trace $245$. Indeed selecting the centre excludes $1,3$ and requires all three remaining labels. This is why a star of degree two requires special care.

**Deletion inside a part.** Use representatives of the other five parts. On either side, removing any one of these representatives forces the other four whole parts in an independent $a$-set. Every pair of representatives can survive together, so the five are independent on both signs. Choose either side $H$. Every independent $a$-set uses at least four of the five. A surviving fragment of the damaged part cannot count as a whole part.

**Merge.** In either case $H-\ell_5$ has order $m+1$, forcing an independent $a$-set containing $1234$. Its other $a-4$ points supply the matching anchors of [TwoCopies §1](TwoCopies.md). Applying that lemma to this single $H$ gives
$$
              M(2a-1)\ \ge\ 2|H|+a+1=2(m+2)+a+1=|G|.
$$
This is the required contradiction. The comparison can replace every edge and label of the other block and the separator. Neither an independent set nor a neighbourhood is inherited from a smaller-cap order comparison.

## 4. The cost-four block and varying the deletions

For completeness we give the one-deletion argument of [48, Six §3](../48-synthesis/Six.md) and the corresponding two-deletion tests. For $V-x$ signed, each side has order $m+3$. Remove any further two points. The remaining order forces an independent $a$-set using at least three original whole parts.

* If $x$ damages a part, removing representatives in two other parts forces all three remaining whole parts. Both signs thus give independence of the five undamaged representatives, contradicting the second attachment test.
* Otherwise two disjoint representative edges of one sign would fail the test on their four endpoints by removing the other two representatives. Each sign is again a star or empty. Removing at most two centres leaves four host-independent representatives, another contradiction.

A signing before any deletion would restrict to one after deletion. This and §3 prove the theorem. In particular a full signing after three deletions would induce signings on both remaining blocks, and one block would have lost at most one point.

Here is more information on **two** deletions from $V$, useful for following the supports before applying §3. Fix any such deletion pair permitting a signing. Write $J$ for the indices of undamaged parts. For each sign $i$ record a loop at an index if its part contains a side edge, and a pair if a side edge runs between those two parts. Denote this family of singleton and two-element conflicts by $F_i$. For every $j\in J$,
$$
 \text{some triple in }J\setminus\{j\}\text{ contains no member of }F_i.       \tag{2}
$$
Indeed deleting one representative of $j$ from this side of order $m+2$ forces an independent $a$-set. This proves (2) for the full parts, even when those parts have two vertices.

* For $|J|=4$ both conflict families must be empty. This would give an independent four-set in the host. Thus the deletions cannot damage distinct parts.
* For $|J|=5$ all conflicts of each sign have a common index if nonempty. Two disjoint conflicts fit inside four indices and preclude an allowed triple there. Pairwise intersecting conflicts either have a common index or include the three edges of a triangle, also impossible on any four including that triangle. The two families together require two distinct covering indices, since one would leave four host-independent representatives.
* For $|J|=6$ each sign must pass (2) on every five indices. For example, a loop forces all other conflicts avoiding that index to have a common index if any exist, by the preceding four-index argument on the other five. This test concerns whole parts and can see obstructions invisible on single representatives.

One further host test is independent of the signing. No representative on $V$ can be isolated among the six. Otherwise the other five have independence at most two by the second attachment test. Add a point adjacent to all six in $G[V]$. Its link is triangle-free and no old ambient bare edge is promoted, since every edge within the six was ambient-marked. Hence old points selected in an intrinsically safe set are ambient-safe. A top containing the isolated representative hits a new bare edge if the point is included. A top avoiding it contains at least three of the other five and so makes a triangle with the point. This contradicts $v=M(a)$ by induction.

## 5. Removable formulas and the common signing

Take three mutually nonadjacent roots and one fixed good signing off them. At each root use the full formula with the clause forbidding both spokes of sign $i$ for every sign-$i$ rim. Suppose the formula is inconsistent and satisfiable on removing any single clause. Let $P_r$ consist of the root and all its clause endpoints.

For **any** choices $x_r\in P_r$, delete their union. Keep the old signing on surviving old edges. At every surviving root at least one clause has gone, so the remaining clauses admit a solution. These solutions can be combined since no triangle contains two roots. This works with frozen marks, including signs on edges that lose their last triangle. Recomputing marks instead just drops such signs.

To see how the choices interact, temporarily use only the old lower bounds of one deletion on $U$ and two on $V$. The first follows already from the two-triple test. In a signing of all of $U$, deleting representatives in any two parts on either side would force all four remaining parts together by order $m+1$. Thus all six representatives would be independent on both signs. The second bound is §4.

These bounds require distinct choices every time, so the supports are disjoint. Choosing the roots and then varying one choice at a time forces one entire $P_r$ into $U$ and both others into $V$. Neither support in $V$ can offer a part distinct from a part offered by the other, by the $|J|=4$ case of (2). For each fixed choice in $V$, (2) applies in **both** orientations. On all old labels surviving two different choices the frozen side edges coincide for each orientation. In particular the conflicts witnessed only by these old labels are shared and must pass the respective tests. Restored spokes can vary. The triples witnessing (2) may be different even for the two signs of one signing.

When all supports avoid the parts this gives the six-index tests on $V$ and the star case of §3 on $U$. A choice damaging a part of $U$ gives the five independent representatives there. Either way the comparison uses a single fixed choice, so no compatibility of independent sets across choices has been assumed.

**General formulas.** The theorem works even if one simply deletes the three roots, without ever restoring them. Minimal inconsistency is only needed here to justify varying the deletion choices as above.

**Balanced ten-clause formulas.** All four types of [44, Links §§1–2](https://github.com/Drefetr/open-math-agents/blob/83df292fb125e48f99f0a7de09a2853d9714146d/RamseyRelative/Parallel/44-links/Links.md) are covered, including any disjoint placement of the two pentagons, four paths, short matching or long matching types. There is no condition on a chosen pair extension, an adaptive walk, an edit budget or the bare neighbourhoods of the roots.

## 6. Hand-off and verification

**For synthesis.** Replace the lower bound of three signing deletions in 48, Six by **four**, at least two in each block. In particular the disjoint-support case there is closed. The reusable input to the new merge is precisely the five distinguished vertices and the anchor set of [TwoCopies](TwoCopies.md). This also yields the comparison from any triangle-free graph of order $m+2$ at cap $a$ satisfying that five-vertex trace condition under (1), regardless of its source.

**First open implication.** With no bound on signing deletions, can one still exclude (1) when neither block admits a signing after one deletion? The next case at total distance four has two deletions in each block. The signed remainder of $U$ then has order $m+1$. It supplies neither the extra point per copy in §3 nor the same order test after deleting another representative. No general six-constraint comparison without additional hypotheses, or unrestricted Erdős 151 result, is claimed here.

**Provenance.** Refreshed *research/rr-48-synthesis* at
[ef91ca1297a9101534ebece183f110f9645d2282](https://github.com/Drefetr/open-math-agents/commit/ef91ca1297a9101534ebece183f110f9645d2282), identical to the supplied reference. Started an isolated checkout on *research/rr-52-six*, absent on the fork at initial inspection. Read 48's README, Six, Bridge §§1–2 and 5, and Gap at this base. Historical inputs were read separately at [39](https://github.com/Drefetr/open-math-agents/tree/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator) (README §§1–3, Balanced, Interface §§1–3), [44](https://github.com/Drefetr/open-math-agents/tree/83df292fb125e48f99f0a7de09a2853d9714146d/RamseyRelative/Parallel/44-links) (Links §§1–2) and [37](https://github.com/Drefetr/open-math-agents/tree/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent) (Incidence §4). No marked-edge minimization or peeling hypothesis is used.

**Status.** The theorem and construction are paper proofs. No new kernel-checked result is claimed. The earlier local Lean result in 48 does not formalise the merge here.

**Finite controls.** [check.py](check.py) uses no solver or external data. It checks all $2^{15}$ subsets of the explicitly specified local graph and derives the exact maximum for every one of the $32^2$ availability pairs. A second calculation considers all three choices for the special sites (neither, $e$ alone, $f$ alone), takes every eligible $d_i$, and maximizes the remaining count on one shore or in one omitted rectangle. It compares the entire table and tests (3) of TwoCopies. [Replay.txt](Replay.txt) gives all values, one digit per column. Row and column masks run from 0 to 31 with index 1 least significant. There are 856 independent subsets before availability restrictions, and 194 pairs attain the bound.

For an example at $a=5$ start with five independent labels, two more vertices each seeing $1,3,x$, and $x$ also seeing $5$. The three maximum traces are $12345,245,1234$. Use $T=\{x\}$. Direct subset counts check triangle-freeness and independence five on eight vertices and nine on the 22-vertex output, including a maximum using the new matching vertex. The example tests the construction lemma only.

From the repository root run the following with Bash, GNU timeout and standard-library Python 3 (tested on 3.12.16). Limits are 30 CPU seconds, 60 wall seconds and 256 MiB virtual memory. A timeout, exception or transcript difference leaves the control unverified.

~~~bash
set -euo pipefail
d=RamseyRelative/Parallel/52-six
(
  ulimit -t 30
  ulimit -v 262144
  timeout 60 python3 -B "$d/check.py"
) | diff -u "$d/Replay.txt" -
~~~
