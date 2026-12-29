# What unbounded edit cost rules out

Fix $h>0$. The checked conclusion [76](https://github.com/Drefetr/open-math-agents/blob/a21a487c56bf9e6e51dea5f64d61adc76ed36759/RamseyRelative/Parallel/76-assembly/Assembly76.lean) is
$$
 \exists r>h\;\exists m_0\;\forall m\ge m_0,\quad
       \texttt{Walk.Achieved}(h,r,m).
$$
The earlier [58](https://github.com/Drefetr/open-math-agents/blob/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit/HostPrice.lean) theorem `Walk.unbounded_host` still has a premise. The new proof supplies it. The following distinctions matter.

* The **same** finite $K_4$-free host has exact safe cap $C=rm$, is unsignable, has three independent roots with full minimal ten-clause links and admits a signing off the roots. A run exists in [58's model](https://github.com/Drefetr/open-math-agents/blob/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit/RootWalk.lean). Every complete run deletes those three roots and has two failed probes. The ambient marking stays frozen. This audit does not identify that model with the general development's recursion.
* Before any terminal signing or sign is chosen there is a common adjacent two-site extension at cap $C$, costing zero old edits. On **each** side $H$, every triangle-free graph $J$ on the old labels plus three vertices at independence cap $C$ satisfies $|E(H)\triangle E(J[\mathrm{old}])|>h$. The metric counts final unordered old pairs. All new rows and edges are free, even if the initial pair is discarded.
* Exactly $r$ star erasures give one successful three-site construction. Thus the minimum is in $[h+1,r]$. The stronger exact-price and every-minimum-deletion statements in [60](../60-synthesis/Price.md) remain separate paper results. The star gives full-order comparison for these hosts. They cannot witness a failure of the unrestricted bridge.

## 1. A prescribed signing can survive at arbitrary price

**New Lean theorem.** [PatternHost77.lean](PatternHost77.lean), `Price58.R6.patterned_hosts`, chooses $r>h$ **before** the pattern. Let $J$ be any finite $K_4$-free graph with a prescribed good signing $c$. From some $m_0$ depending on this input, for every $m\ge m_0$ there is a host satisfying the complete `Target` above and an induced placement of $J$ on old labels with the following properties.

1. Every placed edge is ambient marked.
2. Every terminal signing induces $c$ on all placed edges or its simultaneous inversion. Both choices extend on that same host. Consequently the two side restrictions are exactly the two colour classes up to swapping.
3. The placement is chosen before the signing. The conclusion concerns the host and its terminal sides, with no restriction on the eventually edited graph.

**Proof structure.** [71](https://github.com/Drefetr/open-math-agents/blob/dea2121b639888f30cbae02ed45b818fbb115cef/RamseyRelative/Parallel/71-negative/Pattern71.lean) forces the signed pattern relative to a separated reference edge. For a given placed edge use the entire forcing graph as one sender. The level separation and the reference reading rule give the hypotheses of the centre lemma of 58. Thus every placed edge belongs to a triangle, including edges bare in $J$ itself. This is `Pattern71.common`.

`Plant77.kit` takes the disjoint union of the forcing graph and the signal core on old labels, with no new contacts to the roots. The root rims are unchanged. `mapSenders` extends the individual sender subgraphs by isolates. The new component may itself have marks, so one cannot simply declare the whole added graph to be bare. The proof verifies the new core data before applying the private selector and outer construction.

`Plant77.attach` works for any signable $K_4$-free added graph and every ranked finite design at positive budget. It realizes the full target and extends **every** signing of the added graph. Finally choose one design from 58 before choosing $J$ and apply the construction to 71's extension. Restriction and extension prove the two directions of the signing claim. See [Audit77.lean](Audit77.lean).

## 2. Allowing common edges on the two sides

**Paper extension.** For graphs $A,B$ on a common finite set the following conditions characterize simultaneous induced occurrence up to swapping in hosts of arbitrarily high price, uniformly over terminal signings.

1. Both graphs are triangle-free.
2. $P=A\cup B$ is $K_4$-free.
3. No edge in $A\cap B$ belongs to a triangle of $P$.

Necessity follows from the side definition. The union induces the old host graph and shared edges are ambient bare.

For sufficiency prescribe one colour on $A\setminus B$ and the other on $B\setminus A$. Every triangle of $P$ uses only exclusive edges and both colours. Place a fresh reference edge disjoint from $P$. For each **exclusive** edge attach one signable $K_4$-free sender to the reference with the specified equality or inequality, using the [distance-four case of 71](https://github.com/Drefetr/open-math-agents/blob/dea2121b639888f30cbae02ed45b818fbb115cef/RamseyRelative/Parallel/71-negative/Separated.md). Identify just its two signals with the specified edge and reference. Interiors are private.

The copy is induced on its own vertices since there are no cross edges between its signals. A clique containing a private vertex lies in its sender. A triangle with no private vertex was already in $P$. Thus the graph is $K_4$-free, and either consistent orientation extends independently over the copies. Each exclusive edge has a triangle witness in its sender, since flipping a signal in no triangle would contradict forcing. Each shared edge remains bare since no sender contacts both its ends and it lies in no old triangle.

Apply `Plant77.attach` using this added graph. In its explicit construction it is disjoint from the original core. No new triangle touches the added component from outside the enlarged core, since `OuterFrame.only` confines all marked endpoints there and `OuterFrame.induced` preserves all core adjacencies. Thus the shared edges stay ambient bare. This last use of the construction is stronger than just reading the existential conclusion of `attach`.

For any fixed size bound $s$, take one disjoint union of representatives of **every ordered admissible pair** through size $s$, including both orders, before adding the one common reference. Under a global inversion the family is permuted. Therefore on the same expensive host every signing, with either ordering of its sides, exhibits every such pair somewhere. This rules out a uniform edit guarantee from the mere presence of any fixed finite induced pair. It says nothing about conditions involving the entire outside graph, extremality, or the cost of changing labels in an unrestricted comparison.
