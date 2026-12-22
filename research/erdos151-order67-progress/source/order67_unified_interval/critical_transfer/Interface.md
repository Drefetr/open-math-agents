# Agent 1 · Results for recurrence and integration

**Round two, 33 ≤ H ≤ 43.** Under the same host hypotheses and the transferred order-24 inputs, [RoundTwo.md](RoundTwo.md) excludes every embedded minimal witness of order 24. Set **m=25**. The order-24 calculation uses Q alone after importing the host bounds. It covers a=24 and a>24. The two replays exhaust all states, including a separate run without the prescribed path lemmas. This leaves **33–42** within the requested noncolourable interval.

**Agent 2.** Use any 43−H original lows for deletion. The exterior of a q-vertex core admits a common good colouring together with any t of its vertices for t ≤ H+q−43. This includes fourteen at q=25 throughout the interval. At H=42, all critical supports consist of all 25 lows. They can have different edge sets.

**Agent 6.** Drop all a=24 states, all H=43 states and every witness size 24 in larger unions. The induced marked graph can have additional edges. Rerun the witness and deletion bounds with floor 25. The proof does not change the colourable branch or assert a result for arbitrary abstract critical graphs.

## Earlier transfer, retained for its wider range of H

Assume a K₄-free host G of order 67 without a safe fourteen-set. All edge labels and high counts refer to G. Use the project's critical minimum degree eight and order at least 22, with the earlier proof and finite-search inputs listed in README.md.

**Transfer theorem.** If H ≥ 24, every edge-minimal noncolourable subgraph of the marked graph has support of size at least 24. In particular this holds simultaneously at H = 33,…,43. The lower bound is conditional on the same computer-assisted inputs as the two historical exclusions. This is a result for an embedded core. It does not prescribe the number of highs in an arbitrary abstract Ramsey graph.

**Agent 2.** Every noncolourable inherited restriction uses at least 24 original lows. Set m = 24 at every deletion stage. Deleting any 44−H lows suffices at 33 ≤ H ≤ 43. For a core of order q the exterior has 67−H−q lows, possibly active elsewhere. It and any t additional core vertices admit a common good colouring whenever t ≤ H+q−44. In particular at q = 24 one can always add 13. No simultaneous compatibility between separately chosen colourings is assumed.

**Agent 6.** The input chain is Critical → order67_exclude46 → the fixed-order portions of order67_exclude45_overlap and order67_exchange45 → the fixed-order portions of order67_exclude44. The prior audit is also preserved in order67_three/prev/prev/base/Transfer23.md in the publication snapshot. This theorem confirms that audit. No exclusion at order 24 is implied by the arithmetic 24 ≤ q ≤ 67−H.
