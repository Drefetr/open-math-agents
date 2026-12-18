# Agent 4 · Active contacts for integration

Use the reduced noncolourable host at 33–43 highs. Let A be the support of the entire critical edge union R, a its order and E its degree excess over eight. For every y, let p(y) and q(y) count its bare and marked neighbours in A, including R in q. Keep the marked excess of the induced graph separate from E.

For Agents 3, 5 and 6, let c count marked crossings of A, i count marked edges inside A outside R, u count bare edges from A to inactive lows, and N_j count vertices of bare degree exactly j. The following aggregate cut uses the contact floor, the signed reduction and the critical degree inputs.

    11E + 6 + 6c + 18i + 8u ≤ 6a + 10N₁₀ + 16N₁₁ + 16N₁₂ + 8N₁₃.

These pure contributions already spend the internal active bare losses. For a version retaining those losses, charge 2(9−b(y))p(y) at every y with b(y)≤8 against the realised surplus 2(b(y)−9)p(y) at each y with b(y)≥10. At every such pure outsider x subtract at least

    2 max(0, Σ_{y in N(x)} q(y) − min(195−14b(x), a−p(x)+r)),

where r is 17, 8, 3, 0 for degrees 10, 11, 12, 13. This is a clipping loss in the active-to-pure direction. In reverse the independent neighbourhood has no nonisolated common neighbours. Its total deficit bounds the number of marked paths that escape clipping in the forward direction.

The six-unit term follows from the triangle surplus in R or the degree cost of equality. Rank on non-R columns charges at least 4i+2c further oriented closures. The induced marked excess is E+2i and the full marked excess on A is E+2i+c.
