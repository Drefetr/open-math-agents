# No induced excess 24 at 33 original highs

In the noncolourable case with 33 original highs, assume the inputs of
[Triple](../upper/Triple.md), [Order24](Order24.md), [No14](No14.md)
and [Universal](Universal.md). Then

    25 ≤ a ≤ 34,   16 ≤ E ≤ e ≤ 22.
    If e ≥ 20 then a ≥ 26 and D−e ≤ 7.

For the order and excess bounds combine the previous steps with the
following exclusions. [Order24](Order24.md) and [Order25](Order25.md)
leave 56 original triples at e=24, all with 26≤a≤32. The new argument
eliminates all 56. At e=20,22 it eliminates every remaining triple
with D−e≥8. Consequently every active deletion is terminal by No14.
In particular **every critical witness spans A**. This does not assert
uniqueness of its edge set.

## Four different starts

Use the high-completed original host of Triple, preserving H,a,E,e,D.
Write j for exterior marked degree and Q=(0,0,0,0,2,2,3,5). Put
k=a−24. Start the exterior selections on the 34−a inactive lows
and k highs with largest Q(j). These ten positions admit a proper
four-colouring. The three perfect matchings on the four colours
partition the edges into three selections meeting every triangle.
The first k highs therefore have zero surplus. Among the remaining
highs insert all those with j≤6 before those with j=7 as usual.

By [Lower32, Sections 2–4](../../../order67_lower33/Order67Lower32/Order67Lower32.md)
each surplus unit saved improves the triple row by 102. This is also
the reference for the 102 in Order25. Count initial edges at the later
endpoint in any ordering with inactive lows first. Later edges can only
increase a high's incidence penalties. The total missing earlier
incidences at highs is still the high-high edge count.

The sum of the largest k values equals the minimum over λ=0,2,3,5 of

    kλ + Σ_high max(Q(j)−λ,0).

Every expression majorizes the sum and equality holds at the kth
largest value. Thus at least one of these **four** deductions times
102 is exact. Test each as a separate alternative, including the zero
threshold. Never subtract such a deduction from the legacy score.

## Common restrictions

Use the raw refinement at pure thirteens from Order24, the bound
34−a on the number of inactive lows (exclude self), total degree
slack ≥1 by parity, and the ambient cap on twice the number of bare
AA edges from [Coverage](../../inactive_recurrence/Coverage.md).
The effective score row eff uses the minimum of [Universal.csv](Universal.csv)
over all boundaries for the original triple. The argument can be run
directly on the high-completed host because its high count and triple
are unchanged. High-high completion also increases b at fixed h, so
it cannot decrease the effective score. No restriction on the final
number of highs has been imported.

For rho write a_v for the internal marked degree of an active vertex.
The actual AA units counted in the contact relaxation are at most

    Σ_A a_v(h_v−1) − 6 T_R − (e−E),

where T_R counts triangles in R. Indeed a marked spoke into A has at
most h_v−1 other marked spokes, less its codegree. Each triangle of R
removes six ordered pairs and each extra internal edge has codegree
at least one at each end. By [Strict25](Strict25.md) and the strict
density estimate, 6 T_R ≥ 3(8a+E)+6 and E≥max(16,2⌊a/4⌋+2).
Substitution gives the row used by the checker.

Use grouped high-root inequalities as in Order25 with an upper bound U
on W. If at least two active neighbours are removed the residual colours.
Otherwise if a critical witness survives, its union has a vertex of
degree at least nine, and deleting it terminates by No14. This costs
at least 18 more width from its internal spokes. Hence a uniform
residual floor for zero or one active neighbours is the smaller of
4T₁₂(66−d) and 18+4T₁₂(65−d). These colourings need not agree with
the exterior selections or with one another.

At e≤22 the one-active-neighbour case already colours. For large debt
use the legacy comparison alone, with the weak and bonus rows from
Order24 justified by 2D−e<2a and single-deletion colourability.

## Integer checks

Run `python3 -B Restart.py`. All prices in Restart.json are checked
against regenerated columns by Residual.compute with its full family
allowances at scale 10⁸. Width and Width0 bound 100W relative to
136000. The others bound the weighted objective minus its threshold.

| Price | Cuts | Maximum corrected numerator |
|---|---:|---:|
| Width | 56 | 10,308,703,803 |
| Threshold2 | 56 | −92,070,314,010 |
| Threshold3 | 56 | −138,112,011,878 |
| Threshold5 | 56 | −158,421,581,163 |
| Width0 | 56 | −16,069,410,988 |
| Roots26 | 32 | −66,362,444,749 |
| Roots30 | 24 | −2,116,346,464 |
| Large | 19 | −153,160,083,132 |

Width uses no deduction and gives W<1362, hence W≤1360 by parity.
At U=1360 the three positive thresholds fail. At threshold zero Width0
gives W<1360, hence W≤1358. At this U the two ranges a=26–29 and
a=30–32 fail separately. Large uses neither a width bound nor any
assumption on extension through eight crossings.
