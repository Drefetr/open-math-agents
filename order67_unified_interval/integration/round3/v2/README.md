# Joint catalogue v2 · the 25-vertex cut

**The reduced host retains 6,245 states, 377 groups and 36,890 records. At 42 highs the new floor is X−E ≥ 63.** These are necessary numerical conditions. Neither endpoint has been excluded.

| Reduced test | States (H,a,E,D) | Groups (H,a,E) | Records (H,a,E,D,e,j) |
|---|---:|---:|---:|
| Hall induced caps | 6,551 | 390 | 39,502 |
| [All 95 prices, v1](../README.md) | 6,460 | 388 | 38,190 |
| Also e≤24 at a=25 | 6,331 | 377 | 37,143 |
| Also exterior contact bounds | **6,245** | **377** | **36,890** |

| H | States | Groups | Records | X range | E at most |
|---:|---:|---:|---:|---:|---:|
| 34 | 269 | 30 | 830 | 77–99 | 48 |
| 35 | 589 | 61 | 2,383 | 77–103 | 52 |
| 36 | 923 | 76 | 4,750 | 77–109 | 52 |
| 37 | 1,071 | 70 | 6,775 | 77–115 | 52 |
| 38 | 1,070 | 56 | 7,989 | 77–119 | 48 |
| 39 | 947 | 39 | 6,871 | 79–125 | 42 |
| 40 | 739 | 26 | 4,578 | 79–131 | 38 |
| 41 | 470 | 14 | 2,276 | 79–135 | 32 |
| 42 | 167 | 5 | 438 | 79–139 | 24 |

**Reduced conclusion.** The noncolourable interval remains 34–42, with X≥77. The equality layer still has 35 states in 15 groups and 92 records. At H=42 every low is active, so a=25. For E=16,18,20,22,24 the respective X minima are 79,81,83,85,87. Equality X=E+63 remains in 33 states across all five groups, on 55 records. This improves the H=42 target. An upper bound X≤E+62 would suffice there. A universal exclusion of order-25 witnesses would also suffice. Neither is proved here.

**Original conclusion.** The noncolourable interval remains 33–42. At original H₀=33, all 119 origins and each of their 135,629 [paired routes](../v1/Signs.csv.gz) have a>25. Both signed searches, the original floor X₀≥41 and the completed floors X≥79 therefore stand unchanged from v1. Each orientation has 187 states. Both signed lower bounds meet the previous common endpoint inequality on 86 rows. A contradiction is needed for at least one orientation of every possible pair, including the 135,543 rows with strict surplus. The new H=42 floor cannot be transferred to other H. The good-colouring comparison is unchanged.

## Imported results and scope

This version uses [v1 and its dependencies](../Dependencies.md), published through dd46d39cb86b97752d6ef05207765e69e42551b4. The additional specialist input is [Agent 3](../../../pure_neighbourhoods/round3/README.md) at 48cb507d2a4bbdd7fb2f6e472a4d3cfac018cfc6. Critical transfer, inactive recurrence, active contacts and simultaneous selection are used at the revisions in the v1 ledger. The Hall inputs are unchanged. No unpublished specialist conclusion is required.

The [contact proof](../../../pure_neighbourhoods/round3/Contact.md) requires a 25-set of internal minimum degree at least eight in the order-67 host without a safe fourteen, with a good exterior colouring. At a=25 the entire critical support qualifies. Thus the induced marked excess e is at most 24, or at most 112 induced marked edges. In a larger support the theorem bounds a 25-vertex witness individually. We do not cap the larger union by 112. On the original Hall projection this cap alone gives 6,404 states and 379 groups with 38,273 records, as in the specialist replay. The table above applies it to v1 instead. The counts overlap.

The specialist also proves incidence restrictions for roots. Six through eight independent contributors can have total weight at least 74. The requirement of weight 74 on exactly six does not follow. The detailed incidence masks require individual contact sets missing from these aggregates.

## New deduction from the exterior histograms

Use b=aa for the number of internal bare edges. The specialist files call this B, while the joint catalogue uses B for the large pure count of degree at least eleven. For each exterior vertex y put q(y)=|N(y)∩A|, counting both types of edges. At a=25 there are 42 exterior vertices, and

    K = Σ q(y) = 125 − e − u − 2b.

For b=0,1 the contact recurrence gives K≥100−2b. Since e≥E≥16, we also have K≤109−2b. Extend the specialist's clipped search to this entire interval. Its comparison graph, independent-set costs, triple restriction and recursion apply independently of the ceiling. [Refresh.py](Refresh.py) uses the original C++ recurrence and independently enumerates histograms by the Python score recurrence with score 3−q. Fourteen vertices with q≤1 would contain an independent five costing at most five, impossible even at b=1. Thus the score enumeration needs at most thirteen such vertices. With n₀,n₁,n₂ counts at costs 0,1,2 and n₄ the count at cost at least four, the clipped sum is 126−3n₀−2n₁−n₂+n₄. Both enumerations agree on 1,892 and 1,419 histograms respectively. Restricting back to 101−2b recovers the original nine.

For each actual K discard a clipped row if its sum exceeds K or is strictly lower without an entry clipped at four. For any other row put the entire difference on one largest entry. This minimises every proper prefix of the sorted list because no entry can decrease below its clipped value. The full sum is K. Take the coordinatewise minima over rows to get [Lᵢ](Prefixes.csv). Every set of i exterior vertices costs at least Lᵢ. Different minima may use different histograms.

The n=r+m inactive lows and mixed highs contain every endpoint of the c marked crossings outside A. Their total contact count is at least c. The P large pure vertices are disjoint from them and have total cost rich. Apply the bounds to the complement of each set, to the large pure set itself and to the remaining vertices. This yields

    c + L_(42−n) ≤ K
    L_P ≤ rich ≤ min(K − L_(42−P), K − c − L_(42−P−n)).

These bounds are imposed in the inner b loop for each slack u and population. At b≥2 only the new e cap is used in addition to v1. Both dominance steps in the advanced search preserve m. With P fixed, intersecting the rich interval preserves the choice of the smallest available rich for downstream nondecreasing costs. The test uses the same c and K throughout. It does not certify a common histogram or an allocation to vertices.

Recompute all a=25 records from the original search input, including both X endpoints and the near bits. Copy only the unaffected a≠25 rows. On retained records 691 minima rise and 245 maxima fall. A failed old representative alone cannot justify deletion.

## Reproduction and formal boundary

Use the [v1 prerequisites](../README.md) and an LF checkout at this version. From this directory run the first command for a full rebuild. The second uses a completed v1 or v2 search directory with the nine generated layers, partner lines and generated Hall source. Both modes replay the specialist checks and compare every new table.

```bash
bash Replay.sh --full /tmp/order67-full
bash Replay.sh --cached /tmp/order67-full
```

[Inputs](Inputs.sha256) pin the v1 manifests, specialist and new programs. [Outputs](Outputs.sha256) pin [the joint records](Joint2.csv.gz), [all stages by H](Counts2.csv), [group bounds](Groups2.csv), [the first additional rejection of each lost v1 record](Additional.csv) and the prefix table. The schema is [unchanged](../README.md). A minimum assignment and a separate maximum are reported without assuming all intermediate X values occur.

[Prefix.lean](Prefix.lean) checks the search range, disjoint-set arithmetic and conditional endpoint implication in Lean 4.33.1. Its three axiom reports and the five in the specialist's Contact.lean use only propext, Classical.choice and Quot.sound. The [previous formal boundary](../Dependencies.md) remains. The graph hypotheses, independent-set recurrence, full numerical tables, prefix generation and final contradiction are outside these arithmetic proofs.
