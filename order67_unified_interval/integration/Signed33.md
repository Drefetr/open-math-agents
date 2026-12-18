# Crossing prices in the reduced host at 33 highs

Assume the order-67 reduced noncolourable hypotheses and the established computer-assisted inputs. Write c for the marked boundary and e for the induced marked excess. Then

* If c≥10 then e≤18.
* If c≥9 then e≤20, improving to e≤18 when a≤33.
* Thus **a≥25**. Every minimal witness here has order at least 25 by [the restart argument](../simultaneous_selection/Restarts.md). This is a result for **reduced H=33** only.

Indeed [Crossing.md](Crossing.md) gives c≥9 at a≤32, and e≤22 throughout the reduced 33-high case. Thus a≤32 forces e≤18 by the second price implication. At a=24 the order-24 transfer would require at least 106 edges, hence e≥20, a contradiction. At a>24 an order-24 witness would cost at least 20 units on its support and another eight from its cut, impossible since E≤e≤22.

## Integer verification

From the [simultaneous selection directory](../simultaneous_selection/README.md) run `sh replay.sh`. The snapshot used here is 5e4ff9759dc199ce80da5a1558178039e60540ca. Run `python3 -B Crossing.py` and `python3 -B Signed33.py` from integration. Inputs include the earlier [four-colouring census](../../order67_lower33/Order67Lower32/Order67Lower32.md), original-33 deletion and clipping inequalities and their stated dependencies. The signed reduction retains every critical witness, and diameter two already supplies completion among highs. We apply the original-33 tables to this particular host itself.

For c≥9 the [original selection table](../simultaneous_selection/Open33.csv) gives 9≤D−e≤14. Use the ordinary weighted comparison in [Triple](../simultaneous_selection/upper/Triple.md), taking 14≤e≤22 and 8≤D−e≤14. The larger domain includes debt eight. Retain the 114 rows of the original table in this domain. Impose the original comparison score as a lower bound and take 1000e as objective. Add a crossing row by summing the outside marked degree over active vertices.

Use the low-anchor bound on thirteens, the improved raw contact demand and the inactive count test of [Anchor](../simultaneous_selection/upper/Anchor.md), here with at most ten inactive lows. Remove vertex columns with total degree below six or positive marked degree below five. In the inherited vertex columns k denotes the **independence number of the completed marked link**, distinct from a degree in the critical union. See the [MaxLink input](../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/Order67Lower30.md). At positive marked degree h the link is triangle-free and nonbipartite by reduction. The triangle-free completion still contains an odd cycle of length at least five. Any independent set misses at least three positions on that cycle, proving k≤h−3. No new restriction is imposed on the remaining column families.

Apply [the signed cut residual calculation](../simultaneous_selection/upper/Residual.py) to the 966 integer entries of Signed33.json over 28,912 columns. Every equality multiplier is unrestricted and all other multipliers are nonnegative. The cut column has mass one. Each other family's positive error is paid at the inherited full multiplicity cap. With c≥9 the crossing coefficient is 68,464,002,385 and the objective scale is 10¹¹ per unit of e. This proves

    10¹¹ e + 68,464,002,385 (c−9) ≤ 2,053,592,192,247
    10¹¹ e + 68,464,002,385 (c−9) ≤ 1,956,605,183,777     when a≤32.

These bounds give the claims by evenness except at a=33 and c=9. In that case every individual row with e≥20 has crossing ceiling at most eight, again a contradiction. Signed33.bounds() also returns the exact individual ceilings on c for triples (a,e,D) in this domain, to use only in the branch c≥9.

## Transfer to an original-33 predecessor

Ordinary signing can raise the high count. At original H=33 and a=24, [Open33.csv](../simultaneous_selection/Open33.csv) gives D−e≤9. Every reduced successor has c≤9 since no marked edge is added. Hence r≤2 by [Ninth.md](Ninth.md), so the successor must have at least 41 highs. When D−e≤8 it has at least 42 highs. At D−e≤4 the only possible successor count is 43. None of these implications rules out a=24 at original H=33.
