# Audit of the reduced 33-high exclusion

At 46d23a1dc13f8a37a2a4fa97fbe9fdae568ff60b the [simultaneous omission argument](../simultaneous_selection/transition/Omit.md) excludes the six remaining reduced states. Under the inherited graph and finite inputs the reduced interval is **34–42**. The original noncolourable interval remains **33–42**.

## Logical scope

The [preceding width calculation](Transport.md) forces a=34, all highs pure, no marked crossings and E=e=18. Every minimal witness spans the active set. Its strict density gives excess at least 18. Thus it exhausts the marked graph. No assertion that an arbitrary union is minimal is used.

Write δ for triangle count minus edge count in this witness. Strict25 gives δ≥1. The slack identity is 1592−312δ. The [forbidden labels](../simultaneous_selection/transition/No13.md) for a light neighbour of a nine are local, independent of the later excess-16 enumeration. These give the bound 318 on slack at an exceptional nine with only ten link edges. If b counts these exceptions, 312δ+318b≤1592 implies δ+b≤5. Here b is local to this paragraph.

Deleting the closed neighbourhood of a pure high removes r independent active neighbours. At r>0 the surviving marked restriction is colourable. Their lost marked incidences and lost triangle counts add without double counting. Thus the surviving edge count minus triangle count is at least 2r−5. In a good colouring mark an edge as ineligible if it is the unique edge of its colour in some triangle. There are at most as many ineligible edges as triangles. Among eligible edges the relation of sharing a triangle has no triangle. Three pairwise incident edges either form an original triangle, which has an ineligible edge, or share a centre with all three chords present, forming a forbidden four-clique. Independent sets of eligible edges may therefore be omitted simultaneously from their own comparisons. Each original triangle retains both colours. The elementary triangle-free independence bounds at 1,3,6,9 give the claimed gain, used separately in the two sums. At r=0 no new gain is asserted.

## Integer audit

Run `python3 -B ../simultaneous_selection/transition/Omit.py` and `python3 -B OmitAudit.py` after the preceding inputs. The first verifies the links and specialist prices and regenerates the classification in memory. The second reuses its graph column generator, checks price signs, then calculates all residuals independently of the specialist price evaluator. For each width there are 20,584 columns. Charge each non-cut family's positive maximum at its full mass bound and take the largest cut coefficient separately for each D. The resulting 24 signed numerators are in [OmitAudit.csv](OmitAudit.csv), at objective scale 10⁸. All are negative. The maxima for widths 1362, 1366 and 1370 are respectively −4,009,931,641,351, −1,748,701,558,715 and −445,485,325,547. The audit covers D=18 through 25, including the six earlier possibilities. The shared column generator and its mathematical interpretation remain dependencies.

[Omission.lean](Omission.lean) checks keep_both, surplus and promote in Erdos151.Order67.Integration.Omission. The axiom reports use only propext, Classical.choice and Quot.sound. Neither the full graph argument nor the price computation is formalised in Lean.

## Origin consequences before normalisation

This stage is preserved at 77b1f5e6a91e2e70477b23189091b8540ef4624e. The [next audit](TwoEnds.md) further restricts the original active order to at most 32 and leaves 141 origins and 225 successor states.

If a=34 originally then H cannot increase, since every active vertex remains low. Thus an original graph with 33 highs has 26≤a≤33 and must promote at least one inactive low. The [165 remaining original triples](../simultaneous_selection/transition/Original2.csv) still have routes. Coupling the common exterior support removes 22 of 3,393 parent links and 14 of 782 crossing records from [Routes2](../simultaneous_selection/transition/Routes2.csv), leaving 255 states. The [final endpoint table](Endpoint.csv) is computed after the omission check. For the previous six-state milestone see 7b53c2f514326b388ceb5b49a040e5836b34b263.
