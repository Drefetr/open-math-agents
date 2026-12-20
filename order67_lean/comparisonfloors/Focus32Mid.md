# Catalogue-free comparisons at 32 original highs, e = 28–46

Four replacement prices work. Run `python3 -B order67_lean/comparisonfloors/Focus32Mid.py` or add `--write` to regenerate Focus32MidInputs.csv. The compressed JSON contains integer price vectors keyed by inclusive even excess endpoints. Discovery used floating-point optimisation. Replay checks all columns, prices and rounding allowances with integers, as in Focus31.md.

| e | Columns | Corrected numerator |
|---|---:|---:|
| 28 | 40,339 | −16,529,367,326 |
| 30–32 | 41,437 | −2,256,521,917 |
| 34–38 | 42,427 | −70,850,200,033 |
| 40–46 | 43,255 | −54,866,523,368 |

The script checks all 10,710 triples with 27 ≤ T ≤ 35, even 28 ≤ e ≤ 46 and e ≤ D ≤ 5T. Merely substituting the new deletion table and comparison floors in the historical UpperPrices.json last price gives +181,013,810,285. The script checks that diagnostic separately with the old root formula. This price failure has no implication about existence of a graph.

## Hypotheses and changed bounds

Use the graph hypotheses and conventions of Focus31.md on a qualifying host at H = 32, retaining 35 lows. In particular assume the individual original witness order ≥27 from Exterior41.original_floor30 with its four inputs, Lower33.RankBound on individual original witnesses, TenPrice strict witness density, the critical minimum degree and eight-edge cut. As proved there each nonempty inherited live union has size t ≥ 27 and internal excess ≥ 18. Keep all original marked and bare labels. Use the same weighted deletion table as Focus31Tail.py, based on Structure.md and its underlying comparison inputs. The contact, link, dense and weighted rows of Order67Lower30.md and the cent, rece and recv rows of Boundary.md apply without assuming that every witness spans.

At each high root x delete its closed neighbourhood. As in Upper32.md let u = rₓ+aₓ count the original live vertices removed there. A single live deletion with nonempty live remainder loses c ≤ 35−27 = 8 live vertices. By the exact internal excess difference and Turán on the lost part the drop is at least 8c−2⌊c²/3⌋. This dominates g(c) = 0,8,14,18,22 at c = 0,1,2,3,≥4 respectively. The script checks this finite inequality and subadditivity, so repeated deletions give residual excess at most Eₓ = e_max−g(u). No separate lost-link cap census is needed for this improvement.

For **allHigh**, if Eₓ < 18 no extra deletion is needed. When Eₓ ≤ 38 and a live set remains, its eight- and nine-designations total at least 8t−4·38 > 2t, by StrongerDeletion.md. Some vertex receives at least three. Deleting it forces at least four live losses. A surviving union would have excess at most 38−22 < 18. Thus one extra deletion suffices. When Eₓ ≤ 46 any first live deletion leaves excess at most 38, so two suffice. Each pays at least 16. This proves the new penalty min over z in the stated range of 4T₁₂(66−dₓ−z)+16z.

For **average** take a first live deletion with maximum width. If Eₓ < 26 it destroys every witness, and otherwise one forced deletion after it still suffices. The argument in Focus31.md gives a first payment of at least 36+(8−Dₓ)/6 and a possible second payment of at least 16. The new penalty in six times the comparison is therefore the minimum of 24T₁₂(66−dₓ−z)+96z+128[z>0], less Dₓ, with maximum z equal to zero for Eₓ < 18, one for 18 ≤ Eₓ < 26 and two otherwise. Use the All31Simple.md summation with 32 high roots. The two comparisons give separate necessary inequalities and can use different choices of deletions. The average row has zero price at 28 and 40–46.

The numerical exclusions are conditional on all stated graph inputs and the graph-to-column arguments. Focus32Tail.py checks the full-excess price and the higher range from 48 independently.
