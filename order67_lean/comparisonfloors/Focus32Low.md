# Smaller excesses at 32 highs

Run `python3 -B order67_lean/comparisonfloors/Focus32Low.py` under the hypotheses of Focus32Mid.md with the same original witness bounds, inherited labels, weighted table, profile and contact model, and two summed-root inequalities. The new compressed archive gives e, the endpoints for T and D, and a method number. The integer verifier checks the same residuals and multiplicity allowances as before. Method zero simply uses the model of Focus32Mid.py on the stated cuts. The same debt price works in several slices. All comparison inputs are independent of Table 15.

## The selection method

Method one uses the weighted score separately as previousScore. Add the hinc and crossing filters of Focus31.md with 35 lows, then apply the selection argument in §3 of order67_lower33/Upper32.md. Here D−e ≤ 7. At e ≤ 26 every first deletion either destroys every witness or leaves current excess ≤ 18, so the sequence guaranteed by LiveDeletion has at most two deletions. Since 0 ≤ q ≤ y, each shifted cost 534+102y−58q is at least 534. The second terminal loss is 262. The checker verifies L < 2·534+262 on every such cut. Thus one deletion suffices and 810+102y−58q ≤ L for the chosen vertex, using first terminal loss 276.

Use order67_lower33/Order67Lower33.md §§2–4 with 35−T ≤ 8 inactive lows, the proper four-colouring, covering extension, Inactive.md seven-spoke and StartSix.cpp inputs, and the uniform ordering of highs. The penalty θ in the selection is zero through nine, then 6,18,32,46. Its nondecreasing increments are at most 14 so the insertion saving still uses 102. The new pointwise minimum is 560. For the deleted vertex, the lower width loss 36−4y+2q and upper high-penalty loss 14(5−y) give the constant at most 810+102y−58q in place of 546. The deleted vertex need not be a five. Use at most seven surviving crossings, the bipartite conflict result at four or fewer, and the single-selection extension through seven, hence the score surcharge 174[D≥e+5]. No bare-neighbour saving or root slack is taken here. All graph facts and host-to-column implications remain hypotheses of this numerical replay.

## Verified ranges

| e | T | D | Method | Corrected numerator |
|---:|---|---|---:|---:|
| 18 | 27–35 | ≥34 | 0 | −8,411,021,840 |
| 20 | 27–35 | ≥33 | 0 | −5,384,787,299 |
| 22 | 27–35 | ≥32 | 0 | −2,358,552,758 |
| 24 | 27–28 | 24–31 | 1 | −53,328,974,683 |
| 24 | 27–35 | ≥32 | 0 | −46,305,206,148 |
| 26 | 27–35 | 26–33 | 1 | −49,190,945,284 |
| 26 | 27–35 | ≥34 | 0 | −184,197,629,437 |

Together with Focus32Mid.md and the tail in Focus31.md this leaves four residual ranges. At e = 18, 20, 22 the remaining D ceilings are 33, 32, 31 respectively. At e = 18 also use Lower33.skipMiddle. At e = 24 the remaining ranges are T = 29–35 and D = 24–31. These are arithmetic ranges, with no existence claim.
