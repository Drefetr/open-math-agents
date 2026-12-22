# A contact and deletion bound at 33 highs

Suppose the original graph has 33 highs, no safe fourteen-set and no good
colouring of the marked graph. Follow the completion between existing highs
and inherit its labels as in Order67Lower33. Assume the same order, critical
link, comparison-floor and catalogue inputs. Write A for the positive support
of all critical witnesses, T for its cardinality and J for the **induced**
marked graph on A. Then

    e = 2|E(J)| − 8T ≤ 46.

The critical edge union has excess E ≤ e. This estimate allows other
vertices and edges of the marked graph. It does not require signing or any
increase in H. It leaves the smaller even values of e to other tests.

## First certificate

Use the order, group, edge, contact supply, cross contact and multiplicity
constraints of Order67Lower30 at H=33 and 34 lows. If e≥18 then
24≤T≤34 and 18≤D≤5T where D is the sum of 5−b over A. Replace the
weighted comparison objective by 1000 times the internal excess, namely the
sum of 1000(h−8) over A minus 1000 times the number of marked edges from A
to its complement. This is exactly the coefficient formerly matching the
equality for e before taking its cut column. Discard that equality and use
5T in place of e on the dense row, which weakens it. For each T the only
dependence left on D in the cut columns is affine. Interpolate the columns
at 18 and 5T, keeping total mass one. The placeholder 18 used for e in
creating these two columns drops out completely. In particular no bound on
e from a deletion table has been assumed. The objective is strictly below
62000. Evenness gives e≤60, including the initial range e<18.

## Second certificate

Use the exact weighted score of Upper32, Section 1 with 33 highs. The same
table applies at T≤34 since every live child has order between 24 and the
current order and no other input uses the number of highs. The live sets
after a deletion exclude all disappearing vertices, including those not
physically deleted. The recurrence takes independent options for the same
state and upper bounds the cost of continuing from the child of each option.
Keep the same contact constraints with H=33 and impose the full cut columns
for e from 48 to 60. No summed high-root constraint is used. The resulting
score is strictly less than 87 times 1336, excluding the entire range.

Run `python3 -B Upper33.py` here with g++ supporting C++17 and the
repository's order67_lower33 tree. The earlier integer verifier includes a
separate allowance for each column family. The corrected upper numerators
at scale 100000000 are −187657768702 for the first certificate and
−9199734603 for the second. The two passes check 39209 and 46271 columns.
