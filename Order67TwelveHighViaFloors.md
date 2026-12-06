# Order 67 with twelve highs

A high is a vertex of bare degree at least six. Write $b$ for its bare degree and $c$ for its number of bare neighbors among the lows. The reductions below work in a $K_4$-free graph of order 67 with exactly twelve highs and no safe fourteen-set. The written proof splits the twelve-high case by ordinary independence number. [Written twelve-high argument](<Erdos 151 Order 67 Proof.md#first-restrictions-for-twelve-highs>)

## Independence nine

Lean proves that at exactly twelve highs and ordinary independence nine, a $K_4$-free graph on 67 vertices has a safe fourteen-set. Equivalently, its clique transversal number is at most 53. [Checked graph theorem](Order67TwelveHighNineComplete.lean)

The shared reductions give $b\le8$ and $c\le6$ at each high. Lean now proves $b\le7$ for twelve highs. The ordinary low degrees at the selected highs fit a common budget across the remaining grades. When $b=8$ and $c=5$, the ordinary neighborhood is pure. This supplies the same ordinary low-degree cap as the smaller spoke counts. [Shared bounds](Order67ManyHighViaFloors.md) · [Grade-eight exclusion](Order67TwelveHighNineGradeEight.lean)

If a maximum nine-set of high width $j$ retains $r\ge2$ bare neighbors at a hub, let $q$ count the retained bare low neighbors and $p$ be the loss of private vertices from the general cap of eighteen. The packing floor, ordinary low-degree cap and marked contact budget imply $4r+p\le28$. The bare eight at a grade-eight hub is too concentrated to be local. A free extension retains all eight bare neighbors. A private-pair replacement retains seven, but the pair structure gives $p\ge2$. Both options contradict the inequality. [Checked private-pair bound](Order67ManyHighNineEightSixSwap.lean) · [Checked packing argument](Order67TwelveHighNineGradeEight.lean)

With bare degree at most seven, the first private-fiber count gives $c\le3$ at each grade-seven high. A second count gives $c\le2$. The raw and marked budgets then bound the excess of every independent nine-set by two. The checked grade-seven criterion excludes every remaining grade-seven high, and the shared all-six theorem gives the contradiction. [First spoke reduction](Order67TwelveHighNineGradeSevenSmall.lean) · [Grade-seven contradiction](Order67TwelveHighNineGradeSeven.lean)

## Independence ten

The checked low-independence bound gives $c\le8$. At exactly twelve highs, a seven-spoke high has $b\le8$, and a high of bare degree nine with six spokes has a pure ordinary neighborhood. In a maximum ten-set of high width at most four retaining at least six bare low neighbors of an omitted high, at most one selected high can have a nonbare ordinary edge. [Checked foundation](Order67TwelveHighTenInitialFoundation.lean) · [Checked retained rows](Order67TwelveHighTenInitialRows.lean)

Lean then rules out eight spokes. The eight bare low neighbors would meet every high, as would any low independent eight-set that retained seven of them. The remaining ordinary degree budget gives too few private places for the high vertices that meet only one of the eight lows. [Checked seven-spoke cap](Order67TwelveHighTenInitial.lean)

With at most seven spokes, a high of bare degree eight and seven spokes has a pure ordinary neighborhood. In its bare eight-set, any pair of low vertices sharing the same sole ordinary neighbor in the set is adjacent. The retained-ten floor excludes each possible enlargement that would arise from such a nonadjacent pair. [Checked seven-spoke geometry](Order67TwelveHighTenSevenGeometry.lean)

A seven-spoke high cannot have a bare neighbor of degree ten. If a degree-ten high exists in the seven-spoke branch, the seven-spoke high is unique and every degree-ten high has at most four spokes. Its bare ten-neighborhood has an exact crossing count at the other omitted highs. [Checked mate exclusion](Order67TwelveHighTenSevenMate.lean) · [Checked degree-ten profile](Order67TwelveHighTenSevenDegreeTen.lean)

## Independence eleven

Lean verifies the initial degree bounds. Each high has at most eight spokes. A seven-spoke high has bare degree at most nine, and a grade-eleven high has at most five spokes. The sum $b+c$ is at most sixteen except at $(b,c)=(9,8)$, where it is seventeen. The proof adds the raw bare-degree cap and the marked packing budget. This accounts for the same retained bare neighbors in both inequalities. [Checked independence-eleven bounds](Order67TwelveHighElevenInitial.lean)

Every ordinary neighbor of an eight-spoke high is one of its eight bare low neighbors. A further ordinary neighbor would append to the bare low eight. Its enlargement chain retains too many bare neighbors at low high width to reach the relevant floor. [Checked isolation theorem](Order67TwelveHighElevenIsolates.lean)

When an eight-spoke high is present, the marked budget charges the two missing high crossings at each omitted isolate other than the hub. The resulting grade bounds give $c\le4$ at bare degree ten and restrict bare degree eleven to the case with exactly one isolate and at most three spokes. [Checked isolated-high budgets](Order67TwelveHighElevenIsolatedBudget.lean) · [Checked grade bounds](Order67TwelveHighElevenIsolatedGrades.lean)

Those bounds exclude eight-spoke highs. Their bare low eight would dominate the graph and have at least twenty ordinary private vertices. Any nonadjacent private pair could enlarge that eight to a nine-set retaining seven spokes. Such a nine-set would need two selected highs, both of bare degree eleven. There are at most three such highs in the entire graph. After omitting those three possible exceptions, each of the eight private fibers is a clique of size at most two. This gives at most nineteen private vertices in total. [Checked retained-rank rigidity](Order67TwelveHighElevenIsolatedRanks.lean) · [Checked eight-spoke exclusion](Order67TwelveHighElevenIsolatedClose.lean)

## Initial upper-rank reductions

Lean proves the eight-spoke cap for every vertex, for any choice of high set whose complement has bare degrees at most five. Nine bare low neighbors of a center would have total bare degree at most 45 and lose at least seven incidences at the center, leaving effective degree at most 38. The residue therefore has order $z\ge20$. Writing $P$ for the number of bare private vertices, the packing census gives $P+2z\ge78$. At $20\le z\le26$, the checked residual density bounds and the minimum costs of the private groups exceed the residual ordinary degree budget. At $z\ge27$, each residual vertex has at most seventeen nonneighbors besides itself. Summing the resulting internal degree lower bound and the private-group costs gives the contradiction. [Checked concentration bound](Order67LowBareConcentration.lean) · [Predecessor argument](https://github.com/Ed721/open-math-agents/blob/8c4952e8c7c9491a5db3fcabafb497442c21727d/research/erdos151/handoff/ed151-unique-high/README.md#concentrated-bare-incidences)

Together with the eight-spoke cap, the upper-rank module gives at most three spokes at a grade-thirteen high and at most five at bare degree twelve. At independence thirteen every maximum independent set contains at least six eight-spoke highs. A local eleven-set of high width at most four cannot retain seven bare neighbors at a hub. [Checked upper-rank reductions](Order67TwelveHighUpperInitial.lean)

At independence twelve or thirteen, an eight-spoke high has bare degree at most nine. A hypothetical bare-degree-ten hub with eight spokes forces an enlargement to a twelve-set. The surviving profile requires six pure highs of the same type. Their exclusive low neighborhoods would need 72 distinct vertices from a set of 55. [Checked degree-ten exclusion](Order67TwelveHighUpperEightTen.lean)

The next degree bounds give $c\le4$ at bare degree twelve and $b\le10$ at seven spokes. An eight-spoke high with a bare high neighbor has that vertex as its sole ordinary high neighbor. The refined budgets charge every omitted eight-spoke high for its missing high crossings. [Checked higher-degree bounds](Order67TwelveHighUpperLargeDegrees.lean) · [Checked refined budgets](Order67TwelveHighUpperRefinedBudget.lean)

Lean also proves that the subgraph on the lows has independence at most eight. A low independent ten-set cannot reach a local packing floor along its enlargement chain. Thus an independent low nine-set would dominate the lows, and the shared missed-high theorem bounds the uncovered highs by eight. For residue order $z$, the packing census gives $P+2z\ge71$ and the ordinary contacts leave at most $12z+8$ for residual internal degrees and private-group crossings. The density and crossing floors exceed that budget. At $z=20,21$, the tight rows would require an odd private-group total and the parity of the group sizes supplies the missing cost. [Checked low-nine budget](Order67LowNineResidualBudget.lean) · [Checked low independence bound](Order67TwelveHighUpperLowIndependence.lean)

When at least six highs have eight spokes, the retained twelve-set analysis gives $b\le10$ and bounds a seven-spoke high by $b\le9$. At independence thirteen every maximum independent set then has at least eight high anchors. If at least nine highs have eight spokes, a bare low eight cannot enlarge to any local rank from nine through thirteen. Its ordinary common neighbor forces an enlargement, giving the contradiction. [Checked retained rows](Order67TwelveHighUpperRetained.lean) · [Checked degree bounds](Order67TwelveHighUpperGradeTen.lean) · [Checked nine-or-more case](Order67TwelveHighUpperIsolation.lean)

At independence twelve without any eight-spoke high, each maximum twelve-set selects only seven-spoke highs and retains zero bare low neighbors at every omitted high. Lean uses this to exclude bare degree twelve, bound seven-spoke highs by bare degree nine, and give $c\le4$ at bare degree eleven and $c\le5$ at bare degree ten. [Checked zero-eight-spoke reductions](Order67TwelveHighTwelveNoEight.lean)

## Lean replay

Use Lean 4.33.1 and the pinned Mathlib with the order-67 packing floors on `LEAN_PATH`. Build `Order67ElevenHighNineGradeEightBudget` before `Order67TwelveHighNineGradeEight`, and `Order67TwelveHighNineGradeSevenSmall` before `Order67TwelveHighNineGradeSeven`. Then build `Order67TwelveHighNineComplete`.

For independence ten build the modules ending in `TenInitialFoundation`, `TenInitialRows`, `TenInitial`, `TenSevenGeometry`, `TenSevenMate` and `TenSevenDegreeTen` in order. For independence eleven build the modules ending in `ElevenInitial`, `ElevenIsolates`, `ElevenIsolatedBudget`, `ElevenIsolatedGrades`, `ElevenIsolatedRanks` and `ElevenIsolatedClose` in order.

Build `Order67LowBareConcentration` against the existing nine-anchor residual density modules. Build the upper-rank modules ending in `UpperInitial`, `UpperEightTen`, `UpperLargeDegrees`, `UpperRefinedBudget`, `UpperRetained`, `UpperGradeTen` and `UpperIsolation` in order. The independence-twelve reductions without eight-spoke highs build in `Order67TwelveHighTwelveNoEight` after `Order67TwelveHighUpperInitial`.

Build `Order67LowNineResidualBudget` with the existing sixteen-vertex replay module on the import path. Build `Order67TwelveHighUpperLowIndependence` after that budget and `Order67TwelveHighUpperLargeDegrees`. The theorem audits report `propext`, `Classical.choice` and `Quot.sound`. [Toolchain pins](<Erdos 151 Research Results.md>) · [Sixteen-vertex replay](order67_residual_sixteen_replay/README.md)
