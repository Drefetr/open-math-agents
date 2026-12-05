# Order 67 with twelve highs

A high is a vertex of bare degree at least six. Write $b$ for its bare degree and $c$ for its number of bare neighbors among the lows. The reductions below work in a $K_4$-free graph of order 67 with exactly twelve highs and no safe fourteen-set. The written proof splits the twelve-high case by ordinary independence number. [Written twelve-high argument](<Erdos 151 Order 67 Proof.md#first-restrictions-for-twelve-highs>)

## Independence nine

Lean proves that at exactly twelve highs and ordinary independence nine, a $K_4$-free graph on 67 vertices has a safe fourteen-set. Equivalently, its clique transversal number is at most 53. [Checked graph theorem](Order67TwelveHighNineComplete.lean)

The shared reductions give $b\le8$ and $c\le6$ at each high. Lean now proves $b\le7$ for twelve highs. The ordinary low degrees at the selected highs fit a common budget across the remaining grades. When $b=8$ and $c=5$, the ordinary neighborhood is pure. This supplies the same ordinary low-degree cap as the smaller spoke counts. [Shared bounds](Order67ManyHighViaFloors.md) · [Grade-eight exclusion](Order67TwelveHighNineGradeEight.lean)

If a maximum nine-set of high width $j$ retains $r\ge2$ bare neighbors at a hub, let $q$ count the retained bare low neighbors and $p$ be the loss of private vertices from the general cap of eighteen. The packing floor, ordinary low-degree cap and marked contact budget imply $4r+p\le28$. The bare eight at a grade-eight hub is too concentrated to be local. A free extension retains all eight bare neighbors. A private-pair replacement retains seven, but the pair structure gives $p\ge2$. Both options contradict the inequality. [Checked private-pair bound](Order67ManyHighNineEightSixSwap.lean) · [Checked packing argument](Order67TwelveHighNineGradeEight.lean)

With bare degree at most seven, the first private-fiber count gives $c\le3$ at each grade-seven high. A second count gives $c\le2$. The raw and marked budgets then bound the excess of every independent nine-set by two. The checked grade-seven criterion excludes every remaining grade-seven high, and the shared all-six theorem gives the contradiction. [First spoke reduction](Order67TwelveHighNineGradeSevenSmall.lean) · [Grade-seven contradiction](Order67TwelveHighNineGradeSeven.lean)

## Independence ten

The checked low-independence bound gives $c\le8$. At exactly twelve highs, a seven-spoke high has $b\le8$, and a high of bare degree nine with six spokes has a pure ordinary neighborhood. In a maximum ten-set of high width at most four retaining at least six bare low neighbors of an omitted high, at most one selected high can have a nonbare ordinary edge. [Checked foundation](Order67TwelveHighTenInitialFoundation.lean) · [Checked retained rows](Order67TwelveHighTenInitialRows.lean)

## Initial upper-rank reductions

Assuming the eight-spoke cap, Lean checks that a grade-thirteen high has at most three spokes and a grade-twelve high has at most five. At independence thirteen every maximum independent set contains at least six eight-spoke highs. A local eleven-set of high width at most four cannot retain seven bare neighbors at a hub. [Checked upper-rank reductions](Order67TwelveHighUpperInitial.lean)

## Lean replay

Use Lean 4.33.1 and the pinned Mathlib with the order-67 packing floors on `LEAN_PATH`. Build `Order67ElevenHighNineGradeEightBudget` before `Order67TwelveHighNineGradeEight`, and `Order67TwelveHighNineGradeSevenSmall` before `Order67TwelveHighNineGradeSeven`. Then build `Order67TwelveHighNineComplete`. For independence ten build `Order67TwelveHighTenInitialFoundation` before `Order67TwelveHighTenInitialRows`. The upper-rank module `Order67TwelveHighUpperInitial` uses the separate shared upper-grade bounds. The theorem audits report `propext`, `Classical.choice` and `Quot.sound`. [Toolchain pins](<Erdos 151 Research Results.md>)
