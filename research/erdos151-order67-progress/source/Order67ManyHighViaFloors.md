# Packing reductions toward thirteen and fourteen highs

> **Update, 16 December 2026 NZDT.** The [original-graph Lean proof](Order67G11TwentyThree.lean) now reaches 23 high vertices. The [direct proof through fourteen](Order67G11Proof.md), [two physical stages at thirteen](Order67G11Stages.md) and [extension guide](Order67G11BeyondFourteen.md) give the statements and verification records. The earlier argument below retains its original assumptions and cutoff.

The order-67 Lean theorem covers up to eleven highs. A high is a vertex of bare degree at least six. The written proof covers twelve and thirteen highs under its predecessor inputs, and the fourteen-high analysis has further cases. Here the graph is $K_4$-free on 67 vertices and has no safe fourteen-set. [Checked eleven-high theorem](Order67AtMostElevenHigh.lean) · [Written twelve- and thirteen-high conclusions](<Erdos 151 Order 67 Proof.md#conclusion-for-twelve-highs>)

## Retained bare contacts at independence nine

Let $I$ be a maximum independent nine-set of high width $j$, the number of highs it contains, and let $u$ be an omitted vertex with $r$ bare contacts into $I$. Write $B_H$ for the sum of bare degrees of the selected highs. For an anchor of bare degree $b$, its ordinary degree deficit below thirteen plus one if it has bare degree nine is at least $2b-13$. At bare degree seven the triangle-free link of ordinary nonbare neighbors has independence at most two, so there are at most five such neighbors. At bare degree eight this link is a clique of size at most two. At bare degree nine the ordinary neighborhood is pure and its ordinary private fiber has capacity one.

For $r\ge2$, the ordinary local budget gives $2B_H-13j+(r-2)\le19$. The effective floor of 52 and the raw low degree bound give $B_H\ge5+5j+r$. Combining them yields $3r\le3j+11$, hence $r\le j+3$. The same conclusion holds at $r<2$. In particular the bare neighborhood of any vertex of bare degree nine selects at least six highs. The Lean theorem uses the floor and the graph hypotheses, with a bare-degree cap of five on the lows. [Checked ordinary cost and width bound](Order67ManyHighNineOrdinary.lean)

## At most six low spokes

A low independent eight-set retaining five bare neighbors at a high has too much excess to be local. It must enlarge to a nine-set with at most two highs and at least four bare contacts at the center. The effective floor of 52 excludes this successor by the raw degree bound.

Seven bare low neighbors of a high would therefore dominate the lows with clique private fibers. With $h$ highs, the seven anchors need at least $106-2h$ ordinary low contacts to cover the other lows, and have at most 84 ordinary contacts available after their edges to the center. At least $21-h$ other highs miss the seven. Appending a nonadjacent missed pair makes a nine-set with only two highs retaining seven bare contacts. This proves the six-spoke cap for eleven through fourteen highs. [Checked low-spoke bound](Order67ElevenHighNineInitial.lean)

## Excluding bare degree nine

If a high has at least four low bare spokes, an independent set of extra ordinary low neighbors cannot enlarge its bare neighborhood directly to nine. The new nine-set would have high width $b-c$ and retain $b$ bare contacts, contrary to $b\le b-c+3$. Together with the small extra-neighbor link bounds and the six-spoke cap, this gives $\ell+2b\le22$ for each bare high neighbor of a hub, where $\ell$ is its ordinary low degree, $b$ its bare degree and $c$ its bare low degree.

For a grade-nine hub with $t$ high bare neighbors the raw floor after centered excess seven gives $B_H\ge14+5t$. Thus the ordinary low degree sum is at most $12t-28$. The ordinary budget requires at least $14t-10-2h$ when there are $h$ highs. For $h\le14$ these inequalities give $t\le5$, while the retained-contact bound requires $t\ge6$. [Checked grade-nine exclusion](Order67ManyHighNineGradeNine.lean)

## Grade-eight highs with six spokes

Once bare degree is at most eight, a six-spoke grade-eight hub has a bare eight with two high anchors. A free extension would retain eight bare contacts at too small a width. A nonadjacent private-pair swap would retain seven and require four selected highs all of bare degree eight. Each must be impure by the ordinary cost budget.

The two entrants can have at most one private vertex apiece. Two privates at one entrant, together with the other entrant, would give an independent triple in the old private fiber: both privates meet the same two adjacent vertices, so any edge between them would form a $K_4$. That triple would replace the old anchor to give independence ten. The maximum nine-set after the swap therefore has at most sixteen private outsiders. Its four selected highs must each have ordinary low degree five, which forces three bare low neighbors and a nonbare ordinary low edge. Appending such an extra low to an old high's bare eight yields a new nine-set containing the pure hub. Its ordinary cost exceeds the budget of nineteen. [Checked private-pair count](Order67ManyHighNineEightSixSwap.lean) · [Checked grade-eight six-spoke exclusion](Order67ManyHighNineEightSix.lean)

## Final grade-six branch

At ordinary independence nine, the all-grade-six contradiction extends through fourteen highs. An independent eight retaining five bare neighbors and two lows would have to enlarge, and its successor retains four bare neighbors and at least one low, which fails floor 52. A bare six with three lows would otherwise force an uncovered clique of at most three and private fibers of size at most five. The induced incidence count contradicts those capacities. Thus each high has at most two low bare neighbors. A maximum nine then needs at least seven highs by the raw floor, while the effective cap is at most $73-5j$ at width $j$. [Checked all-six exclusion](Order67ElevenHighNineGradeSix.lean) · [Combined independence-nine reduction](Order67ManyHighNineReduction.lean)

## Upper-rank grade bounds with an eight-spoke cap

For up to fourteen highs, independence number at most thirteen, and at most eight bare low neighbors per high, Lean checks $b+c\le18$ at each high. A grade-thirteen high has at most five bare low neighbors, and the grade-thirteen highs form an ordinary independent set. The bare neighborhoods for the types $(b,c)=(12,8),(12,7),(11,8)$ either fail the local floor or require an enlargement whose retained low spokes and high degrees fail the next floor. [Checked upper-rank envelope](Order67ManyHighUpperGrades.lean)

At ordinary independence thirteen, the same hypotheses force every maximum independent set to select at least six highs. If it selects $k$ eight-spoke highs, the marked bound gives $30\le2h+k$. In particular it selects at least four eight-spoke highs with thirteen highs overall and at least two with fourteen. [Checked maximum-set bounds](Order67ManyHighUpperGrades.lean)

With the same eight-spoke cap, any independent low nine misses at most eight highs. Nine missed highs would supply an independent triple and hence a local twelve containing the original nine. The floor 84 requires all three appended highs to have bare degree thirteen. One of them has at least eight bare high neighbors, at most five outside the missed set. Three of those missed bare neighbors form an independent triple of grades at most twelve, giving a second local twelve with raw sum at most 81. At independence twelve the original twelve was already maximum and has raw sum at most 81. [Checked missed-high bound](Order67ManyHighUpperGradesLowNine.lean)

## Lean replay

The graph-level independence-nine reduction and the conditional upper-rank bounds use Lean 4.33.1 and the pinned Mathlib. Their axiom audits report `propext`, `Classical.choice` and `Quot.sound`. [Toolchain pins](Erdos%20151%20Research%20Results.md)

With the existing order-67 dependencies on `LEAN_PATH`, rebuild the generalized eleven-high modules ending in `NineInitial` and `NineGradeSix`. Build `Order67ManyHighNineOrdinary` before `Order67ManyHighNineGradeNine`. Build `Order67ManyHighNineEightSixSwap` and then `Order67ManyHighNineEightSix`. These modules feed `Order67ManyHighNineReduction`. Build `Order67ManyHighUpperGrades` before `Order67ManyHighUpperGradesLowNine` for the separate upper-rank branch.
