# Packing reductions toward thirteen and fourteen highs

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
