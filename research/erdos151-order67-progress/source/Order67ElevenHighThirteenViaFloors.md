# Eleven highs at ordinary independence thirteen

Suppose $G$ is $K_4$-free on 67 vertices, has no safe fourteen-set, and has ordinary independence number 13. Let $H$ be the eleven vertices of bare degree at least six. For a high $v$, write $b(v)$ for its bare degree, $c(v)$ for its number of bare low neighbors, and $d(v)=b(v)-c(v)$ for its number of bare high neighbors. Ordinary degrees are at most 13 since an ordinary neighborhood is triangle-free and each edge in it lies in a triangle through the center. Bare neighborhoods are ordinary independent.

Lean checks the full exclusion of this case. The proof derives the eight-spoke bound using the verified local packing floors, isolates the eight-spoke highs in the bare high graph, and follows a final retained-neighborhood chain. [Checked transversal theorem](Order67ElevenHighThirteenComplete.lean) · [Previous eleven-high argument](Erdos%20151%20Order%2067%20Proof.md#excluding-ordinary-independence-thirteen)

## Contact bounds and enlargement

Write $W(I)$ for the effective bare sum of an independent set $I$, namely the sum of its bare degrees minus the excess of bare contacts above two at every omitted vertex. For an ordinary local set, the respective lower bounds at ranks nine through twelve are $52,63,74,84$. Every independent thirteen-set has $W(I)\ge95$. [Rank nine](Order67NineAnchorVerifiedFloor.lean) · [Rank ten](Order67TenAnchorVerifiedFloor.lean) · [Rank eleven](Order67ElevenAnchorVerifiedFloor.lean) · [Rank twelve](Order67TwelveAnchorFloor.lean) · [Rank thirteen](Order67AtMostTwoHighVerifiedFloors.lean)

Let $I$ have size $r$ and choose $j$ highs. If all chosen highs have at most $s$ spokes, then $W(I)\le5r+22+(s-7)j$. Mark one omitted high $u$, let $q$ be a lower bound on the number of its bare low neighbors in $I$, and set

$$\delta=\sum_{v\in I\cap H}(s-c(v)),\qquad
\sigma=\sum_{w\in H\setminus (I\cup\{u\})}(2-e(w))_+,$$

where $e(w)$ is the number of bare contacts from $w$ to the chosen highs. The marked cap and its consequence for any applicable floor $F$ are

$$W(I)+\delta+\sigma\le A_s(r,j,q):=5r+22+(s-7)j-q,
\qquad \sum_{w\in H\setminus(I\cup\{u\})}e(w)\ge2(10-j)-\sigma.$$

With $S=\sum_{v\in I\cap H}c(v)$, the same cap before introducing $s$ gives $S\ge F-5r-22+7j+q$. A separate raw cap is $W(I)\le 5(r-j)+\sum_{v\in I\cap H}b(v)-(t-2)_+$ if the omitted center has at least $t$ total bare neighbors in $I$. These are bounds on the same effective sum. [Bare packing](Order67BarePacking.lean)

Each ordinary enlargement gains one vertex, loses at most one old vertex, and introduces at most two new highs. After $m$ enlargements, a row starting with $j_0$ highs has at most $j_0+2m$ highs, and equality retains every initial high. In particular, a chain starting at a bare neighborhood retains at least $b(u)-m$ total bare neighbors at each stage and excludes $u$ whenever one remains. The same observation applies to any specified initial bare low subset. A chain terminates at an ordinary local row by rank thirteen. In the following arguments a cap below the appropriate floor excludes locality, so the chain must continue. [Ordinary enlargement](Order67OrdinaryEnlargement.lean) · [Retained spokes](Order67TenHighTwelveSpokes.lean)

## At most nine spokes

A maximum thirteen-set chooses at least four highs, since its raw cap at width at most three is 89. A low twelve-set would be ordinary local, since one enlargement would reach thirteen with at most two highs. Its raw cap of 60 forbids that. Thus $c\le11$.

A bare low eleven has raw cap 55. Its twelve successor has $j\le2$ and raw cap 76. Its thirteen successor has $j\le4$ and $q\ge9$, so $A_{11}\le94$. This gives $c\le10$. If a ten-spoke high has a bare high neighbor, the ten bare lows and that neighbor form an independent eleven-set of width one and raw cap 63. Its twelve and thirteen successors have width bounds $3,5$ and retention bounds $9,8$. Their marked caps with $s=10$ are 82 and 94. Hence a ten-spoke high has no bare high neighbors and has $b=c=10$.

At a high of bare degree 13, its bare neighborhood selects no ten-spoke high and contains $c$ bare lows and $13-c$ highs. Its cap with $s=9$ is $113-3c$, so $c\le6$. A nine-spoke high of bare degree 12 has a bare twelve with $j=3,q=9$ and cap 79 with $s=9$. Its thirteen successor has $j\le5,q\ge8$, giving cap 94 even with $s=10$. In particular $d\le2$ at nine spokes. At eight and seven spokes the grade-13 exclusion gives $d\le4$ and $d\le5$ respectively.

Now start a chain at a bare low ten. The initial raw cap is 50, and the eleven successor has raw cap at most 71. At rank twelve, $j\le4,q\ge8$ gives $A_{10}\le86$. If the row meets floor 84 it has width four and $\delta\le2$, so at least two chosen highs have $b=c=10$. Its raw sum is at most $40+20+26=86$ and the center costs at least six, excluding locality. At thirteen, $j\le6,q\ge7$. Width at most four has cap 92. Width five needs equality at 95, with all five selected highs of ten spokes, but they supply no crossings to the unmarked omissions. At width six the slack is at most three. The chosen high degrees sum to at most $2\delta$ by the bounds for $c=10,9,8,7$, while the four unmarked omissions need at least $5+\delta$ crossings. Thus $c\le9$ globally.

## Nine-spoke highs have no bare high neighbors

A nine-spoke high of bare grade 11 gives a bare eleven with $j=2,q=9$. Its successive caps with $s=9$ are 72, 82 and 92, from the width bounds $2,4,6$ and retention bounds $9,8,7$. Together with the previous grade bounds this gives $b\le10$ at nine spokes.

Suppose a nine-spoke high has bare grade 10. Its bare ten has width one and raw cap 58. The eleven successor has $j\le3,q\ge8$ and cap 75. Reaching 74 requires width three and selected spokes at least eight. The selected grades are at most 12 by the grade-13 restriction, so its raw sum is at most 76 and the center costs at least six. The twelve successor has $j\le5,q\ge7$ and cap 85. To reach 84 it must choose five highs with $\delta\le1$. The selected high degrees sum to at most eight, from at most one degree-four eight-spoke high and degree at most one at all other choices. The five unmarked omissions need at least nine crossings.

The thirteen successor has $j\le7,q\ge6$. Reaching 95 requires equality with $j=7,q=6,\delta=\sigma=0$. In particular all seven choices have nine spokes, and their width gains retain the initial bare high neighbor. The three unmarked omissions each receive at least two bare high contacts, so they have fewer than nine spokes. Some selected nine-spoke high has a bare neighbor among these omissions, making it a grade-10 nine-spoke high. Applying the same argument with that high as center forces its unique bare high neighbor to have nine spokes, a contradiction. Thus $b=c=9$ at every nine-spoke high.

## A grade and spoke bound

The bare neighborhood of a grade-13 high now contains no nine-spoke high. With $s=8$ and $q=13-j$, its cap is $74+2j\le94$. Thus $b\le12$ globally.

Once nine-spoke highs have no bare high neighbors, a chain from any bare neighborhood selects at most $2m$ nine-spoke highs after $m$ moves. If it selects $k$ nine-spoke highs, its marked cap is at most $A_8+k$.

For a grade-12 high with $c\ge6$, the bare twelve cap is $94-2c\le82$. Its thirteen successor has $j\le14-c$, $q\ge c-1$, and at most two nine-spoke highs, so its cap is $104-2c\le92$. Thus $b\le11$ for $c\ge6$. At $(b,c)=(11,8)$ the bare eleven and its successors have width bounds $3,5,7$, retention bounds $8,7,6$, and nine-spoke bounds $0,2,4$. The respective caps are $72,82,92$, giving $b\le10$ at eight spokes.

At $(b,c)=(11,7)$ the bare eleven has width four, retains seven spokes, and has cap 74. Equality would choose four eight-spoke highs and require twelve bare crossings to the other omitted highs. The four chosen highs have $d\le2$ and each already sees the center, leaving at most four crossings. The twelve successor has $j\le6,q\ge6$ and at most two nine-spoke choices. Its cap of 84 is attained only with width six, two nine-spoke choices, and four eight-spoke choices. These bounds give raw sum at most $30+18+40=88$, and retention of at least ten total bare neighbors costs eight at the center. Its thirteen successor has $j\le8,q\ge5$ and at most four nine-spoke choices, giving cap 94. Thus $b\le10$ at seven spokes as well.

The resulting bounds are

| $c$ | Upper bound for $b$ |
|---|---:|
| $0$ through $5$ | 12 |
| 6 | 11 |
| 7, 8 | 10 |
| 9 | 9 |

They imply $b+c\le18$ and $d\le2(9-c)$. Equality in either inequality occurs only at $(b,c)=(10,8)$ or $(9,9)$.

## A grade-ten eight-spoke high forces exactly five nine-spoke highs

Let $x$ have $(b,c)=(10,8)$. Its bare ten has $j=2$ and raw sum at most 64, with centered excess at least eight. The eleven and twelve successors retain at least $9,8$ total bare neighbors, have $q\ge7,6$, and have widths at most $4,6$. If either is local, combine the marked lower bound on $S$ with $b+c\le18$ in the centered raw cap. The eleven then has $W\le51+6j-q\le68$, and the twelve has $W\le52+6j-q\le82$. Hence the chain reaches thirteen.

For this thirteen successor use $s=9$. We have $j\le8$ and $q\ge5$. At $j\le7$, the slack is at most one and the unmarked omissions require at least $5+\delta$ crossings, while the chosen high degrees sum to at most $2\delta$. This is impossible. At $j=8$ we have $q=5$ and $\delta+\sigma\le3$. Both old high neighbors of $x$ are retained by full high gain, so two of the selected high degree incidences already go to $x$. There are two other omitted highs and they need at least $1+\delta$ crossings. Consequently $1+\delta\le2\delta-2$, forcing $\delta=3$ and equality in the selected degree bound. Exactly three chosen highs are $(10,8)$ and the other five are $(9,9)$. Each of the two unmarked omitted highs receives two bare contacts, so neither has nine spokes. The center has eight spokes. Therefore the graph has exactly five nine-spoke highs.

## At most eight spokes

Start a chain at the nine bare low neighbors of a hypothetical nine-spoke high. Its initial row has raw cap 45. The ten successor has $j\le2$ and $q\ge8$, yielding raw cap 64 and centered excess at least six. For a local eleven or twelve, use the marked lower bound on $S$ and $b+c\le18$. In both cases the centered raw bound gives

$$W\le 60+6j-2q.$$

At eleven, $j\le4,q\ge7$ gives at most 70. At twelve, $j\le6,q\ge6$ gives at most 84. Equality at twelve requires $j=q=6$, $S=50$, and equality in $b+c\le18$ on every chosen high. The six chosen highs are four $(10,8)$ and two $(9,9)$. With $s=9$ the selected deficit is four, spending the entire marked allowance. Each of the four unmarked omissions must receive two bare high contacts, so none has nine spokes. Counting the center gives exactly three nine-spoke highs, contrary to the preceding implication from a $(10,8)$ high.

The thirteen successor has $j\le8,q\ge5$. Width at most seven fails by the same crossing comparison $5+\delta>2\delta$ with slack at most one. At width eight, $q=5$ and $\delta+\sigma\le3$. It selects at least five nine-spoke highs, so the graph has at least six including the center. Therefore no $(10,8)$ high exists. A chosen eight-spoke high now supplies at most one crossing. Each chosen high with at most seven spokes can supply at most two to the two unmarked omitted highs. The chosen highs' total supply to those two omissions is therefore at most $\delta$, while they need at least $1+\delta$. This gives $c\le8$.

## At eight spokes there are no bare high neighbors

Every thirteen-set selects at least eight eight-spoke highs. Indeed its unmarked cap is at most $87+k$, where $k$ counts its chosen eight-spoke highs. Write $a\ge8$ for their total number. At any omitted center, a thirteen-set retaining $q\ge3$ bare low neighbors has cap $87+j-q\le94$, since $j\le10$. This forbids such retention at rank thirteen.

For an eight-spoke high of grade ten, its bare ten has width two and effective upper bound 56 by raw and centered excess. Its eleven successor has $j\le4,q\ge7$ and cap 74. Equality needs four eight-spoke choices, each of bare degree at most ten by the previous reductions. The raw sum is then at most 75, with centered excess at least five. The twelve successor has $j\le6,q\ge6$ and cap 82. The thirteen successor would retain at least five. Thus $b\le9$ at eight spokes.

Fix an eight-spoke high $u$. At a row choosing $k$ eight-spoke highs and retaining $q$ of its bare lows, the marked cap improves to

$$W\le5r+23-a+2k-q.$$

Each chosen high below eight spokes saves at least one from $A_8$, and each of the $a-1-k$ other omitted eight-spoke highs has $d\le1$ and costs a further unit of shortage. If $u$ has a bare high neighbor $v$, its eight bare lows together with $v$ form an independent nine-set of raw cap 52 and centered excess at least six. Its ten successor has $j\le3,q\ge7$. The improved marked cap is at most 62 for $k\le2$, and when $k=3$ the raw cap is $35+27=62$. The eleven successor has $j\le5,q\ge6$. Its marked cap is at most 72 for $k\le4$, and when $k=5$ the sum is at most $30+45-4=71$ after centered excess.

The twelve successor is ordinary local because one more move would retain at least four bare lows at thirteen. It has $j\le7,q\ge5$, so reaching 84 requires $a=8$, $k=j=7$, and $q=5$. Full high growth retains $v$, which is therefore eight-spoke. When $a=8$ all eight such highs occur in every maximum thirteen-set and are ordinary independent. This contradicts the bare edge $uv$. Thus every eight-spoke high has no bare high neighbors.

## Final bare low eight

Take the bare low eight of any eight-spoke high. Its ordinary excess at the center is at least six, above the local allowance $17\cdot8-2\cdot67=2$. It is thus nonlocal. A subsequent row after $m$ enlargements has rank $8+m$, width at most $2m$, and retains at least $8-m$ bare lows. Put $g=11-a\le3$ and let the row choose $k$ eight-spoke and $h$ other highs. Only the $h$ chosen and $g-h$ other highs can contribute crossings. The marked cap is

$$W\le5(8+m)+3k+2h+(g-h)\min(2,h)-(q-2).$$

For $h=0,1,2,3$ we have $2h+(g-h)\min(2,h)\le3h+1$. Using $k+h\le2m$ and $q\ge8-m$, the cap is $35+12m$. For $m=1,2,3,4$ this gives $47,59,71,83$, below each ordinary local floor. At $m=5$ the thirteen-set retains at least three bare lows of the omitted center, which was already excluded. This contradiction rules out ordinary independence thirteen with exactly eleven highs.

Lean obtains the same four caps from the raw degree sum. The eight-spoke highs have grade eight. Any other high can have grade nine only if it is bare to both other non-eight-spoke highs, so at most one grade-nine high can belong to an independent set. Thus its raw sum is at most $5(8+m)+3(k+h)+1$. The center contributes excess at least $6-m$. [Checked terminal](Order67ElevenHighThirteenRawTerminal.lean)

## Lean replay

The public theorem is `Erdos151.Order67.transversal_le_53_of_eleven_highs_of_independence_thirteen`. Its axiom audit reports `propext`, `Classical.choice`, and `Quot.sound` in Lean 4.33.1 with the pinned Mathlib. The final source has SHA-256 `58fe05d000cafe96203908fd0b51a47be5a120d206c5830337827ae34fe120f9` over UTF-8 with LF endings. [Public theorem](Order67ElevenHighThirteenComplete.lean) · [Toolchain pins](Erdos%20151%20Research%20Results.md)

After the [local floor modules](#contact-bounds-and-enlargement) and shared ten-high modules [TwelveInitial](Order67TenHighTwelveInitial.lean) and [TwelveGradeCaps](Order67TenHighTwelveGradeCaps.lean), build the modules prefixed `Order67ElevenHighThirteen` in the order `Initial`, `Nine`, `AfterNine`, `Reroot`, `EightSpokes`, `Finish`, `Isolation`, `RawTerminal`, and `Complete`.

The marked cap is a singleton specialization of `bare_packing_marked_cap`, canceling `bareDegree_sum_eq_effective_add_excess`. Its crossing inequality follows by summing $2\le e+(2-e)_+$. `spoke_sum_add_shortfall` can collect the selected deficits. The specialization in `TenHighThirteen.Context.marked_spoke_budget` serves as a template, with the number of highs kept explicit for this branch. [Bare packing](Order67BarePacking.lean) · [Marked budget template](Order67TenHighThirteenRigidity.lean) · [Spoke deficits](Order67TenHighTwelveSpokes.lean)

The formal checks use `exists_ordinary_local_after_enlargements`, `enlargement_chain_bounds`, and `enlargement_chain_high_count` for each chain and its equality cases. The proof that the last bare low eight is nonlocal uses `ordinary_local_deficit_private_excess_bound` with no pure anchors charged. The terminal argument uses the absence of bare high neighbors at eight spokes. [Enlargement](Order67OrdinaryEnlargement.lean) · [Local excess](Order67OrdinaryTerminalBudget.lean)
