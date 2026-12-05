# Eleven highs at ordinary independence ten

Let $G$ be a $K_4$-free graph on 67 vertices with ordinary independence ten, exactly eleven highs, and no safe fourteen-set. Write $b$ for bare degree, $c$ for the number of bare low neighbors, and $\ell$ for ordinary low degree. For an independent set of rank $r$ and high width $j$, let $W$ be the sum of bare contacts at omitted vertices, capped at two per vertex. Local independent sets of ranks nine and ten have $W\ge52$ and $W\ge63$ respectively. [Checked floors](Order67ElevenHighThirteenInitial.lean) · [Earlier written proof](<Erdos 151 Order 67 Proof.md#closing-ordinary-independence-ten>)

## At most seven spokes

An independent low nine fails the rank-nine floor if local. Any enlargement to rank ten has width at most two and raw cap 60. Thus low independence is at most eight and every high has $c\le8$. A grade-ten bare neighborhood is maximum, so every ordinary neighbor of its center is bare. Its bare sum after the centered loss bounds $c$ by five. [Initial bounds](Order67ElevenHighTenInitial.lean)

If an eight-spoke high has any ordinary neighbor outside its bare low eight, adjoining it gives an independent nine-set of width at most one. A local nine has raw cap 50, and a ten successor retains at least seven bare lows with width at most three, giving centered cap 60. Every eight-spoke high is therefore pure of ordinary degree eight and isolated among the highs.

These bounds give $b+c\le16$. The bare nine of a $(9,7)$ high fails the rank-nine floor. An enlargement to ten has width at most four and keeps at least six low bare neighbors and eight bare neighbors in all. Combining the raw budget and the marked spoke budget gives

$$2W+q+(p-2)\le10r+22+4j,$$

where $q$ counts retained low bare neighbors and $p$ counts all bare contacts at the center. The rank-ten floor forces equality, including $b+c=16$ at all four chosen highs. Each then has bare degree at most nine, since grade ten has at most five spokes. The centered raw cap is at most $30+36-6=60$. This rules out $(9,7)$, leaving $b+c\le15$ away from the eight-spoke highs. The isolated-eight chain from independence eleven and twelve now rules out every eight-spoke high at independence ten. [Grade-seven reduction](Order67ElevenHighTenEightExit.lean) · [Checked seven-spoke cap](Order67ElevenHighTenGradeBounds.lean)

## Grade nine and grade ten

At grade nine, two nonadjacent nonbare ordinary neighbors could join the bare neighborhood to form an independent eleven-set. The nonbare ordinary neighbors are therefore a clique, of size at most two by $K_4$-freeness. Together with purity at grade ten, this gives ordinary degree at most eleven at either grade. [Ordinary degree bound](Order67ElevenHighTenGradeBounds.lean)

Suppose a seven-spoke high $v$ is bare adjacent to a high $u$ of grade nine or ten. Let $A$ be the independent eight-set consisting of $u$ and the seven bare lows of $v$. The combined bound excludes every ten-set with at most four highs and at least six retained lows, or with at least five retained lows and a high bare contact at $v$. It follows that $A$ dominates, its low portions of private fibers are cliques, and each mixed private pair is adjacent. No private fiber contains an independent triple. For a fiber with $h$ high private outsiders the total size $f$ satisfies $5f\le10+3h$. The ordinary degree sum at $A$ is at most 102, and $v$ contributes six units of excess. The ordinary private count is then at least 22, whereas the fiber weights allow at most 21. Thus no such bare edge exists. A grade-ten high would need a seven-spoke high neighbor in its bare ten-set to reach floor 63, so grade ten is excluded. [Checked neighbor and grade bounds](Order67ElevenHighTenSevenNeighbor.lean)

## The six-spoke cap

At $(b,c)=(9,6)$ the saturated ten-row profile from independence eleven applies. It selects four $(9,6)$ highs and a $(8,7)$ high and keeps all three old high bare neighbors. The seven-spoke neighbor exclusion forces the high bare neighbors of each $(9,6)$ high to remain in that class. The selected $(8,7)$ high has a bare high neighbor outside the row and distinct from the center. This neighbor receives just one high bare contact, whereas the saturated marked budget requires at least two. Thus $(9,6)$ is excluded. The retained low-eight chain already checked for independence eleven now eliminates every seven-spoke high. [Saturated profile](Order67ElevenHighElevenNoFourSpokeTen.lean) · [Six-spoke cap](Order67ElevenHighTenSixBounds.lean)

## Excluding five spokes at grade nine

With $c\le6$ and $b\le9$, a maximum ten-set selects at least four highs. If it retains five low bare neighbors of an omitted high, the marked cap forces width four and six spokes at all four chosen highs. Their grades are at most eight, so the raw cap is 62. Retaining four lows forces width five, and every selected high lacks a bare edge to the center. A row of width four retaining three lows would select two $(9,5)$ highs and two $(8,6)$ highs. [Retained-row bounds](Order67ElevenHighTenRetainedDegree.lean)

These bounds imply purity at bare grade nine with three, four or five spokes, and give ordinary low degree at most five at grade nine and at most eight at grade eight. Equality at grade eight requires six spokes and ordinary degree at most ten. A $(9,5)$ high has a local bare nine with four high anchors. If $p$ of them are grade-nine highs with at least three spokes, each is pure and the ordinary degree and private-fiber budgets require ordinary low degree sum at least $24+p$. The raw bound and this ordinary bound force two grade-nine anchors and two grade-eight anchors. The grade-eight anchors have ordinary low degree eight, and the ordinary deficit budget forces $p=0$. Both grade-nine anchors therefore have at most two spokes and are bare to all seven omitted highs. A grade-eight anchor has six spokes and sends a further bare high contact away from the center. The recipient then has at least three bare contacts, contradicting the tight centered excess bound. [Five-spoke exclusion](Order67ElevenHighTenNineFive.lean)

## Six-spoke geometry and the final split

The exclusion of $(9,5)$ removes every width-four ten-set retaining three low bare neighbors. A low eight retaining five low bare neighbors of an omitted high must enlarge by the ordinary excess bound. Its nine-set successor has at most two highs and retains at least four lows, which fails the local rank-nine bound and the rank-ten extension test.

If a six-spoke high $u$ exists, let $C$ be its bare low six. A low eight retaining five $C$ is impossible, so each private low fiber of $C$ has size at most five and contains no independent triple. The low outsiders $U$ missing $C$ form a clique of size $k\le3$. Write $P$ for the private low count. The low-incidence bound leaves at most $P+2k-28$ ordinary contacts from $C$ to highs other than $u$. A vertex $x\in U$ has at most two nonneighbors in each private fiber, hence at most $26-P-k$ ordinary high neighbors. Together these bounds leave at most $k-2\le1$ other highs meeting $C+x$. An independent triple of highs missing $C+x$ gives a forbidden ten-set retaining six spokes, so $U$ is empty. [Checked fiber geometry](Order67ElevenHighTenSixGeometry.lean)

Consequently there are at least 28 private lows, and the set $X$ of other highs meeting $C$ has size at most two. Among the remaining highs $W=H\setminus(X\cup\{u\})$, every nonadjacent pair has ordinary low degree sum at least 16. This comes from at most two common nonneighbors in every private low fiber. The graph on $W$ has independence at most three. A bare-degree-nine high in $W$ would have to be adjacent to all other vertices of $W$, because its ordinary low degree is at most four while the others have at most eleven. Its high edges are bare, so its high neighbors are independent, a contradiction. A grade-nine high in $X$ has no ordinary edge to $u$. It needs at least five bare high neighbors and has at most one in $X$ and three in $W$. Thus the six-spoke branch has $b\le8$. [Grade-eight reduction](Order67ElevenHighTenSixBranch.lean)

A possible $(8,6)$ high is pure by the retained-neighborhood floor. Its bare eight has six low anchors and two high anchors. Private-fiber weights force at least seven high private outsiders into low slots and force all eight anchors to have ordinary degree thirteen. The two high anchors therefore have bare degree at most seven. A subsequent private-pair swap fails its centered rank-nine floor, forcing the bare eight to be local despite its excess of six. This excludes $(8,6)$. [Grade-eight six-spoke exclusion](Order67ElevenHighTenEightSix.lean)

The resulting cap $b+c\le13$ forbids rank ten retaining at least three lows. The bare seven of a $(7,6)$ high cannot enlarge inside the set of 56 lows and its one high bare neighbor, by the retained rank-eight and rank-nine tests. Its induced private fibers are then cliques. They permit at most fourteen private outsiders, but the fifty ordinary outsiders and the degree budget require at least sixteen. Thus every six-spoke high has bare degree six. [Grade-seven six-spoke exclusion](Order67ElevenHighTenSevenSix.lean)

The final maximum ten-set therefore has five highs, four of grade eight and one of grade six. Each grade-eight high has ordinary low degree at most seven, so an independent set contains at most one such high in $W$, by the pair lower bound of 16. At most two more lie outside $W$ and are distinct from $u$, which has grade six. This contradicts the four required grade-eight highs. [Final row](Order67ElevenHighTenFinalRow.lean)

If every high has at most five spokes, every maximum ten-set has exactly four highs. A grade-nine center would have a local bare nine and three or four retained low spokes, so the high width $j$ of the bare nine is five or six. For each of its five-spoke high neighbors, with $k$ bare contacts away from the center among omitted highs, low extensions and pair or triple insertions give $\ell+2k\le10$. Other selected highs obey $\ell+2k\le10+6(5-c)$. The shortage identity gives $\sum k+\text{shortage}\ge2(10-j)$, and the marked cap bounds the selected spoke deficit plus the shortage by one. This puts the ordinary low-degree sum at most $14j-34$, against the ordinary lower bound $14j-32$. Thus grade nine is impossible, and the required width-four maximum ten-set has raw cap 62. [At most five spokes](Order67ElevenHighTenFiveExit.lean)

## Lean replay

The public theorem is `Erdos151.Order67.transversal_le_53_of_eleven_highs_of_independence_ten`. Its axiom audit reports `propext`, `Classical.choice` and `Quot.sound`. The final source has SHA-256 `051989a8d40a34416732dee025d9afb87ffe2b9e564711620799fd640137d710` over UTF-8 with LF endings. [Full graph theorem](Order67ElevenHighTenComplete.lean)

Use Lean 4.33.1 with the pinned Mathlib and the existing order-67 dependencies on `LEAN_PATH`. Rebuild `Order67ElevenHighElevenNoFourSpokeTen`, `Order67ElevenHighElevenLowSeven` and `Order67ElevenHighElevenSevenExit` before building these modules in order. Each has the prefix `Order67ElevenHighTen`. [Toolchain pins](Erdos%20151%20Research%20Results.md)

1. Initial, EightExit, GradeBounds and SevenNeighbor
2. RetainedDegree, SixSpokes and SixBounds
3. NineFive, SixGeometry and SixBranch
4. EightSix, SevenSix, FiveExit and FinalRow
5. Complete
