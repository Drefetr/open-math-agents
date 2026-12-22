# Eight highs at ordinary independence nine

Suppose a $K_4$-free graph on 67 vertices has no safe fourteen-set, ordinary independence nine and exactly eight highs. Write $b(u)$ for bare degree and $c(u)$ for bare low degree. There are 59 lows. Each bare neighborhood is ordinary independent, so $b\le9$. The local nine floor is 52. The checked seven-low enlargement gives $c\le6$ because there are at least 57 lows. [Six-low-spoke bound](Order67SevenLowSpokes.lean) · [Nine-anchor floor](Order67NineAnchorVerifiedFloor.lean)

For a nine-set with $j$ highs, the effective cap using $c\le6$ is $61-j$. Subtract each retained bare low contact at a marked omitted high and any chosen high's shortfall from six spokes. Every unmarked omitted high contributes at most its bare contacts to selected highs, capped at two. Thus equality in the cap forces all chosen highs to have six low spokes and all unmarked omitted highs to have at least two bare contacts to chosen highs. [Marked contact inequality](Order67BarePacking.lean)

## Excluding grade nine

If $b(u)=9$, its bare nine selects exactly $t$ of the highs and retains $9-t$ bare lows at $u$. Its effective cap is $61-t-(9-t)=52$. All selected highs have $c=6$, and each of the $7-t$ omitted highs other than $u$ receives at least two bare contacts. Each selected high can have at most two bare high neighbors besides $u$, giving $t\ge4$. The same bound applies at every grade-nine high. A selected grade-nine high would have $c=6$ and only three bare high neighbors, impossible. Thus all selected highs have $b\le8$ and each has at most one bare high neighbor besides $u$. This strengthens the crossing count to $t\ge5$.

Every ordinary neighbor of $u$ is bare. An additional ordinary neighbor would miss the entire bare neighborhood because otherwise it would close a triangle on a bare edge at $u$. It could then extend a maximum nine. In particular $u$ has ordinary degree nine and all its high neighbors are the $t$ bare ones.

Choose a bare high neighbor $p$ of $u$, and let $C$ be the six bare low neighbors of $p$. Put $K=L\cup\{u\}$, with $L$ the lows. The set $A=C\cup\{u\}$ is ordinary independent, since a contact between $u$ and $C$ would be in a triangle with the bare edge $up$. The graph on $K$ has independence at most eight, since a nine there has at most one high and raw cap 49.

There is an enlargement of $A$ within $K$ retaining $u$. Otherwise $A$ dominates $K$ and the ordinary private fiber of every low anchor in $A$ is a clique of size at most two. Any failure gives an append or pair swap keeping $u$. The private fiber at $u$ has size at most its degree $9-t\le4$ in $K$. Hence there are at most 16 ordinarily unique outsiders. But $A$ has 53 outsiders and its degree sum within $K$ is at most $6\cdot12+9-t\le76$, since every member of $C$ is adjacent to $p$ outside $K$. Domination requires at least $106-76=30$ unique outsiders.

The resulting eight-set $J$ in $K$ retains $u$ and at least five neighbors from $C$. Every omitted high meets $J$. Appending an omitted high that missed it would give a nine of raw cap at most 53, with excess at least four at $p$ from the retained $u$ and five lows. In particular the $7-t$ highs missed by $u$ must meet the low part of $J$. These contacts, distinct from the five contacts to $p$ from the retained lows, give the rank-eight degree sum bound

$$
\sum_{x\in J}d_K(x)\le 7\cdot13-5-(7-t)+(9-t)=88.
$$

The same sum is at least 89. Indeed $J$ is maximum in $K$, so each ordinary private fiber has at most two members and the fiber at $u$ has at most one because its neighbors in $K$ are ordinary independent. The 52 outsiders in $K$ require at least $104-15=89$ contacts. This excludes grade nine.

## Excluding grade eight

If $b(u)=8$, its additional ordinary neighbors all miss its bare eight. They form a clique, since two nonadjacent additional neighbors would extend the bare eight to an independent ten. Its link is triangle-free, so there are at most two additional neighbors and $d_G(u)\le10$.

Suppose $p$ is a bare high neighbor of $u$ with $c(p)=6$. Define $C,K,A$ as in the grade-nine argument. The same retained-$u$ enlargement exists. Otherwise $A$ dominates $K$, its six low private fibers each have at most two members and the private fiber at $u$ has at most $d_K(u)\le8$ members, so at most 20 outsiders are unique. The degree sum is at most $6\cdot12+8=80$, and the 53 dominated outsiders require at least 26 unique outsiders.

Let $J$ be the resulting eight in $K$ keeping $u$ and at least five from $C$. Every omitted high meets every eight in $K$ because an appended high would give a nine of width at most two with raw cap at most 51. Let $t$ be the number of bare high neighbors of $u$ and $e_L,e_H$ its numbers of additional ordinary low and high neighbors. The degree sum of $J$ inside $K$ is at most

$$
7\cdot13-5-(7-t-e_H)+(8-t)+e_L=87+e_H+e_L\le89.
$$

Hence at least 15 of the 52 outsiders in $K$ are ordinarily unique. The degree sum in $K$ is at least 88 by its private capacity of 16, while the ambient degree sum of $J$ is at most $7\cdot13+10=101$. The seven omitted highs together have at most 13 ordinary contacts to $J$. The high $p$ has at least six, and each other omitted high has at least one. Thus at least five of those six highs have a sole contact.

A singleton high cannot attach at a full private fiber of $J$ in $K$. Each of its two private holders can replace the anchor to make an independent eight in $K$, and that eight must still meet the singleton high. The high must then see both adjacent holders, giving a four-clique. All singleton highs must attach to the one deficient fiber, of size one, or none can attach if every fiber is full. They all see its one holder by the same rotation. Therefore the singleton highs are mutually nonadjacent, since an edge would give a four-clique with the anchor and holder. Three of them can replace the anchor to make an independent ten. This contradiction shows that a grade-eight high has no bare high neighbor with six low spokes.

The bare eight at a grade-eight high $u$ is ordinary nonlocal because $u$ alone produces six excess units, above the allowance of two. Its successor nine retains at least seven bare neighbors. If it chooses $j$ highs and retains $q$ bare lows and $r$ bare highs at $u$, then $j\ge3$ by the raw cap with $b\le8$, and $q+r\ge7$. Each of the $r$ retained highs has $c\le5$. The marked effective cap is $61-j-q-r\le54-j\le51$. This excludes grade eight.

## Pair avoidance at grades six and seven

Let $u,v$ be distinct highs. If $u$ has at least three bare lows and $uv$ is nonbare, choose six bare neighbors $C$ of $u$ avoiding $v$, using as many lows as possible. Set $t=|C\cap H|\le3$. If $c(u)=6$, choose all six lows, even if $uv$ is bare. Suppose no maximum nine omits both highs, so the graph $K=G-\{u,v\}$ has independence at most eight.

Any independent eight $J$ in $K$ is ordinary local there. Its ordinary excess within $K$ plus its contacts to $u,v$ is at most six. Thus an eight retaining six bare neighbors of $u$ must miss $v$. The same is true for an eight retaining five and obtained by swapping an anchor of $C$ for a private triple, because the discarded anchor contributes an ordinary excess unit within $K$. In each case appending $v$ gives a maximum nine. Its effective sum is at most the raw cap $45+2j$ less at least four or three units at $u$, respectively. [Same deficit calculation for seven highs](Order67SevenHighPairAvoidance.lean)

- For $t=0$, a nonadjacent unhit pair of any types would give an eight retaining six, and a private triple of any types would give an eight retaining five. After appending $v$ the widths are at most three and four, respectively. Both caps fail floor 52. The unhit outsiders thus form a clique of size at most three, so at least 56 outsiders meet $C$. With at most 72 contacts, there are at least 40 unique outsiders. Some private fiber has an independent triple.
- For $t=1$, use arbitrary unhit pairs, with appended width at most four, and private triples of lows. At least 56 outsiders altogether and at least 51 low outsiders meet $C$. The contact count forces at least $56+51-72=35$ unique low outsiders. A private low triple gives an appended nine of width at most two and fails the floor.
- For $t=2,3$, use only unhit low pairs and private low triples. In either case the appended nine uses at most four highs. At least $50+t$ low outsiders meet $C$, so at least $28+2t>30$ are unique. A private low triple again exists.

Every private fiber is triangle-free as a subset of an anchor link, so six of its vertices contain an independent triple. This proves simultaneous avoidance for the stated pairs. Individual avoidance follows from six independent bare neighbors. [Checked individual avoidance](Order67AtMostFourHighVerifiedFloors.lean)

## Finite projection on the bare high graph

Write $B$ for the triangle-free bare high graph, $d(x)$ for its degree, and $c(x)$ for its low spokes. Each $b(x)=c(x)+d(x)$ is six or seven. A maximum nine has an independent high subset $X$ of width $j\ge4$. If $e_y=|N_B(y)\cap X|$, then it must pass the effective cap test

$$
5(9-j)+\sum_{x\in X}c(x)+\sum_{y\notin X}\min(2,e_y)\ge52.
$$

In addition to the singleton and pair avoidance above, a grade-seven high $u$ requires a maximum nine retaining at least five of its bare neighbors. Its bare seven is nonlocal because an ordinary local seven would require $17\cdot7\ge134$. Its eight successor retains at least six and is nonlocal by centered excess. After a second enlargement the maximum nine omits $u$, loses at most two old high neighbors and gains at most four new highs. Thus $d(u)-e_u\le2$ and $j-e_u\le4$. It retains at least $q=\max(0,5-e_u)$ bare low neighbors, so $q\le\min(c(u),9-j)$. Its raw cap less centered excess is $5(9-j)+\sum_{x\in X}b(x)-(e_u+q-2)$. Its marked effective cap is the displayed effective cap with $\min(2,e_u)$ replaced by $2-q$. Both must reach 52.

The 410 rows of the checked order-eight triangle-free atlas give 21 surviving graphs under singleton and pair avoidance when $c$ is replaced by its upper bound $\min(6,7-d)$ and pair tests use only nonedges with an endpoint of degree at most three. For these 21 graphs, enumerate the exact degree assignments $6\le c+d\le7$. Singleton and pair avoidance leave 71 assignments. The retained-neighborhood tests at grade seven exclude them all. Lean checks the 410 rows and all 21 colored certificates, with 45 leaves in the colored trees. [Order-eight atlas](Order67TriangleFreeAtlasEightLevel8.lean) · [Certificate checker](Order67EightHighCutCore.lean) · [Finite exclusion](Order67EightHighCut.lean) · [Graph-level proof](Order67EightHighNine.lean)

Run `python Order67EightHighCutCheck.py --check` to regenerate the expected certificates in memory and compare them with the checked sources. With the repository's Lean 4.33.1 environment, build `Order67EightHighCutCore`, the seven `Order67EightHighCutRows` modules and the four `Order67EightHighCutColoredNN` modules before the colored and finite aggregates. Each shard checks its assertions with `decide +kernel`. The graph-level composition imports the grade bounds, finite exclusion, and physical projection. Its axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`. [Certificate generator](Order67EightHighCutCheck.py) · [Grade bounds](Order67EightHighNineGrades.lean) · [Physical projection](Order67EightHighCutPhysical.lean)
