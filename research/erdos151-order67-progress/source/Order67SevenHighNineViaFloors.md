# Seven highs at ordinary independence nine

Suppose that a $K_4$-free graph on 67 vertices has no safe fourteen-set, ordinary independence nine, and exactly seven high vertices. Let $b(u)$ be the bare degree of $u$ and $c(u)$ its number of bare low neighbors. We use the checked effective floor 52 for every maximum nine. [Nine-anchor floor](Order67NineAnchorVerifiedFloor.lean)

## At most six bare low neighbors

If a high $u$ had a bare low seven, each of its seven anchors would have at most twelve ordinary neighbors in the low graph. Their low degree sum would be at most 84, whereas an ordinary local low seven on the 60 lows requires at least $2(60-7)-14=92$. It therefore enlarges within the lows, retaining at least six bare neighbors of $u$.

The resulting low eight is not ordinary local in the full graph. Its centered bare excess is at least four, above the ordinary allowance of two at rank eight. Its nine-set successor chooses at most two highs and retains at least five bare low neighbors of $u$. Its raw cap 53 loses at least three at $u$, below the effective floor 52. Therefore every high has at most six bare low neighbors. The same argument works with as few as 57 lows. [Checked six-spoke bound](Order67SevenLowSpokes.lean)

## At most seven bare neighbors

If a nine-set chooses $j$ highs and omits a high $u$ with $q$ bare contacts from chosen lows, its effective sum is at most $59-j-q$. This charges the chosen low contacts to $u$ against the budget and counts at most two chosen-high contacts at every omitted high. Thus the nine-set can retain at most seven bare neighbors of $u$. In particular no grade-nine high remains. [Contact inequality](Order67BarePacking.lean)

Suppose $b(u)=8$, and write $A=N_b(u)$. An ordinary local eight can have at most two ordinary excess units by the order-67 degree budget, while $u$ alone would pay six for $A$. Enlarge $A$ to an independent nine $I$ retaining at least seven vertices of $A$. The cap $59-j-q$ forces exactly seven retained bare neighbors and $j+q=7$. In particular every chosen high is bare to $u$. Equality also requires each chosen high to have $c=6$, and each omitted high other than $u$ to see at least two chosen highs by bare edges. Indeed the center contributes at most two after charging its retained low neighbors, and any other omitted high contributes at most the lesser of two and its number of chosen-high contacts to the remaining budget.

The enlargement discards one vertex of $A$ and introduces two vertices. Each entrant sees the discarded anchor and therefore misses $u$, because the anchor's edge to $u$ is bare. Both entrants must be low. If the discarded anchor were high, it would be an omitted high other than $u$ with no edges to the chosen highs from $A$, contradicting equality. Thus $j=t=|A\cap H|$. The $6-t$ other omitted highs require at least $2(6-t)$ bare edges from the chosen highs. Each chosen high has six bare low neighbors and one bare edge to $u$, so it can supply at most one additional bare high edge. This forces $t\ge4$ at every grade-eight high. If $t\le5$, a chosen high touching an omitted peer would have grade eight and only two high bare neighbors, contradicting $t\ge4$ for that high. Thus $t=6$, giving a bare star on all seven highs with the grade-eight center and six leaves of bare degree seven and low bare degree six.

## A pair-avoidance extension

Let $u,v$ be distinct highs with no bare edge between them. Suppose $u$ has six bare neighbors $C$ containing at most three highs. When all bare degrees are at most seven, a maximum nine can omit both $u,v$. The same argument applies under bare degree at most eight if $C$ contains one or two highs.

Suppose no nine avoids the pair and put $K=G-\{u,v\}$. Every independent eight in $K$ is maximum there. Its ordinary degree deficit relative to 13, plus its ordinary excess on outsiders within $K$, is at most six by the private-fiber incidence budget. A nonadjacent pair of lows in $K$ missing $C$ would extend $C$ to an eight that loses at least six degree units at $u$, so it misses $v$. Appending $v$ makes a nine with at most four highs in the grade-seven case or at most three highs in the grade-eight case. It retains all six bare neighbors at $u$, whose excess drops the raw cap below 52. Thus the unhit lows form a clique of size at most three.

Write $t=|C\cap H|$. At least $51+t$ low outsiders meet $C$, and each anchor has at most twelve degree units left after the edge to $u$. Hence at least $2(51+t)-72=30+2t$ low outsiders are unique to $C$. Some private fiber has at least six low members. It is triangle-free in the link of its anchor and therefore has an independent triple. Replace its anchor by this triple to make an independent eight in $K$. The discarded anchor sees the triple and spends an ordinary excess unit. The eight retains five bare neighbors of $u$, so the remaining degree budget forces it to miss $v$. Adding $v$ now gives a maximum nine with at most four highs and bare raw cap 53 in the grade-seven case, or at most three highs and raw cap 54 in the grade-eight case. The five retained bare neighbors of $u$ charge at least three excess units, making both effective sums less than 52.

If $C$ has no highs, apply the same argument to all outsiders in $K$ under the grade-seven cap. An unhit pair can add at most two highs, and a private triple can add at most three highs. Appending $v$ then gives at most four highs and the same contradiction. At least 56 of the 59 outsiders meet $C$, so at least 40 are ordinarily unique. Some fiber has an independent triple, as before.

Apply the grade-eight version to two leaves of the full bare star above using five bare lows and the center as $C$ for one leaf. A nine omitting the two leaves cannot choose the center because it is ordinarily adjacent to every other high and a one-high nine fails floor 52. The chosen highs are therefore at most four leaves. Only the omitted center can have bare edges to them, and its contribution is at most two. The effective sum is at most $45+4+2=51$. This excludes grade eight.

Once all bare degrees are at most seven, the extension applies to every nonbare pair with an endpoint having at least three bare low neighbors. Choose six bare neighbors at that endpoint using as few highs as possible.

## The seven-vertex projection

The bare graph $B$ induced on the seven highs is triangle-free. Its degree $d_B(x)$ satisfies $c(x)+d_B(x)=b(x)\le7$, so $c(x)\le\min(6,7-d_B(x))$. If $d_B(x)\le3$, then $b(x)\ge6$ also gives $c(x)\ge3$.

Every maximum nine chooses at least four highs by the raw cap $45+2j$. Its chosen high set $S$ is independent in $B$ and its effective contact sum is at most

$$
5(9-|S|)+\sum_{x\in S}\min(6,7-d_B(x))
+\sum_{y\notin S}\min(2,|N_B(y)\cap S|).
$$

The first sum caps selected highs' low contacts. The second sum counts their high contacts up to the two units retained at an omitted high. Thus the displayed quantity must be at least 52. The six-independent-neighbor argument gives such a set $S$ avoiding every prescribed single high. The pair argument gives such an $S$ avoiding every nonadjacent pair in $B$ with an endpoint of degree at most three.

Enumerating the 107 rows of the existing triangle-free atlas, 15 graphs meet the singleton conditions. Those 15 have 240 applicable pair conditions, of which 157 fail. Every graph fails at least one required condition, so the projected family is empty. [Triangle-free atlas](Order67TriangleFreeAtlasEightLevel7.lean) · [Finite projection in Lean](Order67SevenHighCut.lean)
