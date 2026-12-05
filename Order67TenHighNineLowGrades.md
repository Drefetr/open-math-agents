# Ten highs at independence nine with bare degree at most seven

Suppose $G$ is $K_4$-free on 67 vertices, has exactly ten highs and ordinary independence nine, and has no safe fourteen-set. Assume all bare degrees are at most seven. Write $H$ for the highs, $L$ for the 57 lows, and $b,c,t$ for the bare degree, bare low degree, and bare high degree at a high. Use the checked bounds on ambient degree, low spokes, and the effective floor of 52 at every independent nine. [Grade reduction](Order67TenHighNineGradeReduction.md) · [Six-spoke bound](Order67SevenLowSpokes.lean) · [Effective floor](Order67NineAnchorVerifiedFloor.lean)

For a maximum independent eight $J$ inside an induced set $K$, put $D=104-\sum_{a\in J}d_K(a)$. The vertices of $K\setminus J$ are dominated, and the number $q$ of ordinarily unique vertices is at least $2(|K|-8)-104+D$, plus any ordinary excess above two contacts. Each of the eight private fibers is a clique of size at most two, so $q\le16$. Contacts from $J$ to $G-K$ use deficit units. If a high outside $K$ has sole contact at an anchor and must still meet both private-holder rotations, it cannot use a full fiber. If two nonadjacent such highs cannot replace their sole anchor to form a nine, these holders form a clique of size at most two. In that case each missing private slot can support at most one holder. Indeed, those at a singleton fiber all see its adjacent low holder and must be independent by $K_4$-freeness. [Ordinary enlargement](Order67OrdinaryEnlargement.lean) · [Ordinary terminal budget](Order67OrdinaryTerminalBudget.lean)

## Grade seven must have at least four high spokes

We apply the retained-neighborhood argument from the manuscript using floor 52. For a grade-seven high $u$ with $t=1,2,3$, put $A=N_b(u)$, let $S=A\cap H$, and use $K=L\cup S$ and $W=H\setminus(S\cup\{u\})$. Then $K$ has order $57+t$. It has independence at most eight because a nine with at most $t$ highs has raw cap $45+2t\le51$. At $t=1$ every independent eight inside $K$ meets every high outside $K$, as appending one gives width at most two. For $t=2,3$, every such eight retaining at least five of $A$ meets all of $W$. Appending a missed high would produce width at most four and an excess of at least three at $u$, for an effective cap at most 50.

Consider an eight $J$ that keeps the sole high of $S$ and at least five lows of $A$ when $t=1$, or keeps at least six of $A$ when $t=2,3$. Each private-holder rotation still meets every member of $W$ by the preceding bounds. Two nonadjacent sole holders at the same anchor would form a nine by replacing it. At $t=1$ its width is at most three, and at $t=2$ its width is at most four with at least five retained bare neighbors of $u$. Both fail floor 52. At $t=3$, a width-five replacement is the only one that can reach 52. It must keep all three members of $S$, replace a low anchor, and use five selected grade-seven highs. The two inserted highs from $W$ miss $S$ and have no bare edge to $u$. Each has at least three bare high neighbors by the preceding exclusions of one and two spokes. Each member of $S$ has at least three bare high neighbors and uses only one of them at $u$. Thus at least $2\cdot3+3\cdot2=12$ bare contacts go to four unselected highs of $W$. This incurs at least four extra excess units in addition to the excess at $u$, a contradiction. This proves the missing-slot bound on $W$ at each of the three spoke counts.

If $A$ can be extended to an eight $J$ in $K$, it keeps all seven neighbors of $u$. If $r$ is the number of extra ordinary contacts from $W$ beyond one per member, then $D\ge7+|W|+r$. At least $|W|-r$ of them are sole holders. The private count satisfies

$$
q\ge2(57+t-8)-104+7+|W|+r=10+t+r,
$$

since $|W|=9-t$. The $16-q$ missing slots are at most $6-t-r<|W|-r$. Therefore $A$ dominates $K$. Its degree sum in $K$ is at most $7\cdot12=84$, since every anchor sees $u$ outside. It has at least $2(57+t-7)-84=16+2t$ ordinarily unique outsiders.

For $t\ge2$, all outsiders in $K$ are low, so some private fiber contains a nonadjacent pair. For $t=1$, the fiber at the sole high anchor has size at most five. Otherwise an independent triple in that triangle-free fiber would replace the anchor to form a nine in $K$. The six low fibers, if cliques, would contribute at most twelve more, short of the required eighteen. Hence a private pair can be exchanged at a low anchor in this case, preserving the sole high. In either case the resulting $J$ keeps six old neighbors of $u$ and meets $W$. Thus $D\ge6+|W|+r$, giving $q\ge9+t+r$ and at most $7-t-r<|W|-r$ missing slots. This contradiction proves the claimed high-spoke bound.

## The effective floor excludes the last grade seven

Every grade-seven high now has at most three bare lows. If an independent nine chooses $j$ highs including $k$ of grade seven, its raw cap is $45+j+k$. Its effective cap is $65-j-3k$, obtained by allowing six low spokes for each selected grade-six high, three for each selected grade-seven high, and at most two bare contacts at each omitted high. If its bare excess is at least three, floor 52 gives $j+k\ge10$ and $j+3k\le13$. These imply $k=1$ and $j=9$, since $j\le9$. The single selected grade-seven high needs at least four omitted highs for its bare high neighbors, while only one high is omitted. Therefore every independent nine has bare excess at most two.

The bare seven at any grade-seven center must enlarge because $17\cdot7<2\cdot67$. Its eight successor retains at least six old bare neighbors and cannot be local because it has bare excess at least four against allowance two. The resulting nine retains at least five bare neighbors and has excess at least three, a contradiction. Thus all highs have grade six. Lean checks this section with the stated grade and spoke bounds. [Checked grade-seven exit](Order67TenHighGradeSeven.lean)

## Eight vertices retaining five bare neighbors

Every maximum nine now chooses at least seven highs by the raw cap $45+j$. Fix a high $u$ and its bare six $C$. We show that there is an independent eight $J$ retaining at least five of $C$, with all vertices of $J\setminus C$ low.

Otherwise the uncovered low outsiders $U$ of $C$ form a clique of size at most three, because an independent pair in $U$ would join $C$. Every low private fiber has at most five members, because an independent triple in a private fiber could replace its anchor. With $t=|C\cap H|$, there are $51+t$ low outsiders and at most 72 contacts to them. At least $30+2t-2|U|$ lows are ordinarily unique, and the six fibers allow at most 30. Hence $t\le|U|$.

If $U$ is empty, then $t=0$ and the low incidences saturate all 72 contacts available in the low graph. Thus $C$ misses every high except $u$. An independent triple among the other nine highs exists by $R(4,3)=9$ and would join $C$ to form a nine of width three. If $U$ is nonempty, choose $x\in U$. Some private low fiber contains two nonadjacent members missing $x$. Otherwise the vertices missing $x$ in each fiber form a clique of size at most two, so $x$ has ordinary degree at least $(30+2t-2|U|)-12+|U|-1\ge14$. Replacing that anchor by the pair and adjoining $x$ gives the required eight.

## A common sole anchor after deletion

Delete a center $u$ and a high set $T$ disjoint from it. Suppose the graph on $K=G-(\{u\}\cup T)$ has independence at most eight and contains an independent eight $J$. Assume $u$ sees at least five members of $J$, every high in $T$ meets $J$, and each sole holder in $T$ sees every private holder of its anchor in $K$. Let $q$ count the private outsiders in $K$ and $s$ count the sole holders in $T$. The ordinary contact count gives

$$
2(|K|-8)+5+\sum_{v\in T}|N_G(v)\cap J|\le104+q.
$$

The sum of contacts from $T$ plus $s$ is at least $2|T|$. Since $|K|+|T|=66$, we obtain $q+s\ge17$. If each fiber of sole holders in $T$ were a clique, its union with the corresponding private fiber in $K$ would be a clique in the link of the anchor, of size at most two. This would give $q+s\le16$. Therefore two nonadjacent sole holders in $T$ share an anchor. [Checked private-slot ledger](Order67TenHighGradeSevenCenters.lean)

## Nonbare pairs can be avoided

Let $u,v$ be a nonbare high pair. If $K=G-\{u,v\}$ has no independent nine, take the retained eight from the bare six of $u$. It lies in $K$ and has width at most six. Every private-holder rotation still has width at most seven and at least four bare neighbors of $u$. If $v$ missed the original eight or a rotation, it could be appended to make width at most eight, raw cap 53, and excess at least two at $u$. Thus $v$ meets the eight and sees every private holder at its anchor if it is a sole holder. With $T=\{v\}$ the preceding ledger demands a pair of sole holders in a singleton set, a contradiction.

The graph of ordinary edges among the highs consequently has vertex cover at most one. A triangle or two disjoint ordinary edges would survive deleting a nonbare pair outside their vertices. Such a pair exists because the bare graph is triangle-free and there are at least six highs outside the witness. The remaining eight highs would have independence at most six, contradicting pair avoidance. A graph with neither a triangle nor two disjoint edges is a star with possible isolates or is edgeless.

## Excluding the star and edgeless high graphs

Choose a high $p$ whose removal leaves the highs independent. The cover bound provides a center in a nonempty star, and any high works in the edgeless case. Among the other nine highs choose $u$ with no bare edge to $p$, since $p$ has at most six bare neighbors. All of the bare six $C=N_b(u)$ are low. Let $W=H\setminus\{p,u\}$. For every triple $T\subset W$, deleting $u$ and $T$ leaves only six highs, so the induced graph has no independent nine.

Take a low eight $J$ retaining at least five of $C$. It and each private-holder rotation meet the omitted highs because appending a missed high would give a nine with at most two highs. Fix one triple $T\subset W$. The ledger yields two nonadjacent sole holders at an anchor of $J$. Choose another triple from $W$ that avoids these two holders. They now survive and can replace their sole anchor to form an independent nine in the induced graph, whose six surviving highs forbid such a set.

## Lean replay

Lean checks `Erdos151.Order67.TenHighThirteen.Context.nine_impossible` by combining the grade-seven cap with the argument above. Its axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`. [Checked graph theorem](Order67TenHighNineComplete.lean) · [Manuscript independence-nine proof](<Erdos 151 Order 67 Proof.md#closing-ordinary-independence-nine>)

With the ten-high grade-seven cap built, compile the modules prefixed `Order67TenHighGradeSeven` in the order `Fibers`, `Retention`, `Centers`, and `Small`. Continue with `Order67TenHighGradeSix` modules `Deletions`, `RetainedEight`, `FinishClassification`, and `Finish`. Then compile `Order67TenHighNineComplete`. Its SHA-256 over UTF-8 with LF endings is `85409d83d9faee45a57b7f126e62f525519f4767afde25d49716dffa8012b246`.
