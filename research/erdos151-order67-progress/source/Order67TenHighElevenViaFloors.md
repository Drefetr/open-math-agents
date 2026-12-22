# Ten highs at ordinary independence eleven

Suppose $G$ is $K_4$-free on 67 vertices, has exactly ten highs and ordinary independence eleven, and has no safe fourteen-set. Write $b(u)$ for bare degree, $c(u)$ for bare low degree, and $d(u)=b(u)-c(u)$ for bare high degree. There are 57 lows. Every ambient degree is at most thirteen because each neighborhood is safe. A bare neighborhood is ordinary independent, so $b\le11$.

At a locally maximal ordinary independent set of rank $r$ and width $j$ (the number of selected highs), the effective bare contact count has floor 52, 63, or 74 at ranks nine, ten, or eleven respectively. Its raw count is at most $5(r-j)+\sum b(v)$ over the selected highs. If an omitted vertex receives at least $q\ge2$ bare contacts, subtract at least $q-2$ from that raw cap. The marked cap for an omitted high $u$ with $q$ retained bare lows is

$$
5r+20+(s-7)j-q-\sum_{v\text{ selected high}}(s-c(v))
-\sum_{w\text{ other omitted high}}(2-\min\{2,e(w)\}),
$$

where $s$ bounds the selected spoke counts and $e(w)$ counts bare contacts from selected highs to $w$. Each enlargement exchanges at most one old vertex for two new ones, or inserts one. Width increases by at most two and at most one of any fixed set of old contacts is lost. At rank eight the ordinary excess budget of a local set is at most two. [Bare caps](Order67BarePacking.lean) · [Enlargement](Order67OrdinaryEnlargement.lean) · [Ordinary excess](Order67OrdinaryTerminalBudget.lean)

## At most eight low spokes

Every maximum eleven has width at least four because width at most three gives raw cap $55+6\cdot3=73$. A low ten cannot be local, since its raw cap is 50, and would enlarge to a maximum eleven of width at most two. Thus $c\le9$.

A nine-spoke high with a bare high neighbor gives a bare ten of width one and raw cap 56. Its maximum eleven successor has width at most three and retains at least eight bare lows. The marked cap is $75+2\cdot3-8=73$. Therefore every nine-spoke high is bare-isolated among highs. Start from a bare low nine $C$ at such a center. Its raw cap is 45, and at its ten successor the width is at most two and the raw cap is at most 62. Its maximum eleven successor has width $j\le4$ and retains $q\ge7$ spokes. The marked cap starts at $75+2j-q$. Width below three fails and width three leaves zero deficit units, forcing nine-spoke chosen highs to give two contacts to each of the six unmarked omitted highs. At width four there are at most two deficit units and five unmarked omitted highs. A chosen nine-spoke high gives zero contacts. One eight-spoke high gives at most three against a requirement of nine. Two eight-spoke highs give at most six against ten. One seven-spoke high gives at most four against ten. With every selected high having nine spokes there are no such contacts. Thus $c\le8$.

## Grade bounds and eight-spoke rigidity

If $(b,c)=(11,8)$, the bare eleven has width three and cap $75+3-8=70$. If $(b,c)=(10,8)$, the bare ten has raw cap $62-8=54$ after the centered loss, and its maximum eleven successor has cap $75+4-7=72$. Thus $c=8$ implies $b\le9$.

If $(b,c)=(11,7)$, the bare eleven has cap $75+4-7=72$. If $(b,c)=(10,7)$, the bare ten has raw cap $68-8=60$ after the centered loss. Its maximum eleven successor has width at most five and retains at least six low spokes. The cap $75+5-6=74$ forces five chosen eight-spoke highs. They have grade at most nine, giving raw cap 75 and centered loss at least four. Thus $c=7$ implies $b\le9$. If $(b,c)=(11,6)$, the bare eleven has cap $75+5-6=74$. Equality forces five chosen eight-spoke highs, again giving raw cap 75, with centered loss nine. Thus $c=6$ implies $b\le10$.

These grades give $b+c\le16+1[c=8]$. Suppose an eight-spoke center has a bare high neighbor. Its bare nine of width one has raw cap 51 and centered loss seven. The ten successor has width $j\le3$ and $q\ge7$ retained bare lows. If local, the marked cap with $s=7$ requires selected spoke sum $S\ge7j+q-7$. For $k$ selected eight-spoke highs the selected grade sum is at most $16j+k-S$. The raw cap after centered excess is at most $59+4j-2q+k\le60$. The ten must enlarge. Its maximum eleven successor has width at most five, retains at least six spokes, and reaches floor 74 only at equality in $75+5-6=74$ with five selected eight-spoke highs. Their raw cap is 75 and the centered loss is at least four. Hence every eight-spoke high has $b=8$, and $b+c\le16$ globally.

For any grade-eleven high, its bare eleven has width $11-c$ and all selected highs have at most seven spokes by the eight-spoke rigidity. Its cap is at most $75-c$. Since there are only nine other highs, $c\ge2$. This proves $b\le10$.

## Excluding eight low spokes

Start with all eight bare lows of an eight-spoke center. The contact count eight at its center exceeds the rank-eight ordinary excess budget. Its nine successor has width at most two and retains at least seven bare lows. The raw cap 55 loses at least five. At its ten successor $j\le4$ and $q\ge6$. If local, the bound $S\ge7j+q-7$ together with $b+c\le16$ gives raw cap after centered excess at most $59+4j-2q\le63$.

Equality requires $j=4$, $q=6$, $S=27$ and $b+c=16$ at every selected high. There is no deficit remaining in the marked cap. The five unmarked omitted highs need at least two bare contacts each from the four selected highs. The selected bare high degree sum is $64-2\cdot27=10$, so each omitted high gets exactly two and all selected bare high degrees go to these five. The selected highs each have $c\ge6$ since $b\le10$. Their total shortfall from eight spokes is five, so some selected $x$ has $(b,c)=(10,6)$. Its four bare high neighbors have at most seven spokes because each has at least two bare high edges.

The bare ten at $x$ now has effective cap 64 before any selected or crossing deficits. If local, at most one selected spoke deficit is allowed from $s=7$. A seven-spoke chosen high has grade at most nine and can supply at most one bare high edge besides its edge to $x$. The optional six-spoke chosen high has grade at most ten and can supply at most three. This gives at most six contacts to five unmarked omissions requiring at least nine. Its maximum eleven successor has width at most six, retains at least five low spokes and at least three of these at-most-seven-spoke highs, and has cap $75+6-5-3=73$. Thus the original ten cannot be local.

Its maximum eleven successor has $j\le6$ and $q\ge5$. The marked floor requires $S\ge7j+q-1$. Then $b+c\le16$ bounds the raw count after centered loss by $58+4j-2q\le72$. This proves $c\le7$.

## Grades with at most seven low spokes

If $(b,c)=(9,7)$, the bare nine has raw cap 55 and centered loss seven. Its ten successor has width at most four and retains at least six bare lows and eight total bare neighbors. Locality there would give at most one selected deficit since the marked cap is $70-q\le64$ with $s=7$. All selected highs then have $c=7$, of grade at most nine, with at most one exception of grade at most ten. This gives raw cap $50+4\cdot4+1=67$ and centered loss at least six. The maximum eleven successor has cap at most $75-5=70$. Hence $c=7$ implies $b\le8$ and $d\le1$.

If $b=10$ and $c\in\{5,6\}$, the bare ten must be local, since its maximum eleven successor retains at least $c-1\ge4$ low spokes and has cap at most 71. First take $c=6$. Its four chosen highs have at most one total selected deficit from seven spokes. A seven-spoke high uses its sole possible bare high edge at the center. The optional six-spoke high supplies at most three off-center edges. Five unmarked omitted highs need at least nine contacts, a contradiction. Next take $c=5$. The five chosen highs have at most two total deficits. Each six-spoke chosen high now has grade at most nine, supplying at most two off-center edges, and one five-spoke high can supply at most four. Since seven-spoke highs contribute zero, there are at most four contacts against at least six required by the four unmarked omissions. Therefore grade ten implies $c\le4$.

## Excluding seven low spokes

Assume there is a seven-spoke center $u$. A bare low seven there enlarges inside the low graph to a low eight, retaining at least six spokes. The ordinary excess at $u$ is at least four, so this eight enlarges again. The resulting nine has width at most two and at least five bare low contacts to $u$. Its raw cap after centered excess is at most $55-3=52$. Locality would require precisely two chosen grade-ten highs $x,y$ and exactly five total bare contacts to $u$. In particular neither $x$ nor $y$ has a bare edge to $u$. [Checked low-graph enlargement](Order67SevenLowSpokes.lean)

Let $a=c(x)$ and $d=c(y)$. These are at most four. The selected highs are nonadjacent, so their bare high neighborhoods lie in the same seven-set of highs outside $\{u,x,y\}$. It follows that $a,d\ge3$ and at least $13-a-d$ highs are bare to both. Such common highs have at most six spokes since seven-spoke highs have bare high degree at most one. The bare ten at $x$ has marked cap at most $70-a-(13-a-d)=57+d\le61$. Its maximum eleven successor retains at least $a-1\ge2$ low spokes and has cap at most 73. Therefore the nine cannot be local.

Its ten successor has width $j\le4$ and at least $q\ge4$ retained bare lows. It must be local, since a maximum eleven successor retaining at least three low spokes has cap at most 72. For each chosen high put $\delta_v=7-c(v)$ and write $\sigma=\sum\delta_v$. The marked cap gives $\sigma\le7-q\le3$. For $\delta_v=0,1,2,3$, the grade bounds are $8,9,9,10$ respectively. These give $b(v)\le8+\delta_v$, strict when $\delta_v\ge2$. The raw cap after centered excess is at most

$$
52+3j+\sigma-q\le59+3j-2q\le63.
$$

Equality requires $j=4$, $q=4$, $\sigma=3$, and exactly three grade-nine six-spoke highs and one grade-eight seven-spoke high. All five unmarked omissions need at least two bare contacts. The selected bare high degree sum is ten, so every omitted high gets exactly two and all selected bare high edges go to these five.

Choose a selected high $x$ of grade nine with six spokes. Its three bare high neighbors belong to the five omissions and each has at most six spokes. If its bare nine enlarges to a ten, this ten retains $q'$ low and $r'$ old high neighbors of $x$ with $q'+r'\ge8$. It must be local since a further maximum eleven retains at least four low spokes and has cap at most 71. However, its own cap is at most $70-q'-r'\le62$, a contradiction. Hence the bare nine at $x$ is local. Its six lows contribute at most 30, and the center costs seven, so the grade sum of its three selected highs must be at least 29. At least two of them have grade ten.

Call two such highs $y,z$ and let $a=c(y)$ and $d=c(z)$. Their bare high neighborhoods lie on the same eight-set excluding $y,z$ because they are nonadjacent. Thus $2\le a,d\le4$, and at least $12-a-d$ common bare highs have at most six spokes. The bare ten at $y$ has cap at most $70-a-(12-a-d)=58+d\le62$. Its maximum eleven successor retains at least $a-1$ low spokes and at least $11-a-d$ of the common at-most-six-spoke highs, giving cap $75-(a-1)-(11-a-d)=65+d\le69$. This completes the exclusion of seven spokes.

Now $c\le6$ at every high. A maximum eleven has width $j\ge4$, so its effective cap is at most $75-j\le71$, contradicting floor 74.

## Lean replay

Lean checks `Erdos151.Order67.TenHighThirteen.Context.eleven_impossible`, with axiom audit `propext`, `Classical.choice`, and `Quot.sound`. [Checked graph theorem](Order67TenHighElevenComplete.lean)

Build `Order67TenHighElevenRanks` and `Order67TenHighElevenGradeBounds`, then `Order67TenHighElevenRigidity` and `Order67TenHighElevenEightSpokeExit`. With the shared `Order67TenHighSevenSpokeGrades` and `Order67TenHighSevenSpokeExit` built, compile `Order67TenHighElevenComplete`. Its SHA-256 over UTF-8 with LF endings is `c37da450264db8d252410120abde34d6af29996dd00925c03d9b01672ffb6c64`. [Independence twelve](Order67TenHighTwelveViaFloors.md) · [Independence thirteen](Order67TenHighThirteenViaFloors.md)
