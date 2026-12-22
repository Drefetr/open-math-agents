# Ten highs at ordinary independence thirteen

Suppose $G$ is $K_4$-free on 67 vertices, has exactly ten highs, and has no safe fourteen-set. Assume $\alpha(G)=13$. Write $b(u)$ for bare degree and $c(u)$ for bare low degree. The ordinary local floors at ranks nine through thirteen are $52,63,74,84,95$. An independent rank-$r$ set selecting $j$ highs has effective cap $5r+20+(s-7)j$ when each selected high has at most $s$ bare low neighbors. Each retained bare low neighbor of a marked omitted high costs one unit. Any selected high with fewer than $s$ spokes also contributes its shortfall, and each other omitted high contributes its shortfall from two bare contacts with the selected highs. [Marked contact inequality](Order67BarePacking.lean) · [Ordinary enlargement](Order67OrdinaryEnlargement.lean)

## The upper spoke bounds

A maximum thirteen-set selects at least four highs by raw cap 89 at width three. A low twelve is therefore ordinary local, where its raw cap 60 is below floor 84. Thus low independence is at most eleven and $c\le11$. A bare low eleven enlarges to twelve of width at most two with raw cap 76. Its maximum thirteen successor has width at most four and retains at least nine bare lows, giving effective cap $85+4\cdot4-9=92$. Hence $c\le10$.

A high with ten bare lows and a bare high neighbor would have an independent eleven of width one and raw cap 63. The next twelve and thirteen would have widths at most three and five and retain at least nine and eight bare lows. Their effective caps are $80+3\cdot3-9=80$ and $85+3\cdot5-8=92$. Thus a ten-spoke high has $b=c=10$ and has no bare high neighbor.

A bare low ten enlarges to eleven with width at most two and raw cap 71. Its twelve successor selects at most four highs and retains at least eight of these lows, giving cap $80+3\cdot4-8=84$. Equality would require four selected highs with $c=b=10$, giving raw cap 80. The maximum thirteen successor selects at most six highs and retains at least seven bare lows. The cap $85+3\cdot6-7=96$ gives at most one deficit unit and forces width six. If all six selected highs have ten spokes, they are bare-isolated among the highs and the three unmarked omitted highs contribute six units of shortfall. If a selected high has only nine spokes, it consumes the lone deficit unit. This high has at most four bare high neighbors, so it cannot provide two bare contacts to each of the three unmarked omitted highs. Thus $c\le9$.

A nine-spoke high with a bare high neighbor gives an independent ten of width one and raw cap 58. The following eleven, twelve, and maximum thirteen retain at least eight, seven, and six of the nine lows and have widths at most three, five, and seven. Their caps are $75+6-8=73$, $80+10-7=83$, and $85+14-6=93$. Thus a nine-spoke high has $b=c=9$ and has no bare high neighbor.

The bare neighborhood at a grade-thirteen high selects only highs with $c\le8$. It retains $13-j$ bare lows and selects at most nine highs, giving cap $85+j-(13-j)=72+2j\le90$. Therefore $b\le12$.

## Excluding nine bare low neighbors

Suppose a high $u$ has a bare low nine. Its ten successor has width at most two and retains at least eight bare lows. The raw cap 66 loses at least six units at $u$. Its eleven successor has width at most four and retains at least seven bare lows.

An ordinary local eleven here needs width four. A width-three row could at best attain floor 74 with three nine-spoke highs and seven bare lows, but the chosen highs supply no bare high contacts. At width four the lead cap is $75+8-7=76$, giving at most two deficit units. The five unmarked omitted highs require ten bare contacts to selected highs, less any deficit units left after paying for the selected spoke shortfalls. With no selected shortfall there are no such contacts. With one shortfall, one selected eight-spoke high supplies at most four contacts against the required nine. With two shortfalls, two selected eight-spoke highs supply at most eight contacts, and a single seven-spoke high supplies at most five. Both fall short of ten. The eleven must therefore enlarge.

Its twelve successor has width at most six and retains at least six bare lows. Width at most five cannot attain floor 84. The only possible equality at width five requires five bare-isolated nine-spoke highs, leaving all unmarked omitted highs short of their required contacts. At width six the cap is $80+12-6=86$, with two deficit units above the floor. The three unmarked omitted highs require six bare contacts less the remaining deficit. With one selected eight-spoke high, it can supply at most four contacts against a requirement of five. A single seven-spoke high spends both deficit units and supplies at most five. With two eight-spoke highs, each unmarked omitted high must be adjacent by a bare edge to both of them. The other four selected highs are bare-isolated, as is $u$. Thus both selected eight-spoke highs have exactly three bare high neighbors and bare grade eleven.

The bare eleven at one of these grade-eleven highs has width three and retains eight bare lows. Its cap is $75+6-8=73$. Its twelve successor has width at most five and retains at least seven bare lows, giving cap $80+10-7=83$. The maximum thirteen successor has width at most seven and retains at least six bare lows, giving cap $85+14-6=93$. This excludes the local twelve from the original nine-spoke center.

The maximum thirteen from that center has width at most eight and retains at least five bare lows. The cap $85+16-5=96$ forces width eight and leaves at most one deficit unit. There is one unmarked omitted high. If all selected highs have nine spokes, it receives no bare contacts and costs two deficit units. If one selected high has eight spokes, it consumes the single deficit unit. The unmarked omitted high still needs two bare contacts and can receive at most one. This contradiction gives $c\le8$.

## The final bare low eight

With $c\le8$, the maximum-thirteen cap $85+j$ forces $j=10$ and every selected high to have eight spokes. All highs therefore lie in an ordinary independent set and have $b=c=8$.

Take the bare low eight of any high. Its eight-set is ordinary nonlocal because the center contributes six units of ordinary excess and the rank-eight allowance is two. Its enlargements to nine, ten, and eleven have raw caps $51,62,73$. The twelve successor has raw cap at most 84 and retains at least four of the starting lows, so centered excess of at least two rules out locality. The maximum thirteen successor retains at least three of those lows. It omits the center and selects at most nine highs, giving raw cap 92. This contradicts floor 95 and excludes independence thirteen with ten highs.

## Lean replay

Lean checks `Erdos151.Order67.TenHighThirteen.Context.thirteen_impossible` in the pinned Lean 4.33.1 environment. Its axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`. [Checked graph theorem](Order67TenHighThirteenFinish.lean)

Build the modules prefixed `Order67TenHighThirteen` in the order `Support`, `Rigidity`, `Spokes`, `NineRigidity`, `Degree`, `Eleven`, `LowNine`, and `Finish`. The final source has SHA-256 `f68d49fb1281abc814a6345c37ed7ef169715957e0a8700fa47115690fb38814` over UTF-8 with LF endings.
