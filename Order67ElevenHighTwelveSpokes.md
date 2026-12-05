# Eight-spoke bound for eleven highs at ordinary independence twelve

Let $G$ be $K_4$-free on 67 vertices, with exactly eleven highs, ordinary independence twelve, and no safe fourteen-set. Write $b,c,d$ for a high's bare degree, bare low degree, and bare high degree. Lean rules out this case. The first stage proves $c\le8$ and $b+c\le17$ from the verified local floors and shows that every maximum twelve-set contains at least two eight-spoke highs. [Rank-twelve floor](Order67TwelveAnchorFloor.lean) · [Earlier argument](<Erdos 151 Order 67 Proof.md#closing-ordinary-independence-twelve>)

The first stage ends with `Erdos151.Order67.ElevenHighThirteen.Context.twelve_spokes_eight`. Its axiom audit reports `propext`, `Classical.choice`, and `Quot.sound` using Lean 4.33.1. After the [shared packing lemmas](Order67ElevenHighThirteenAfterNine.lean), build the modules prefixed `Order67ElevenHighTwelve` in the order `Initial`, `NineRigidity`, `EightSpokes`, and `AfterEight`. The `AfterEight` source has SHA-256 `7cf820a765f6e857af92489aa251254e5cf39f29bfab737e1ec901690b3f49c5` over UTF-8 with LF endings. [Checked reduction](Order67ElevenHighTwelveAfterEight.lean)

Every maximum twelve has width at least four by the raw cap $60+7j$, where $j$ counts its chosen highs. A low eleven fails its raw floor and an enlargement would have width at most two. Therefore $c\le10$. At a local independent row of rank $r$, width $j$, and at least $q$ low bare neighbors retained at an omitted high, the marked cap is $5r+22+(s-7)j-q$, with $s$ an upper bound on chosen spoke counts. Deduct the selected low-spoke deficits from $s$ and any shortages from two bare contacts at the other $10-j$ omitted highs. [Marked packing inequality](Order67BarePacking.lean) · [Enlargement and retention](Order67OrdinaryEnlargement.lean)

## Excluding ten and isolating nine spokes

A ten-spoke high with a bare high neighbor has a bare eleven of width one and raw cap 62. Its maximum twelve successor has width at most three and retains at least nine bare lows, giving marked cap $82+3\cdot3-9=82$. Thus $c=10$ implies $b=10$.

A bare low ten must enlarge through eleven of width at most two, whose raw cap is 69. Its maximum twelve successor has width at most four and retains at least eight bare lows. The marked cap $82+3j-q$ requires $j=4$ and allows at most two selected deficits from ten spokes. Since ten-spoke highs are bare-isolated among highs, the chosen highs can send at most six bare high edges. This bound comes from two nine-spoke highs of bare degree at most twelve. A single eight-spoke high supplies at most four. The six unmarked omissions need at least ten contacts, proving $c\le9$.

A bare twelve of a nine-spoke high has width three and marked cap 79. A bare eleven there has width two and cap 72, and its maximum twelve successor has width at most four and cap 82. Hence $c=9$ implies $b\le10$.

For $(b,c)=(10,9)$ the bare ten has width one and raw cap 57 even before the centered loss. Its eleven successor has width at most three and retains at least eight low spokes. The marked cap allows at most one selected deficit from nine spokes. Two nine-spoke highs and one eight-spoke high give the largest possible raw sum, $40+20+12=72$, below 74. Its maximum twelve successor has width at most five and retains at least seven bare lows. It can reach floor 84 only at width five with at most one selected deficit. The chosen high crossings are at most eight, since a nine-spoke high supplies at most one and an eight-spoke high at most four. The five unmarked omissions need at least nine. Therefore $c=9$ implies $b=9$ and there are no bare high edges incident to a nine-spoke high.

## Simultaneous grade and spoke bounds

Every high chosen in a bare neighborhood now has at most eight spokes. At $c=8$, a bare twelve has marked cap $82+4-8=78$. A bare eleven has cap $77+3-8=72$. Its maximum twelve successor has width at most five, retains at least seven bare lows, and chooses at most two nine-spoke highs, all fresh. The cap is at most $82+5-7+2=82$. Thus $c=8$ implies $b\le10$.

At $c=7$ and $c=6$, a bare twelve has marked cap at most $82+(12-c)-c$, respectively 80 and 82. Hence each has $b\le11$. Together these bounds give $b+c\le18$ everywhere among the highs.

For a local rank-$r$ row, let $S$ be the sum of the selected highs' spoke counts. The marked bound and floor $F$ imply $S\ge F-5r-22+7j+q$. The selected bare grade sum is at most $18j-S$. If the center receives $p$ bare contacts in all, the resulting effective cap for $p\ge2$ is

$$
5r+13j-S-(p-2)\le 10r+24-F+6j-q-p.
$$

A grade-eleven high with seven spokes has a bare eleven with $j=4,q=7,p=11$. Its effective cap is at most 66. Its maximum twelve successor has $j\le6,q\ge6,p\ge10$, giving cap 80. Hence $c=7$ implies $b\le10$.

A grade-ten high with eight spokes has a bare ten with $j=2$, raw cap 64 and centered loss eight. Its eleven successor has $j\le4,q\ge7,p\ge9$, giving the local cap 68 above. Its maximum twelve successor has $j\le6,q\ge6,p\ge8$, giving cap 82. Thus $c=8$ implies $b\le9$. Equality in $b+c\le18$ is now possible only for $(b,c)=(9,9)$.

## Excluding the bare low nine

Start from the bare low nine of a nine-spoke high. This nine cannot be local because its raw sum is at most 45. Its ten successor has width at most two, retains at least eight low spokes, and has raw cap 64 with centered loss at least six. The eleven successor has $j\le4,q\ge7,p\ge7$, and the displayed inequality gives cap 70. Its maximum twelve successor has $j\le6,q\ge6,p\ge6$. The cap is at most 84, with equality requiring $j=6$, $q=p=6$, and $b+c=18$ at every chosen high. Equality also requires $S=7\cdot6+6+2=50$. But all six equality highs have nine spokes, giving $S=54$. This proves $c\le8$.

## Isolating the eight-spoke highs

Write $a$ for the number of eight-spoke highs and $k$ for the number chosen in an independent row. A maximum twelve-set has effective sum at most $82+k$, hence $a\ge2$. Fix an eight-spoke center $u$ and its bare low neighborhood $C$. For a local row, write $W$ for the effective sum, $j$ for the high width, $q$ for the retained low contacts at $u$, and $p$ for its total bare contacts to the row.

When $a\ge7$, a chain from $C$ together with an ordinary high neighbor of $u$ can end only in a maximum twelve-set with seven chosen eight-spoke highs and $a=8$. The neighbor persists and must itself be eight-spoke. It follows that every ordinary high edge at an eight-spoke high joins two eight-spoke highs. In the same terminal row, the seven chosen highs contribute 56 low spokes, and only $u$ can receive bare high contacts, at most one. The resulting cap $25+56+1=82$ excludes the row. [Forced terminal profile](Order67ElevenHighTwelveLargeEightIsolation.lean) · [Isolation and closure](Order67ElevenHighTwelveLargeEightExit.lean)

For $2\le a\le6$, the retained-spoke budgets first give $b+c\le16$ for non-eight-spoke highs. If an ordinary neighbor of $u$ lies outside $C$, adjoining it to $C$ gives an independent nine-set. In its enlargement chain $j\le1+2m$ and $p\ge q\ge8-m$ after $m$ moves. Each omitted eight-spoke high other than $u$ costs one unit of shortage, since its high bare degree is at most one. Combining the marked budget with the raw bound gives

$$2W+q+(p-2)+a\le10r+23+4j+2k.$$

This rules out the ten- and eleven-set terminals with small $k$. At large $k$, the chosen grade cap of nine at eight spokes strengthens the raw bound. The nine-set terminal fails the centered raw bound, and at twelve the refined marked bound is $W+q+a\le83+2k$. Since $q\ge5$ and $k\le a-1$, it gives $W\le76+a\le82$. Thus the ordinary neighborhood of $u$ is exactly $C$. [Grade reductions](Order67ElevenHighTwelveSmallEightGrades.lean) · [Checked isolation](Order67ElevenHighTwelveSmallEightIsolation.lean)

## Closing the retained-neighborhood chains

If $a\ge8$, only three other highs can have bare high edges. Starting at $C$, the isolated marked cap gives $W\le35+12m$ after $m$ moves. The initial row is nonlocal by its centered ordinary excess, and the four subsequent caps $47,59,71,83$ contradict the floors. If $a=7$, the cap with four other highs excludes rows of rank $r$ with $j\le2r-17$ and $q\ge16-r$. In the resulting private-fiber count for $C$, the ordinary degree sum and centered excess require at least 20 one-contact outsiders. The fibers allow at most 19. [Isolated row bounds](Order67ElevenHighTwelveIsolatedRows.lean) · [Private-fiber count](Order67ElevenHighTwelveSevenFiberExit.lean)

If $2\le a\le6$, after isolation every high has $b\le10$ and $b+c\le16$. At a non-eight-spoke center, each omitted eight-spoke high costs two units of shortage. The raw and marked bounds together give

$$2W+q+(p-2)+2(a-k)\le10r+22+4j.$$

Apply this to chains from the full bare neighborhoods of $(b,c)=(10,6)$ and $(9,7)$. In both cases a twelve-set successor has $j\le8$, $q\ge4$, and $p\ge6$, which would give $176\le174$. The eleven-set successors fail the same inequality. The only rank-ten equality for $(9,7)$ would require two eight-spoke highs among four high anchors. Their raw cap, after the centered loss, is 60. This leaves $b+c\le15$ at every non-eight-spoke high. [Grade-ten bound](Order67ElevenHighTwelveSmallEightAfterIsolation.lean) · [Exclusion of $(10,6)$](Order67ElevenHighTwelveSmallEightTenNine.lean) · [Exclusion of $(9,7)$](Order67ElevenHighTwelveSmallEightNine.lean)

The terminal chain again begins at $C$. Here $j\le2m$ and $p\ge q\ge8-m$. With the sharper grade bound, combining raw and marked estimates gives

$$2W+q+(p-2)+2(a-k-1)\le10r+22+3j+k.$$

This excludes rank eleven and rank ten with $k\le1$. Rank ten with $k\ge2$ and rank nine fail the raw cap. At rank twelve the marked cap is $W\le77+a\le83$. The initial row is nonlocal, so every possible terminal contradicts its floor. [Checked terminal](Order67ElevenHighTwelveSmallEightTerminal.lean)

## Full Lean replay

The public theorem is `Erdos151.Order67.transversal_le_53_of_eleven_highs_of_independence_twelve`. The Lean 4.33.1 audit reports `propext`, `Classical.choice`, and `Quot.sound`. The final source has SHA-256 `b9339602ea58b58e92c35df5e347ecfacd009a22c03fa77e150b667ef5b1c316` over UTF-8 with LF endings. [Full graph theorem](Order67ElevenHighTwelveComplete.lean)

After `AfterEight`, build `IsolatedBudget`, `IsolatedRows`, `LargeEightIsolation`, `SevenFiberExit`, and `LargeEightExit`. Build `SmallEightGrades`, `SmallEightIsolation`, `SmallEightAfterIsolation`, `SmallEightTenNine`, `SmallEightNine`, `SmallEightTerminal`, and `SmallEightComplete` before `Complete`. All of these modules have the prefix `Order67ElevenHighTwelve`.
