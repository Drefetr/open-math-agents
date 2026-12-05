# Eleven highs at ordinary independence eleven

Let $G$ be a $K_4$-free graph on 67 vertices with ordinary independence eleven, exactly eleven highs, and no safe fourteen-set. Write $b$ for bare degree and $c$ for the number of bare low neighbors of a high. A bare edge belongs to no triangle. For a local independent row of rank $r$ and high width $j$, write $W$ for the sum of bare contacts at omitted vertices, with each contact count capped at two. The floors at ranks nine, ten, and eleven are 52, 63, and 74. [Verified floors](Order67ElevenHighThirteenInitial.lean) · [Earlier written argument](<Erdos 151 Order 67 Proof.md#closing-ordinary-independence-eleven>)

## The eight-spoke reduction

Every maximum eleven-set has at least four highs, since the raw bare sum is at most $55+6j$. Consequently the low graph has independence at most nine. A low ten would fail the floor if local and could otherwise enlarge to an eleven-set with at most two highs.

If a high $u$ has nine bare low neighbors $C$, then any additional ordinary neighbor is nonadjacent to every member of $C$, since each edge from $u$ to $C$ is bare. Adjoining that neighbor makes a ten-set of width at most one. It fails the raw floor locally and cannot enlarge to a maximum eleven-set of width at most three. Thus $u$ has exactly its nine bare low neighbors. A grade-eleven bare neighborhood has at least four highs, so its center has at most seven spokes. Together these observations give $b+c\le18$. [Initial bounds](Order67ElevenHighElevenInitial.lean)

For an omitted high let $q$ be its bare low contacts to a row and $p$ its total bare contacts to that row. Combining the marked contact cap with the raw degree sum and the centered excess gives

$$2W+q+(p-2)\le 10r+22+(s-12)j$$

when the chosen highs have $b+c\le s$ and $p\ge2$. Starting from the bare low nine, local terminals at nine and ten fail the raw caps. At rank eleven at most four highs are chosen and $q,p\ge7$, so the inequality with $s=18$ gives $160\le156$. Thus $c\le8$. This argument bypasses the separate enumeration of possible low-nine rows. [Combined bound](Order67ElevenHighElevenIsolation.lean)

## Isolation and exclusion of eight-spoke highs

The full bare neighborhood of a grade-eleven high loses nine units of excess at its center. Its raw cap is $5c+11(11-c)$, so $c\le6$. A grade-ten, eight-spoke high has a bare ten of width two and its eleven successor has width at most four. The raw centered caps are at most 54 and 72. These bounds give $b+c\le17$.

Adjoining any ordinary neighbor outside an eight-spoke high's bare low neighborhood gives a nine-set of width at most one, which fails the raw local floor. Its ten successor retains $q,p\ge7$ with $j\le3$, and its eleven successor retains $q,p\ge6$ with $j\le5$. The combined bound with $s=17$ respectively gives $138\le137$ and $158\le157$. Thus every eight-spoke high has exactly its eight bare low neighbors as ordinary neighbors. [Checked isolation](Order67ElevenHighElevenIsolation.lean)

Let $a\ge1$ count the isolated eight-spoke highs and $k$ count those chosen in a row. A grade-eleven bare neighborhood avoids all $a$ isolates, so it contains at least $a+1$ lows. The marked cap at that center is $W+q+2a\le77$, impossible. Consequently every grade is at most ten. A chain from a grade-ten high with seven spokes fails the raw rank-ten cap and the retained-spoke rank-eleven bound. Thus every high has $b+c\le16$. The isolated non-eight-center combined inequality strengthens to

$$2W+q+(p-2)+2(a-k)\le 10r+22+4j.$$

Chains from $(b,c)=(10,6)$ fail at both ranks. From $(9,7)$, ranks nine and eleven fail and rank ten requires $j=4$ and $k=a\ge1$. One selected grade-eight isolate lowers the raw cap to 68, and the center costs at least six, below the floor of 63. Now each non-eight-spoke high has $b+c\le15$. [Checked grade bounds](Order67ElevenHighElevenEightGrades.lean)

The last chain starts from the bare low eight itself. With at most six isolates, combine the centered raw cap and the two-unit charge for each other omitted isolate. This gives

$$2W+q+(p-2)+2(a-k-1)\le 10r+22+3j+k$$

and excludes all local stopping ranks up to eleven. With at least seven isolates, at most four other highs can contribute bare high crossings. If the row selects $s$ such highs and omits $y$, the crossing gain satisfies $2s+y\min(2,s)\le3s+2$. It gives effective caps at most 48, 60, and 72 at nine, ten, and eleven. The initial eight is nonlocal because the center contributes at least six units of excess against the ordinary allowance of two. Hence no eight-spoke high exists. [Few isolates](Order67ElevenHighTwelveSmallEightTerminal.lean) · [Many isolates](Order67ElevenHighTwelveIsolatedRows.lean) · [Checked seven-spoke cap](Order67ElevenHighElevenEightExit.lean)

Lean also checks that with $c\le7$ every high has $b\le10$ and $b+c\le15$. A grade-ten high then has at most four spokes and cannot belong to a maximum eleven-set. Every maximum eleven-set selects at least six highs, and there are at least three seven-spoke highs. The low graph has independence at most eight. [Checked grade bounds](Order67ElevenHighElevenSevenGrades.lean) · [Checked maximum-row bounds](Order67ElevenHighElevenSevenRows.lean)

The replay uses Lean 4.33.1 and the pinned Mathlib. The seven-spoke theorem and the grade and maximum-row bounds use only the standard Lean axioms. After the shared independence-twelve packing modules, build the modules ending in Initial, Isolation, EightGrades, EightExit, SevenGrades, and SevenRows, all with prefix Order67ElevenHighEleven. [Toolchain pins](Erdos%20151%20Research%20Results.md)
