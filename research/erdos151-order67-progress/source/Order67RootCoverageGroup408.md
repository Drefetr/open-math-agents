# Outside topology 408

Work in the order-67 branch with fourteen highs, ordinary independence twelve, maximum bare degree ten, maximum bare high degree five, at most seven low spokes per high, and at most five low spokes at a grade ten. Root at a grade-ten high of bare high degree five. Its five high neighbors are the old vertices.

The outside masks are `[192,224,224,224,224,30,31,31]`. The five-vertex side $B=\{0,1,2,3,4\}$ and the three-vertex side $A=\{5,6,7\}$ have every cross edge except $05$. Columns $6,7$ are saturated and admit no old attachments. Column $5$ can take one, column $0$ can take three, and the other four columns each take at most two. An old row containing $5$ can meet only $\{0,5\}$. [Graph projection](Order67RootCoverageGroup408Geometry.lean)

## The global XII

The chosen high support has width at least six. Chosen spoke deficits from seven plus omitted high shortages to two total at most four. An outside support is contained in one side or is the exceptional pair $\{0,5\}$. A support contained in $A$ spends four units on columns $6,7$ whether they are chosen or omitted, plus at least one at $5$. Choosing the root forces five outside vertices in $B$, with at least four deficit units plus two at the root. Thus the root is omitted.

For a support in $B$, write $i$ for the number of chosen old vertices, $q$ for the number of chosen outside vertices, $e$ for the indicator that $0$ is chosen, and $t$ for the number of chosen outside columns with any old attachment. The selected outside deficit is at least $q-e+t$. If $i<5$, an omitted old row has at most $t$ contacts and shortage at least $(2-t)_+$. Let $a$ count chosen old contacts at $5$, $L$ count chosen old contacts to omitted $B$ columns, and $D$ be the chosen old deficit. The omitted $B$ shortage is at least $(2(5-q)-L)_+$. At the remaining columns of $A$ the shortage is $2(2-q)_+ +(2-(q-e+a))_+$.

These bounds give $q\ge2$ and either $i=5$ or $(i,q,e)=(4,3,1)$. To see the small cases, $q=1$ forces $i=5$, $D\le a\le1$, and $L\ge8-a\ge7$, while $D\le1$ permits at most six old contacts. If $i<5$, the outside and old-omission costs force $q-e\le2$. For $q=2$ and $e=0$, the remaining budget requires six contacts at omitted $B$ columns from four old vertices of zero deficit, impossible. For $q=2$ and $e=1$, the inequality $L+a\le i+D$ yields a contradiction. Each chosen old row has at most three possible omitted $B$ columns, and a row meeting $5$ meets none of them. At $q=3$ with an old vertex omitted, all the budget is used, forcing $e=1$, $D=0$, and $L\ge4$. Only $i=4$ can supply those four contacts.

For the exceptional support $\{0,5\}$, the two saturated columns and selected $5$ already spend four. Hence $0$ is unattached, the old shortage and old deficit are zero, and all five old vertices are chosen. Every ordinary column in $B$ then needs one old contact. [Global case analysis](Order67RootCoverageGroup408Packing.lean) · [Structural consequences](Order67RootCoverageGroup408Structure.lean)

Every old row has width at most three in these cases. When all old vertices are chosen and $U\subseteq B$, chosen $B$ columns are unattached, so at most three columns of $B$ can have high degree five. In the four-old case each omitted $B$ column already has two chosen old contacts, so the omitted old row uses at most the three chosen $B$ columns or a subset of $\{0,5\}$. The chosen $B$ columns have at most one attachment each. In the exceptional support case the zero old deficit gives at most five attachments overall, and any $B$ column of high degree five needs at least two.

## The singleton cut and the remaining layouts

A singly attached old vertex has high degree two. If its grade is nine, its two old high neighbors are the root and its outside mate. In a terminal of order $9+m$, choosing $w$ highs with $p$ old highs retained gives $w\le p+2m$. The root and outside mate bound $p$ by two, or one if the root is omitted.

Old vertices have grade at most nine. A support omitting the root can choose at most three grade tens, since each outside side has at most three eligible columns and the mixed support has size two. If it chooses $k\ge3$ outside vertices, the omitted outside vertices give excess at least $2(k-2)+(k-3)$. In $B$ this uses the two saturated columns and the column missing one edge. In $A$ it uses the four ordinary columns of $B$. An omitted root adds the excess beyond two old contacts. These bounds rule out the raw budgets at all four local orders.

| Order | Main limiting bounds |
| --- | --- |
| Nine | Width at most two gives raw at most 55 against 59. |
| Ten | Width four requires the root and three outside highs, adding at least two to the requirement of 69 against raw at most 70. Smaller widths give at most 65. |
| Eleven | Width at most four gives at most 75 against 79. Omitting the root leaves width at most five with raw at most 78. With the root, widths five and six add at least five and eight excess units respectively. |
| Twelve | With the root, the effective upper bound after the outside excess is at most 82. Without the root, widths at most six give at most 87. At width seven the outside and omitted-root excess total at least four, raising the requirement from 88 to at least 92 against raw at most 91. |

Hence a singly attached old vertex has at most six spokes. This immediately excludes the exceptional global support and the four-old support because both require a zero old deficit and positive old contacts. [Local arithmetic](Order67RootCoverageGroup408Arithmetic.lean) · [Ambient singleton cut](Order67RootCoverageGroup408Singleton.lean)

Now all five old vertices are chosen, with chosen outside set $U\subseteq B$. Set $Q=B\setminus U$. Let $N$ count old rows with at least two attachments in $Q$. The singleton correction gives $L\le D+N$ and $2N\le L$. When $0\in U$, any row attaching to $5$ is the singleton $\{5\}$, so $L+a\le D+N$. If $0\notin U$, the global budget forces $N\ge6-q$ while column capacity gives $L\le2(5-q)+1$, a contradiction.

With $0\in U$, capacity gives $L\le2(5-q)$. At $q=2$, the shortage at $5$ together with $L+a\le D+N$ forces $N\ge4$. At $q=4$, no row can have two contacts in $Q$ but the budget requires $N\ge1$. At $q=3$, equality requires $L=4$, $N=2$, and $a=0$. Both larger old rows equal the same pair of ordinary columns in $Q$. At $q=5$, all old deficits vanish, so every old row is empty. [Actual XII refinement](Order67RootCoverageGroup408Refinement.lean)

## The root rules out both layouts

The remaining calculation concerns outside supports on eight vertices. Empty old rows give outside cost lower bounds 16, 11, 6, 6, and 5 at outside widths zero through four. With a full pair $Q$, a root row retains at least four old vertices and hence at least one of the two full old rows. Neither column of $Q$ can be chosen. The optimistic outside cost allows two retained old contacts at each omitted column of $Q$, giving lower bounds 12, 8, 4, and 2 at outside widths zero through three. Width four is impossible. The selected old vertices contribute at least $p-3$ more deficit units when $p$ of them are chosen. These costs exceed every allowed root rank budget. Lean checks the small outside table and derives the contradiction from actual terminal witnesses. [Root-rank check](Order67RootCoverageGroup408Root.lean) · [Ambient exclusion](Order67RootCoverageGroup408.lean)
