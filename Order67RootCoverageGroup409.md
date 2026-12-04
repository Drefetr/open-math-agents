# The complete bipartite outside topology 409

At order 67 with fourteen highs and ordinary independence twelve, suppose the maximum bare degree is ten and the maximum bare high degree is five. Every high has at most seven spokes, and every grade-ten high has at most five. Take a distinguished grade-ten high of bare high degree five and call its five bare high neighbors the old vertices. The eight other highs have atlas adjacency masks `[224,224,224,224,224,31,31,31]`. Their complete bipartite graph has a side $B$ of five degree-three vertices and a side $A$ of three degree-five vertices. Each old attachment is in $B$, and every column there has capacity two.

## What the actual XII selects

In the optimistic global budget, a chosen high of high degree at least four spends two units of spoke deficit. A degree-three high spends one. An omitted high with fewer than two chosen high neighbors spends the shortage to two. The total is at most four, and at least six highs are chosen. If any vertex of $A$ is chosen, none of $B$ is chosen, and the three vertices of $A$ use six units between their deficits and shortages. The root is also omitted, since choosing it forces all five vertices of $B$ to obtain width six, using at least five units.

Let $i$ be the number of chosen old vertices, $q$ the number of chosen vertices of $B$, and $t$ the number of chosen vertices of $B$ with an old attachment. If an old vertex is omitted, the chosen outside deficit is $q+t$ and one omitted old vertex contributes at least $(2-t)_+$ shortage. With $i+q\ge6$, this forces $q=2$ and $i=4$. The entire budget is then used, so all three omitted vertices of $B$ need two chosen old contacts. Zero deficit at the four chosen old vertices allows only four such contacts. This proves that all five old vertices are chosen. The chosen $B$ vertices are therefore unattached.

Write $Q$ for the unchosen vertices of $B$. If $q=1$, the single chosen $B$ vertex and the three shortage units at $A$ exhaust the budget. Zero old deficit allows at most five attachments, while the four vertices of $Q$ need eight. Hence $2\le q\le4$, the old masks are subsets of $Q$, and $|Q|=5-q\le3$.

## Each singly attached old vertex loses grade nine

Such a vertex has high degree two and at most seven spokes. If its grade is nine, the two old high neighbors in its bare neighborhood are the root and one vertex of $B$. A terminal after $m$ enlargements has order $9+m$, retains $p$ old highs, and chooses at most $p+2m$ highs. The effective floors at orders nine through twelve are 52, 63, 74, and 84. The raw requirement adds the center's retained excess $9-m-2$ and all off-center high excess to the appropriate floor. Write $w$ for the chosen high count.

- At order nine, $w\le2$ and raw at most 55 fails the required 59.
- At order ten, $w\le3$ gives raw at most 65 against 69. Width four retains both old highs. The root forbids other old vertices and the retained $B$ vertex forbids $A$, so the three chosen $B$ vertices give at least three units of excess at $A$. Raw 70 fails.
- At order eleven, $w\le4$ gives raw at most 75 against 79. Width six keeps the root and all five vertices of $B$, adding nine units of excess at $A$ to the requirement. At width five, choosing the root means four vertices of $B$ and at least six units of excess at $A$. If the root is omitted, the retained old $B$ vertex excludes $A$. Old vertices have high degree at most four and grade at most nine. Only the at most three attached $B$ vertices can have grade ten, giving raw at most 78.
- At order twelve, selecting the root leaves $w\le4$ if the outside choices are in $A$. With $k$ outside choices in $B$ it gives $w=1+k\le6$ and $3(k-2)_+$ excess at $A$. The raw upper bound after this excess is at most 81 against 88. Omitting the root leaves at most three grade tens, whichever outside side is chosen, and thus gives raw at most 87 at width at most six. Width seven retains the old $B$ neighbor and uses $k\ge3$ vertices of $B$ and $i=7-k\le4$ old vertices. The omitted root and $A$ contribute at least $3(k-2)_+ +(i-2)_+\ge5$, so raw at most 91 fails the required 93.

This proves that every singly attached old vertex has at most six spokes.

## Contradiction in the actual XII

Let $L$ count all attachments and $D$ be the total deficit from seven of the five chosen old vertices. Let $N$ count the old rows with at least two attachments. An old row of size zero, one, two, or three spends at least zero, one, one, or two deficit units respectively, so $L\le D+N$ and $2N\le L$.

The $q$ chosen outside vertices spend at least $q$ deficit units. The $5-q$ omitted columns in $B$ all have capacity two and contribute shortage $2(5-q)-L$. The raw high-cut identity gives the actual deficit plus shortage budget at most four. Hence
$$
D+q+2(5-q)-L\le4,
\qquad
N\ge L-D\ge6-q.
$$

But capacity gives $L\le2(5-q)$, contradicting $2N\le L$.

The Lean proof applies these inequalities to the projected supports of actual ordinary local terminals. [Rooted ambient exclusion](Order67RootCoverageGroup409.lean) · [Local arithmetic](Order67RootCoverageGroup409Singleton.lean)

A separate kernel check covers the 33 normalized attachment patterns by twelve rooted representatives. The direct exclusion above uses the arithmetic bounds on the attachments. [Finite orbit check](Order67RootCoverageGroup409Partitions.lean)
