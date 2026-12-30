# The first surviving configurations at sixteen

**Result.** The [lower bound of sixteen](Fifteen.md) stands. At equality every surviving cubic link has exactly one simultaneous replacement at each end. There are four labelled patterns across the two links. Three require four distinct bare contacts. The fourth requires eight pairs of completely joined classes, with at least sixteen distinct triangles. The noncubic cases satisfy the budget table in §3. None of these necessary configurations is a construction of a first failure.

## 1. Cubic links

Use the same graph, pivot $v$, eight ends $K$, union $U$ and four intrinsic tops of $G-v$ as in [Four demands](FourDemands.md). Matching edges $01,23,45,67$ belong to lists $0,1,2,3$ respectively. Let $D_p$ denote exterior points with exact contact set $p$ on $K$, excluding the pivot. Write $ab$ in a replacement row for the assertion that $N_G(a)-v+b$ is safe in $G$. These rows describe actual safe additions. They are independent of which containing top is chosen to label a point.

The first cubic link was [excluded directly](Fifteen.md#4-verification-and-next-boundary). The other two have edge sets

| Link | Edges |
|---|---|
| C2 | 01 02 04 13 16 23 25 37 45 47 56 67 |
| C3 | 01 02 04 13 16 23 27 35 45 47 56 67 |

The degree identity gives $g=b=h=0$. Thus all end neighbourhoods are full. Every exterior point seeing an end belongs to $U$ and sees at most two ends. No two additions can coexist at one source by [placement B §1](PlacementB.md#1-one-full-neighbourhood-can-accept-at-most-one-replacement) and the same triangle argument for either cubic graph. The local constraints in §4 force exactly these possibilities, with one addition at each source.

| Case | All directed replacements | Weak link edges forced by the check |
|---|---|---|
| C2 | 03 12 21 30 41 53 60 72 | 02 13 |
| C3a | 03 12 21 30 41 52 60 73 | 02 13 |
| C3b | 05 17 26 34 46 57 64 75 | 47 56 |
| C3c | 03 12 21 30 46 57 64 75 | none forced |

A weak edge has only the pivot as witness. For example in C2 the only admissible owners of $02$ are 2 and 3, and the verifier excludes both. Each replacement gives an equal-size safe set in $G$. It need not be an intrinsic top after deleting $v$.

## 2. Two different ways to block the next addition

**Bare contacts.** For the following four replacements in each row the entire class $D_{ab}$ is owned by the top containing $b$ as a matching endpoint.

| Case | Replacements $ab$ |
|---|---|
| C2 | 41 53 60 72 |
| C3a | 41 52 60 73 |
| C3b | 05 17 26 34 |

Indeed the excluded labels in the verifier rule out every other owner. Because the replacement row is fixed by the graph, any alternative choice of owner must satisfy that same exclusion. Consequently each such class is independent. The reverse replacement $ba$ must fail. The common neighbours inside $K$ are independent, have marked contacts to $a$ and see no point of $D_{ab}$. Therefore some $x\in D_{ab}$ has **bare** edge $ax$ while $bx$ is marked in $G-v$ by intrinsic safety. These are four distinct points. For example C2 needs a point of type $14$ in $T_0$ with bare contact to 4 and a surviving witness for its edge to 1. This point cannot be in the link of $v$.

**Split ownership in C3c.** Every row of this table is required simultaneously.

| Type | Two owners |
|---|---|
|05|1, 2|
|06|0, 2|
|14|0, 3|
|17|1, 3|
|25|1, 3|
|26|0, 3|
|34|0, 2|
|37|1, 2|

For each type both labels are required by the replacement constraints. The independent-pair test forces the two classes to be disjoint and completely joined. For instance for $05$ the remaining lists 0 and 3 can use $1,7$. Each shore is independent, since an internal edge and any point on the other shore would form a four-clique with a contact end. In particular there are at least sixteen exterior points. Each cross edge gives two triangles, one with each contact end. They are distinct across the eight types. In a fully sharp failure these require at least sixteen distinct sharp witness sets, since such a set contains just one triangle. For a chosen cross edge the two tips must also satisfy the [simultaneous exchange-path test](FullySharp.md#1-the-three-tops-constrain-the-same-exterior). The verifier does not assume these exchanges can be realized.

## 3. Noncubic cases

Use the labels of [Fourteen](Fourteen.md). The table gives the remaining triples $(g,b,h)$ after necessary tests. Here $g$ is total end degree deficit, $b$ counts exterior incidences outside $U$, and $h$ sums excess contacts above two inside $U$. Strings in the last column list the deficient ends with multiplicity when $b=h=0$.

| Link | Remaining budgets | Deficits alone |
|---|---|---|
| L | 002, 020, 101, 200 | 57 |
| M | 002, 020, 101, 200 | 56 |
| A | 004, 022, 040, 103, 121, 202, 220, 301, 400 | 0123 |
| B | 004, 103, 202, 301, 400 | two units on each of $16,35$ |

For B the [simultaneous cost proof](SimultaneousReplacements.md#4-summing-the-four-cap-inequalities) must have equality everywhere. Corner deficits are impossible. Outside $U$ remove a point from internal neighbourhoods only if it touches both a corner and an internal point. This costs strictly less than its positive contribution to $b$, so $b=0$. For a point in $U$ with $i$ internal and $j$ corner contacts and $i+j>2$, equality requires $j=2$ or $j=1$ with $i\le3$. Indeed for $j=0$ it is unnecessary, for $j>2$ the removal cost is strictly smaller than $i+j-2$, and at a single corner the entire group can cost at most two. For deficits alone the string possibilities are 1133, 1135, 1155, 1336, 1356, 1556, 3366, 3566, 5566.

There is also rigidity when $g=h=0$ and $b>0$. In L the two exterior incidences outside the tops must be one point of type $57$, and in M one point of type $56$. In A the four incidences must be two points of types $03,12$ respectively. To see the last assertion, both pairs need common neighbours by [placement A](PlacementA.md). A single point of type $0123$ would have marked contacts and would have to see $v$ to prevent enlarging a full neighbourhood. That is impossible since its contacts contain an edge. The program checks that only the stated two-contact types can occur. In all three cases the corresponding pair has no ordinary co-witness and neither direction is available. Hence **both contacts of each of these outside points are bare**. The test is the same reverse-addition argument as in §2.

## 4. Reproducible finite check

[Sixteen verifier](sixteen.py) imports [fifteen.py](fifteen.py) and [fourteen.py](fourteen.py). Run from this directory with Python, assertions enabled and the python-sat package (tested with 1.9.dev15). The default backend is CaDiCaL 1.9.5. Set the environment variable LINK_SOLVER to glucose4 for the second backend. Graph names can be passed as arguments.

Each occupied label consists of a contact set and one chosen owner. Owner $-1$ denotes a point outside $U$. Only contacts of size at least two are needed. Positive-cost labels have threshold variables for their multiplicities and each costs its contribution to $b$ or $h$ per occurrence. Ordinary two-contact labels have unbounded multiplicity. Deficits use threshold variables too. Every matching edge requires a common exterior neighbour in the same assignment.

For each nonedge $ab$ introduce a Boolean for actual availability. Enforce the sufficient tests from [Fifteen §2](Fifteen.md#2-replacement-and-exclusion-rules). An owner argument or a common witness forced by independent representatives certifies the addition unless some common exterior point could meet a common neighbour inside $K$. A sole exceptional point seeing a neighbour of the target also certifies the addition in the absence of this obstruction. For every batch at a source impose the cap inequality unless an exceptional point sees the source and an adjacent target pair. The deficit variables then require at least the batch size minus one. The special two-pair conditions for A follow from [its charge argument](PlacementA.md). If the endpoints are full and the only common point outside $K+v$ has at least one marked contact to the pair, it must be in the link and hence have independent contacts and allow both directions. For an owned point at least one contact is marked by the same charge argument.

The program enumerates all cubic availability vectors, then checks each label under the fixed vector both present and absent. In its output 051 means type $05$ with owner 1. Noncubic budget queries impose separate upper bounds summing to the degree-identity total. This relaxation may leave unused cost. In particular outside single contacts need no variables. Positive answers are only necessary-test survivors. The pure outside and pure deficit projections are checked separately. The two SAT backends agreed on these tables. This is a computational check of a symbolic local argument, not a formalization in Lean.

**Scope.** The four cubic rows and noncubic budgets are barriers for these tests. There is no constructed first failure at sixteen and no proof of a bound of seventeen. The next unresolved compatibility condition in C3c is whether the eight complete joins admit their sharp triangle witnesses and the two exchange paths per cross edge in one graph satisfying the cap.
