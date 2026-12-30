# The four-demand boundary at fourteen

**Follow-up.** [Simultaneous replacements](SimultaneousReplacements.md) closes fourteen and proves $s+2r\ge16$ for placement B. The earlier reductions below are retained for reference.

Continue [Four demands](FourDemands.md), [A](PlacementA.md) and [B](PlacementB.md). Work with a single pivot $v$ and four intrinsic safe $C$-tops of $R=G-v$ with no independent transversal in one minimum-marked first failure. All edge marks in neighbourhood arguments are evaluated in $G$. The argument also works without full sharpness.

**Result.** At $s+2r=14$ every choice of four supported edges must have placement B. All eight ends have full degree, and every exterior contact belongs to the four tops. There must be either one exceptional vertex of type $0123$ up to symmetry, or two exceptional triples in the families of §5. In the first case one point is the unique surviving witness of two matching edges. These are necessary conditions. The remaining configurations are not asserted realizable.

## 1. Local tests

Use matching $01,23,45,67$ in list order, induced link $K$ on their eight ends, and $U=\bigcup_i T_i$. Exterior means outside $K$ and $v$. Write $D_p$ for points of exact contact type $p$ in $K$. The degree identity is
$$
14=2|E(K)|-8+g+b+h,
$$
where $g$ sums degree deficits from $C$ at the ends, $b$ counts exterior contacts outside $U$, and $h$ sums $(d_K-2)_+$ on $U-K$. Thus there are ten or eleven edges.

Here are the two rules used in the calculations. For type $p$ in $U$, its possible owners are the rows $i$ for which $p$ hits every independent triple on the other matching edges. For types in distinct rows $i,j$, an independent pair on the remaining edges avoiding both types forces adjacency and distinctness. We write $p\sim q$ if this works for every possible pair of owners, specifying a restricted owner by a subscript when needed. This is a complete join on actual points. The [finite check](fourteen.py) verifies the table uses below by these rules.

For a nonedge $ab$ write $a\to b$ when $N_G(a)-v+b$ is safe. If all exterior common neighbours have exact type $ab$, it suffices that $D_{ab}$ be empty or that some point seeing $b$ sees all of $D_{ab}$. In the latter case this class is independent by four-clique exclusion and all its contacts to $b$ are marked. Common neighbours inside $K$ are independent and cannot meet this class. Two additions at one full end contradict the cap if they work together. Their mutual edge, if present, is marked at $v$. Only a common neighbour of the source and both targets could produce a new triangle, impossible in $K$ by triangle freedom and outside whenever one source-target pair has only exact two-contact witnesses. See [B §1](PlacementB.md#1-one-full-neighbourhood-can-accept-at-most-one-replacement).

## 2. Placement A closes

By the [A equality conditions](PlacementA.md) the sole extra common neighbours for $03$ and $12$ are link points, one per pair. Hence $1\to2$ and $2\to1$ since the point for $12$ sees $v$ and its two contacts are marked. The point for $03$ is either $035$ in row 1 or $036$ in row 0.

* In the first case $035\sim02$ by representatives $1,7$ (type $02$ belongs only to row 2). Thus $2\to0$ as well.
* In the second case $036\sim13$ by $2,4$ (type $13$ belongs only to row 3). Thus $1\to3$ as well.

Neither exceptional point contains $02$ or $13$. In each case the new arrow works with the first, contradicting full degree.

## 3. Eleven edges close

Here $g=b=h=0$. Up to permuting and reversing matching edges there are two possibilities. The [check](fourteen.py) enumerates every choice of seven additional edges from the 24 nonmatching pairs, retaining degrees two or three, triangle freedom and no independent matching transversal. The resulting 384 labelled graphs equal the union of the relabellings of these two rows.

| Link | All edges |
|---|---|
| L | 01 02 04 13 16 23 27 35 45 46 67 |
| M | 01 02 04 13 16 23 27 35 45 47 67 |

In L, $47$ and $56$ have no possible owners. Thus $7\to4$ and $5\to6$. If $D_{37}$ is empty we also have $7\to3$. Otherwise $37\sim57$ gives $5\to7$. Both cases contradict the cap.

In M the matching witnesses in $D_{67},D_{45}$ exist by intrinsic safety. The joins $17\sim67$ and $34\sim45$ give $1\to7$ and $3\to4$. Hence $D_{14},D_{37}$ are nonempty to avoid a second arrow. Now $14\sim46$ and $37\sim57$ give $6\to4$ and $5\to7$. No arrow between 5 and 6 is possible. In particular there can be no point of type $06$ in row 2, since $06_2\sim56$ would give $5\to6$. The only remaining owner for $06$ is row 0. But $06_0\sim01$ and the matching witness in $D_{01}$ give $6\to0$, a contradiction.

## 4. Eight tests on B

Use the paths $0167,2354$ and the square $0274$. The internal pairs are $16,35$. For each pair $a,c$ and each square corner $b$ test the two classes $D_{ab},D_{cb}$. The eight tests, written $abc$, are
$$
601,176,523,345,\qquad126,146,305,375.
$$
The first four are called path tests and the last four cross tests. In each test $ab\sim cb$ by the two rules of §1. A test is clean if every exterior contact with $b$ and either internal point has exact two-contact type and belongs to $U$.

A clean path test forces $a\to b$ since $cb$ is a supported matching edge. A clean cross test forces at least one of $a\to b,c\to b$. If both classes occur both arrows work, and if one is empty its source has the arrow. These additions at the same source work **all together** by §1, since $K$ has no triangle. Hence a source of deficit $d$ can receive at most $1+d$ additions. The number of spoiled tests is at least $4-g$.

An exterior point with $i$ internal and $j$ corner contacts affects at most $ij$ tests. Only totals three and four can contribute to $h$ at this budget. Their maxima are respectively two and four tests. A point outside $U$ has at most two contacts and spoils at most one test per two contacts. Thus
$$
4-g\le \#\text{spoiled}\le 2h+b/2,\qquad g+b+h=2.
$$
It follows that $g=b=0,h=2$. Exactly four tests are spoiled with no overlap, and each internal point has exactly one clean addition. Each path has two spoiled tests. A clean cross test has precisely one empty class, since both empty or both nonempty would give two arrows. A spoiled test cannot provide even one further compatible addition.

## 5. Removing a second vertex

An exceptional point has either three contacts (two such points) or four (one point). Each must hit its maximum number of tests. A four-contact point therefore sees one internal point on each path and two corners. A triple sees either one internal point on each path and one corner, or one internal point and two corners.

Suppose an exceptional point $z$ sees internal $a$ and corner $b$ in a spoiled test $abc$ (reverse a cross test as needed). After removing $v,z$ from $N_G(a)$, corner $b$ can be added in either of the following circumstances.

* For a path test with $a$ the nonmatching source, $cb$ has its ordinary matching witness. Indeed $z$ misses $c$ and no other exception can touch that test.
* For a cross test $D_{cb}$ must be nonempty. Otherwise $c\to b$ would work alongside the clean addition at $c$. The ordinary join therefore suffices after deleting $z$.

In both cases only ordinary contacts remain for the added corner. If this happens twice at the same $a,z$, return both corners and the clean addition. All three work together by the same triangle check, giving $C-2+3=C+1$.

Consequently a four-contact point cannot see both corners of one path, since the other path supplies two cross additions at the same source. It sees one corner per path. On each path its corner must be matched to its internal point, else that internal point has both a path and a cross addition after deletion. Relabel to $0123$. The ordinary classes $D_{01},D_{23}$ must be empty, since either would give the corresponding clean-style path arrow from $6$ or $5$ even before removing the exceptional point. Thus **the same point witnesses both matching edges uniquely in $R$**. Its possible owners are rows 2 and 3. The clean tests force $1\to7,3\to4,6\to4,5\to7$, hence $D_{46}=D_{57}=\varnothing$.

For two triples the remaining families are as follows.

1. Each triple sees one internal point on each path and a single corner. The two corners are distinct because the tests do not overlap.
2. Each triple sees one internal point and the two corners of its own path, with one triple per path. Up to reflection the types are $017,234$. They are the unique surviving witnesses for $01,23$ respectively, by the same ordinary-witness argument.

Indeed a triple with one internal point and two opposite-path corners gives two cross additions after deletion. If one corner is on each path and the internal point is unmatched to its own corner, deletion gives a path and a cross addition at that point. In the matched case relabel the triple to $012$. Its possible owners are 1, 2 and 3. It sees every point of $D_{06}$ by representatives $57,37,34$ respectively. Thus $6\to0$ works before deletion, since the exceptional point itself misses 6. This contradicts the clean addition at 6.

The two families cannot mix since the first kind spoils one test per path and the second spoils two on a single path. The argument gives necessary conditions only. It has not produced descent for all of B at fourteen.
