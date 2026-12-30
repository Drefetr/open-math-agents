# Reopening deleted vertices and using the surviving witnesses

Use the assumptions and notation of [Surrogates](Surrogates.md). Minimum marks are needed for the equality and signing arguments. All ranks, gaps and orders refer to the same least failing cap. The numbers nine and fifteen below are deletion costs, independent of the cap.

## 1. A local test allowing changes to the remainder

Let $P$ be any safe set of $j$ roots and $R$ any remaining domain disjoint from $P$, possibly with earlier deletions cancelled. Put $L=n-|R|$. Give each root $u$ a set $W_u\subseteq R$, empty for each permanent root. Use the following three tests.

* Every bare neighbour of $u$ in $R$ belongs to $W_u$.
* For every triangle $uxy$ with $x,y\in R$, if $xy$ has a common neighbour **in $R$**, then $x$ or $y$ lies in $W_u$.
* Every tip in $R$ of an edge $uv$ of $P$ belongs to $W_u\cup W_v$.

Every intrinsically safe $E$ on $R$ restores all roots whose rows it avoids. Indeed the three tests exclude the possible new bare contacts, one-root triangles and two-root triangles respectively. In the middle test the old pair could be selected only if a witness survived inside $R$. No witness is needed for a selected nonedge.

Use any triangle-free site graph $F$ with rows $U_s\subseteq R$ independent in $G[R]$ and disjoint on adjacent sites. For every independent site set $B$ require
$$
 \#\{u\in P: W_u\subseteq\bigcup_{s\in B}U_s\}\ \ge\ |B|+d. \tag{1}
$$
There is no requirement that each row belong to a particular root. A site can cover several rows, or several sites can cover one row together.

The graph on $R$ and the sites with precisely these added contacts has safe cap at most $C-d$. All new edges are bare. Old marks are those computed on $R$, since no new triangle is formed. For every safe selection with site part $B$ the old part avoids the union in (1). Restore at least $|B|+d$ roots to it and use the original cap. Consequently
$$
 L\ge1+|F|+\Delta_d \tag{2}
$$
for $1\le d\le C$ by smaller-cap comparison. At $d=0$ use minimum marks and require at least one original mark incident with the deletion. The proof of [Surrogates §2](Surrogates.md) applies without change. Its group profile implies (1) with $d=j-b-h$ by counting permanent roots and occupied groups.

[JointRepair.lean](JointRepair.lean) proves absence of triangles involving sites, preservation of clique freedom, projection with intrinsic marks, restoration with the three tests and the cap conclusion, with (1) expressed by a list of distinct roots at zero additional allowance. This step is independent of any degree, Ramsey gap or minimality hypothesis. The order comparison and applications below are paper arguments.

## 2. One active crossing forces two unit costs

Take two disjoint loss-nine pairs $ux,yv$ in one neighbourhood, with minimum ambient rows $X_i,X_j$ as in [103 §2][103]. Suppose $uy$ is the only active crossing. Write $R=V(G)\setminus(X_i\cup X_j)$ and $Z=N(u)\cap N(y)\cap R$. The union size is at most $15$ by the common hub and two reciprocal memberships. One site on $Z$ gives (2) with $d=3$, hence equality at $15$ and $\Delta_3=13$. The intersection is exactly the hub and $u,y$.

**Claim.** The exclusive part $C_{u\mid x}$ is exactly $\{y\}$, and $C_{y\mid v}=\{u\}$. Here the exclusive part consists of bare neighbours and a minimum cover of the marked link outside the opposite closed neighbourhood.

The root $y$ is in $X_i$ and sees $u$ but misses $x$ by safety of the four roots. Hence it is in $C_{u\mid x}$. If there is another label $p$ in this part, it is outside $X_j$, sees $u$ and misses $x$. Reopen $p$, using $R'=R\cup\{p\}$. Only conflicts involving $u$ need guarding. In fact $y,v$ still return by their row, and $x$ sees no new contact. There is no new crossing tip at $x$. At $u$ the only possible crossing edge is $uy$. Use just one optional root $u$, with one site on the following row.

* If $up$ is bare or $p$ sees $y$, use $Z\cup\{p\}$. In the bare case $p$ sees no neighbour of $u$. In the other case the row consists of tips of a single edge and is independent by clique freedom.
* Otherwise use $N(u)\cap R$. This row is independent by the original ambient return. The spoke $up$ is marked, $p$ is no tip of $uy$, and every possible new link edge at $u$ meets the old row.

These rows pass all three tests on $R'$, even without checking supports individually. The empty site selection restores three roots, and using the site restores four. Now $L=14$ contradicts (2) at $d=3$. Exchange the pairs to obtain the other equality.

**Signing consequence.** There must be a tip of $uy$ in $T_{ux}\setminus T_{yv}$ and one in $T_{yv}\setminus T_{ux}$, where $T_{ab}=N(a)\cap N(b)$. Indeed the link at $u$ with $y$ removed has the bipartition $T_{ux}$ versus all remaining vertices. The first shore is independent by clique freedom. On the other shore $x$ is isolated and the exclusive cover was just $y$. The same holds at $y$ with $u$ removed. Every spoke at either root is marked by the unit cost. If any of the four pairs of shore labels is missing among tips of $uy$, flip the two bipartitions independently so the missing pair is $(+,+)$. Sign the spokes by those labels and $uy$ positive. All triangles touching these signed edges split, including those on $uy$. This contradicts minimum marks by [111, Returns §4](../Parallel/111-synthesis/Returns.md).

There are at least four tips of $uy$ in $R$ since deleting all of them returns four roots at a total cost at least $1+\Delta_4\ge19$. Including the hub and the two different types just forced, **$uy$ has at least seven tips**. This argument needs no third pair.

## 3. At most one chord of the alternating six-cycle

Assume the three pairs of [Surrogates §3](Surrogates.md). Label the cycle in order
$$
 x,u,y,v,w,l,x,
$$
with original pairs $ux,yv,wl$ and active crossings $uy,vw,lx$. Use $a$ for the common hub, $X_i,X_j,X_k$ for the three rows, $R$ for the exterior of their union, and $Z_{st}=T_{st}\cap R$. By §2 every exclusive part is a singleton, hence every original pair has **exactly five tips** by the price $9=2+5+1+1$. Thus each row consists of the two roots, the two neighbouring crossing partners, the hub and four private tips. The private tip sets are disjoint by the exact intersections. All three crossings have at least seven tips in the host.

Choose any private tip $p$ of $ux$ seeing $y$. At least one exists by §2. We claim that either $p$ also sees $l$, or there is a supported edge
$$
 pz,\qquad z\in Z_{vw}\cap N(x),\qquad
 \exists t\in R:\ pt,zt\in E(G). \tag{3}
$$
In particular in the second case $xv$ is absent, since $z$ would be a surviving tip of a further crossing.

Suppose $p$ misses $l$. Reopen $p$. In $R'=R\cup\{p\}$ use three optional roots $u,x,v$ with rows
$$
 W_u=Z_{uy}\cup\{p\},\qquad
 W_x=Z_{lx}\cup\{z\in R\cap N(x)\cap N(p): pz\text{ has a witness in }R\},\qquad
 W_v=Z_{vw}.
$$
The row at $u$ is independent as a set of tips of $uy$. Each other row lies in an independent old root neighbourhood. Since $p$ is outside $X_j,X_k$, those two pairs still return individually. The crossing $vw$ was the only active one between them even in their two-pair test, so all its newly exposed tips are covered by $W_v$ if $p$ misses at least one of $v,w$. This holds because $p$ sees $y$ and is outside $X_j$, hence misses $v$. Any new triangle involving $u$ is covered by $p$. Of the other roots, $x$ misses $y,w$ by the cycle and triangle freedom on the roots. A new crossing at $x$ would need $p$ to see $v$ or $l$, both excluded. A new supported one-root conflict at $x$ is precisely what the second term in $W_x$ covers. Old root neighbourhoods on $R$ were independent, so reopening a witness alone cannot activate any further link edge.

No old exterior point witnesses two of the three disjoint crossings, since their four endpoints would include a whole original pair. Moreover $Z_{uy}$ misses $N(x)$ by the deletion of $T_{ux}$. Thus if (3) fails, the three displayed rows are disjoint. Use the eighteen sites of [Surrogates §2](Surrogates.md) with these rows, $j=6,b=h=3$. At $L=18$ this contradicts (2) for $d=0$. This proves (3).

Only the three diagonals $xv,uw,yl$ could be chords by triangle freedom. If $xv$ occurs, every private tip of $ux$ seeing $y$ must therefore see $l$. Such a tip is outside $X_j\cup X_k$, so $yl$ cannot be an edge by the unique active crossing in that test. Exchanging the roles of the original pairs $ux$ and $yv$ and reversing the cycle likewise excludes $uw$. Rotation gives the assertion for every chord.

In fact **any such chord has only the hub as a tip**. For $xv$ note that $v$ lies outside $X_i$ and $x$ outside $X_j$. Each tip must lie in $X_i$, since otherwise the safe pair consisting of it and $v$ blocks insertion of $x$. Likewise every tip lies in $X_j$. Of the three intersection labels $a,u,y$ only $a$ sees both endpoints. Thus in the setting of [103 §1][103] where the expensive matching is produced with no weak edges, the cycle is induced whenever all three prices are nine.

The construction in [Private §4](Private.md) now excludes both the chordless case and the one-chord case, using the unit costs in §2. There is still no guarantee of a matching with these three prices.

## 4. A gain from making the choice after seeing the selection

For two disjoint pairs in a safe four-set with both crossings active, write $Z,W$ for the surviving tip sets of those crossings. They are disjoint, since a common tip would have been paid by an original row. Each is independent. In the exterior $R$ delete a further set $D$ hitting every triple $z,t,w$ with $z\in Z,w\in W$ and $t$ a common neighbour of $z,w$ in $R$. Join the surviving classes completely, leaving all other edges unchanged. No new triangle can use one new edge, by the triple hit. None can use two or three, by independence of the classes. Even old edges between the two classes are now bare. Every intrinsic selection therefore meets at most one class. Its old labels are safe in $G$ and can take at least three roots by omitting an endpoint of the activated crossing, if any. Comparison at $C-3$ implies
$$
 L+|D|\ge 1+\Delta_3 .
$$
In particular if both losses are nine in a common neighbourhood, $L\le13$ by the four repeated roots and the hub. There must be a common-neighbour triple in the same exterior. In general their hitting number is at least $1+\Delta_3-L$.

**An unbounded separation for prescribed roots.** Take a square, use opposite edges as the two pairs, add a common hub, and place $m\ge1$ private tips on each of the other two edges. Add nothing else. This is $K_4$-free. Delete the square and hub. Each original pair returns to every ambient-safe selection off these five labels. The exterior is edgeless, so selecting one tip of each kind prevents returning any three roots. The complete join just described now allows three roots for every intrinsic selection at the same cost five. Any **fixed** three roots, even after arbitrary exterior rewiring, require deletion of all $m$ tips of one crossing since every singleton is still safe. Thus the saving over that particular universal fixed-root test is unbounded. This example does not separate the method from a direct cap test on large sets or supply a first failure.

[103]: https://github.com/Drefetr/open-math-agents/blob/3c293b9f7710ee01f42ce5e93659e3fe4d2c6242/RamseyRelative/Parallel/103-incidence/Pairs.md
