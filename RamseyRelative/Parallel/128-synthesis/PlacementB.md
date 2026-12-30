# Placement B cannot attain equality

**Follow-up.** [Simultaneous replacements](SimultaneousReplacements.md) closes fourteen and proves $s+2r\ge16$ for placement B. The earlier reductions below are retained for reference.

**Theorem.** In the setting of [Four demands](FourDemands.md), placement B satisfies
$$
\boxed{s+2r\ge14.}
$$
Together with [placement A](PlacementA.md) and the degree identity, this excludes both twelve and thirteen for **every** choice of four supported edges. The proof uses the supported matching edges themselves. It works for any number of additional supported exits and does not require full sharpness.

## 1. One full neighbourhood can accept at most one replacement

Use one graph $G$ of safe cap at most $C$, pivot $v$, and four intrinsic safe $C$-sets $T_i$ in $R=G-v$ without an independent transversal. In placement B the matching in list order is $01,23,45,67$, the square is $0274$ in cyclic order, and the paths are $0167,2354$. Write $K$ for the eight ends. Assume $s+2r=12$. By the [degree identity](FourDemands.md#1-the-common-graph-and-the-incidence-bound), every end has degree $C$. Every vertex outside $K+v$ touching $K$ belongs to the union of the tops and sees at most two ends. Write $D_{ab}$ for the exterior vertices whose contact set in $K$ is exactly $ab$. Safety of the following neighbourhoods is always evaluated in $G$.

For a nonedge $ab$ of $K$, write $a\to b$ if $(N_G(a)\setminus\{v\})\cup\{b\}$ is safe. The neighbourhood is safe by four-clique exclusion. The only new contacts of $b$ are the common neighbours in $K$ and the class $D_{ab}$. The former are independent by triangle freedom of $K$, meet $b$ by edges marked at $v$, and have no edges to $D_{ab}$ by the two-contact bound. Thus
$$
a\to b\quad\Longleftrightarrow\quad D_{ab}\text{ is independent and every edge from it to }b\text{ is marked}.
$$
In particular an empty class suffices. So does a single vertex $w$ adjacent to $b$ and to every member of $D_{ab}$. Indeed the class then lies in the common neighbourhood of the edge $bw$, which is independent by four-clique exclusion.

**At most one arrow leaves each end.** If $a\to b$ and $a\to c$ for distinct $b,c$, add both after removing $v$. Their mutual edge, if present, is marked at $v$. A new triangle using both would need a neighbour of $a,b,c$ other than $v$, impossible outside $K$ by the contact bound and inside by triangle freedom when $bc$ is an edge. This gives a safe set of size $C-1+2=C+1$.

## 2. The two supported ends of one path use both allowances

For clarity, here are all independent triples on the other three matching edges for each omitted list.

| Omitted list | Triples |
|---|---|
|0|246, 256, 346|
|1|056, 057, 157|
|2|036, 037, 137|
|3|124, 125, 134|

A point of $D_{ab}$ in $T_i$ must meet every triple in row $i$ by its contacts, or it completes an independent transversal. Since every point has an owner, testing the rows gives

| Type | Only possible lists |
|---|---|
|06|0|
|01|1, 2, 3|
|17|3|
|67|0, 1, 2|
|12|3|
|26|0|

The edge $01$ in $T_0$ has a witness in $R$ by intrinsic safety. This witness cannot lie in $K$ and therefore belongs to $D_{01}$. Fix any such witness $w$. **Every member of $D_{06}$ sees $w$.** Otherwise the two points, together with the indicated pair on the remaining lists, give an independent transversal.

| Owner chosen for $w$ | Remaining representatives |
|---|---|
|1|57|
|2|37|
|3|24|

Each pair is independent and avoids $0,1,6$. This works simultaneously for the entire class $D_{06}$ with the same $w$. As $w$ sees $0$, §1 yields $6\to0$.

Likewise fix a witness of $67$ in $R$. Every member of $D_{17}$ sees it, using respectively $24,05,03$ for witness owners $0,1,2$. Thus $1\to7$. Neither argument requires the witness to have a unique owner.

## 3. One more arrow is unavoidable

$D_{12}$ and $D_{26}$ are completely joined. Otherwise a nonadjacent pair from lists 3 and 0, together with $3,4$ from lists 1 and 2, gives an independent transversal. Here $34$ is a nonedge and neither point sees either representative.

If $D_{26}$ is nonempty, any one of its members sees $2$ and all of $D_{12}$, giving $1\to2$. This contradicts $1\to7$. If $D_{26}$ is empty, then $6\to2$ directly, contradicting $6\to0$. This exhausts the cases.

Consequently no arrangement of supported exits can realize B at twelve. There is no need to choose compatible replacement rows, to assume that the four tops exhaust the family, or to pay a separator. For the combined bound, any eight-end graph with more than ten edges already gives $s+2r\ge14$ by the degree identity. The ten-edge cases are A and B.

## 4. A single unit of slack still fails

The preceding contradiction only needs the following local conditions after relabelling.

* The two internal vertices $1,6$ of the chosen path have full degree.
* Every exterior point seeing an internal vertex of that path and a corner in $\{0,7,2\}$ lies in the union of the tops and has exactly those two contacts in $K$.

Indeed all six types in §2 pair one of those internal vertices with one of those corners. The criterion in §1 is used only on such pairs. The two simultaneous additions at a given internal vertex are also corners from that set, so no exterior point sees the required three vertices. The corner $2$ may be either end of the other path by reflection, and either path may be chosen. These symmetries permute the matched lists together with their edges.

At thirteen the degree identity reads $g+b+h=1$. If $g=1$, choose a path with neither internal vertex deficient. If $b=1$, the sole exterior incidence outside the tops apart from the pivot cannot supply a pair. In both cases the local conditions hold.

If $h=1$, there is exactly one exterior point with three contacts, all other points having at most two. If its contacts miss the internal vertices of some path, use that path. Otherwise it sees an internal vertex on each path, leaving at most one corner among its contacts. If there is no corner, either path works. If there is a corner, choose the path **opposite** that corner (the path not containing it), and take the other end of the unchosen path as the target labelled $2$. The exceptional corner is then labelled $4$ and the three-contact point affects none of the required pairs. This proves the same contradiction at thirteen.

Thus every four-demand obstruction has $s+2r\ge14$. In particular disjoint tops need at least fourteen single-contact points, and with no such points one needs at least seven repeated memberships. Attainment at fourteen and larger minimal families remain open.
