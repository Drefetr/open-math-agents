# Induced diamonds on demand at a common hub

[RainbowReturns](RainbowReturns.md) locates edges with many common neighbours. Here we use **all the large tip pools at one hub**, with the next pool chosen after the preceding records. We also handle the dense bare alternative. Each step either gives a smaller-cap reduction in the original graph or finds a new bare edge or induced diamond. For a least failure there is a long sequence on which every choice of local returns works with the same intrinsic near-maximum.

The new points compared with [WholeGroups](WholeGroups.md) and [CommonTipPacking](CommonTipPacking.md) are the prescribed overlapping pools, separation from the other owners and the ability to insert the exterior support itself. We use single owners, and do not require simultaneous certification of prescribed pairs of owners.

## 1. Finite construction and price

Freeze original forbidden sets in a four-clique-free graph $G$ of safe cap $C$ and order $N$. Safety forbids triangles and edges without a common neighbour. Each neighbourhood is safe, so degrees are at most $C$. For $1\le j\le C$ put $B_j=N-M(C-j)$ with $M$ the triangle-free Ramsey order. Assume $N>M(C)$ and smaller-cap comparison. A deletion of fewer than $B_j$ vertices leaving intrinsic cap at most $C-j$ is a contradiction.

Take any originally safe set $U$ and a deletion $D_0\supseteq U$. Set $H_0=G-D_0$. Require
$$
             |N_G(v)\cap U|\le L\qquad(v\in H_0).                    \tag{1}
$$
One can enforce (1) after any preliminary deletion by paying at most $|U|C/(L+1)$ additional vertices, counting incident edges. Write $L\ge1$ for an integer. At a step, request **any independent** $P\subseteq U$. A record has owner $x\in P$ and exterior points in the current induced remainder $H=G-D$. There are two possibilities.

* An originally bare edge $xa$. Its evidence is $a$.
* A triangle $xab$ with $ab$ supported by $z$ in $H$. Its evidence is $a,b,z$. These four points induce a diamond since $xz$ is impossible.

Start at $D_0$. Use a fresh owner with no adjacency to previous exterior evidence. After choosing a record enlarge $D$ by the closed neighbourhood in $G$ of **all** its points, including its owner and any $z$. Thus different records are disjoint and have no edges between them except possibly between owners. Such edges are allowed. At each step at most $1+3L$ members of $U$ become unavailable as owners (used or adjacent to evidence), and the bill increases by at most $4(C+1)$.

The largest local returns we use are $\{x\}$ for a bare edge and $\{x,a,z\}$ for a diamond. The latter is safe since $xz$ is absent and both other edges have original support. Let $g$ be their total size so far. They are jointly safe because the owners belong to $U$ and there are no other cross edges. They are anticomplete to $H$.

**Stopping test for this procedure.** Let $A$ be the currently eligible members of $P$ that have no record in $H$. Every intrinsically safe selection of $H$ can take back all of $A$ and the preceding local returns simultaneously in $G$. Indeed a triangle with one new owner would have its opposite edge supported in $H$ by intrinsic safety, giving a record. Original bare neighbours would give records directly. Two new owners are nonadjacent. Edges to earlier owners do no harm since all owners are in $U$, earlier evidence avoids $A$, and earlier owners have no contact with $H$. Thus
$$
             s(H)\le C-g-|A|.                                       \tag{2}
$$
Here $s$ denotes intrinsic rank. This is an actual reduction whenever $g+|A|\ge j$ and $|D|<B_j$. In a least failure, at that price **fewer than $j-g$ eligible owners lack records**. Checking the records requires only the bare contacts and the actual triangles and surviving tips.

In particular suppose all requests have size at least $p$ and
$$
     |D_0|+4t(C+1)<B_j,\qquad
     p-(1+3L)t\ge j.                                                 \tag{3}
$$
Then $t$ steps are possible. The pool can change at every step, depending on all previous choices. Any eligible record can be used. No assumptions on how different pools intersect are needed.

## 2. One near-maximum and all simultaneous exchanges

After the last step take an intrinsic maximum $R$ of the remainder. By (3), $|R|\ge C-j+1$. Write $b$ for the number of bare records and $v$ for the number of diamonds, so $t=b+v$. Form
$$
             T=R\cup\bigcup_{\rm bare}\{a\}
                  \cup\bigcup_{\rm diamond}\{a,b'\},                 \tag{4}
$$
where $b'$ denotes the second endpoint of the diamond spine. This is intrinsically safe in **the same $H_0$**. All spine tips $z$ are still present there, and the restored pieces are pairwise anticomplete and anticomplete to $R$. Induced edges of $R$ keep their supports. The only edges in $T$ from the added records are the disjoint spines.

Independently at each bare record use either $a$ or $x$. At each diamond keep the spine, or take $x,z$ and either one of the spine endpoints. **All combinations are originally safe.** In particular inserting both tips of every chosen diamond costs exactly one omission per chosen diamond and gains one point each, with no contact between different evidence sets. Consequently
$$
       |T|=|R|+b+2v,\qquad v\le C-|T|,\qquad b+3v\le j-1.             \tag{5}
$$
The final inequality also follows from (2) with no additional owners. The alternatives using deleted owners are comparisons in $G$, not in $H_0$. More generally every intrinsic survivor in the final remainder works in (4), with its own size in (5).

The exact bill can be much smaller than (3). For any prefix delete just the union used in the procedure. A sufficient test is $|D|<B_{b+3v+|A|}$ for a positive drop at most $C$ using (2). This credits reused neighbourhoods once. The worst-case estimate (3) alone need not pay for (5).

## 3. Application to both alternatives at Ramsey order

Let $l=\log C$. In the first row of [RainbowReturns §3](RainbowReturns.md#3-a-robust-core-on-the-same-near-maxima), take any vertex $h$ in the resulting core $J$. In the triangle case choose $U=N_G(h)$. For **every** $hy\in E(J)$ the request
$$
                  P_y=N_J(h)\cap N_J(y)
$$
is independent by four-clique exclusion and has size at least $p=\lfloor c_0 C/l^2\rfloor$ for a fixed $c_0>0$. In the bare case use the independent pool $U=P=N_J(h)$, with $p=\lfloor c_0 C/l\rfloor$. Two bare neighbours of $h$ cannot be adjacent. All subsequent tests use $G$, regardless of the status of any edge in $J$.

Start by deleting $N_G[h]$ and enforcing (1). In particular exterior evidence is anticomplete to the hub and avoids every requested spine endpoint lying in $N_G(h)$. With $a=2$ for the triangular case and $a=1$ for the bare case take
$$
 j=\lfloor p/2\rfloor,\qquad L=\lceil K l^{2a+1}\rceil,\qquad
 t=\left\lfloor\frac{p}{4(1+3L)}\right\rfloor.
$$
Indeed $B_j>M(j)=\Omega(C^2/l^{2a+1})$ by disjoint union and [Ramsey growth](RankLoss.md). Enforcing (1) costs at most $C^2/(L+1)$, below one quarter of this lower bound for fixed sufficiently large $K$. The hub deletion plus $4t(C+1)$ is $o(B_j)$. Even an arbitrary preliminary veto of at most $B_j/4$ additional points outside the hub neighbourhood is allowed. This proves (3) and gives respectively
$$
               t=\Omega(C/l^7),\qquad t=\Omega(C/l^4).
$$
In the triangular case an owner $x$ supplied for $hy$ is a tip of that spine. Whenever its exterior record is a diamond, $x$ is simultaneously a tip of a second spine disjoint from the hub neighbourhood. In the bare case each bare record gives a two-edge path from $h$ through its owner, with both edges originally bare. All these statements concern the chosen host, with the same $T$ for all exchanges in the resulting run. There is no claim of a single $T$ for mutually exclusive histories.

### A single arbitrary independent pool

If only one independent pool $P$ of order $p$ is requested, take $U=P$ rather than the full link. For $p/\sqrt{C\log C}\to\infty$, put $j=\lfloor p/2\rfloor$ and $L=\lceil K C\log C/p\rceil$. Enforcing (1) costs at most $pC/(L+1)$, and the same choice $t=\lfloor p/(4(1+3L))\rfloor$ costs $4t(C+1)$ for the run. Both fit simultaneously inside $B_j$ for large constant $K$ since $B_j>M(j)=\Omega(p^2/\log C)$. The initial deletion of $P$ costs $o(B_j)$, and a further initial veto of $B_j/4$ is allowed. This gives
$$
                     t=\Omega(p^2/(C\log C))
$$
with disjoint exterior tips, in particular $\Omega(C/\log^3 C)$ when $p=\Theta(C/\log C)$. The pool is prescribed, but which members get records is not prescribed.

### Separating the two types of record

For a single prescribed pool of $p$ owners one can force diamonds only, or get large private bare stars. To state a finite version take $p$ divisible by four (trim it if needed), use $j=p/4$, and choose the other constants with this new budget. Start with a fixed $D_0$ obeying (1) and
$$
                 |D_0|+4t(C+1)<B_j/2,\quad (1+3L)t\le p/4.
$$
Set $r=\lfloor B_j/(2p)\rfloor\ge1$.

Greedily assign $r$ distinct unused original bare neighbours in $H_0$ to one unassigned owner at a time. If half the owners are assigned we have $pr/2$ different exterior points. Otherwise every remaining owner has fewer than $r$ unused choices. Delete all assigned points and all remaining choices of the unassigned owners. This costs at most $pr$ points in total. Apply (3) to the unassigned pool in this new opening. There are no bare records there, hence all $t$ records are induced diamonds. Here the common selection is intrinsic in the new opening. In the scales of §3 we can take $r=\Omega(C/l^{a+1})$ by increasing $K$ and decreasing the constant in $t$ if necessary. Private means disjoint assignments, with no assertion that their leaves avoid other owners.

## 4. What the reduction still needs

This argument forces physical separation of supports even when the entire original tip pool is prescribed. It gives a profitable reduction at a stalled prefix with enough free owners, or at a prefix with enough repeated neighbourhood payments. The obstruction is a run that keeps supplying records while the neighbourhood union stays expensive relative to the accumulated gain. The linear number of vertices charged per record in (3) leaves room for that obstruction. The result does not prove that some run pays.

[Finite checks](hub_records.py) exercise changing pools, adjacencies between owners, intrinsic support restoration, and the return bound after stalling.
