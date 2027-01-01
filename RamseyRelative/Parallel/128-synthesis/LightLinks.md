# A quadratic alternative for marked links at full order

In [ExteriorRows §2](ExteriorRows.md) a marked link could
cost a packet for each pair of bins. Here a single independent
packet can exclude one endpoint of every triangle it meets.
This raises the path requirement from order $p^{3/2}$ to order
$p^2$, even with unbounded link chromatic number. The paths
use distinct contact edges, with a cap on congestion at each
contact.

There is a simultaneous version. A small group of exterior
vertices, **even adjacent ones**, must expand in safe rank into
the heavy vertices of one common maximum. Smaller-cap comparison
then bounds the total number of cheap vertices with all their
heavy neighbours confined to a prescribed region.

## 1. The order test

Let $s_H(A)$ denote maximum size of a subset of $A$ avoiding
bare edges and triangles of the four-clique-free graph $H$.
All witnesses are frozen in $H$. Write $L(c)$ for maximum
order under $s_H(V(H))\le c$ and $M(c)$ for its triangle-free
analogue. Assume $s_H(V(H))\le c$, let $D$ be independent,
$F=V(H)-D$, and assume
$$
                         s_H(F)\le c-p .
$$
Take $b=\lfloor p/4\rfloor\ge1$. On $F$ put
$w(z)=|N_H(z)\cap D|$, let $Z$ consist of the points of weight
greater than $b$ and let $U=F-Z$. Use any nonempty $X\subseteq U$,
$t=|X|$. Write $A=N_H(X)\cap(U-X)$, and set
$$
 n_d=|N_H(d)\cap A|,\qquad
 W=\sum_{d\in D}\min(b,n_d).
$$
Thus $W$ is the maximum number of distinct edges from $A$ to
$D$ using each $d$ at most $b$ times. Each such edge extends to
a two-edge path from $X$. Suppose
$$
                  3t+e_H(X)\le b,\qquad
                  W\le b^2/(16t).                                \tag{1}
$$

**Theorem.** Either there is an explicit installation of $p+1$
points at cap $c$, or there is a single $T\subseteq F-X$ safe
in $H$, of size $c-p$, satisfying
$$
       s_H(B)\le |T\cap Z\cap N_H(B)|\qquad(B\subseteq X).          \tag{2}
$$
In particular (2) holds whenever $|H|=L(c)-p$. Every safe
subset of $X$ can be matched into this same heavy part of $T$
by Hall. The matchings may depend on the subset.

The full-order hypothesis occurs, for instance, after deleting
$p$ independent vertices with independent neighbourhood union
$D$ from an order maximizer. Every safe selection outside $D$
in the remainder can accompany the deleted vertices. More
generally no particular origin of $H$ is required.

### Building the rows

Reserve $D_0=\{d:n_d\ge b\}$. Then $|D_0|\le W/b\le b$.
Use residual weights $v(z)=|N_H(z)\cap(D-D_0)|$ on $A$.
They sum to at most $W$. Write $A_+$ for points of positive
residual weight and $A_0$ for the rest. Use these packets:

1. A singleton for each point of $X$.
2. For each $x\in X$, the packet $A_0\cap N_H(x)$.
3. For each edge $xy$ inside $X$, the packet
   $A_0\cap N_H(x)\cap N_H(y)$.
4. Partition $A_+$ among adjacent owners in $X$. Split each
   part into independent packets of residual weight at most $b$.

All packets are safe, being singletons or subsets of links.
The third kind is independent by four-clique exclusion. Ignore
empty packets. To bound the fourth count, a triangle-free
graph on $m>0$ vertices can be coloured in at most
$2\sqrt m+1$ colours. Repeatedly remove an independent
neighbourhood of size at least $\sqrt m$, then greedily colour
the remainder. Summing over the parts by Cauchy gives at most
$2\sqrt{tW}+t$ colours. Within each colour start a new packet
only when the next point would exceed $b$. This works since
$v\le w\le b$ there. Consecutive packets have total weight
above $b$, so at most $2W/b$ extra packets suffice over all
colours. The total count $r$ satisfies
$$
                r\le 3t+e_H(X)+2\sqrt{tW}+2W/b\le 2b.
$$
For each packet $E$ use one site seeing
$E\cup(D-N_H(E))$. Its omission cost is at most $2b$:
for type 1 use $w(x)\le b$, and otherwise charge $D_0$ once
and at most $b$ further contacts. Hence $r+|D\cap N_H(E)|\le p$.

### Why the same selection works

Fill to $p+1$ independent sites with full rows $D$. No row
contains a triangle or an old bare edge. The output is
four-clique-free and its old selections are safe in $H$.
With packet sites alone, any one used site excludes all but
at most $p-r$ points of $D$ by bare edges. The remaining old
part outside $D$ has size at most $c-p$, paying for all these
sites. Without sites the old bound applies.

An excess must therefore use a full row, hence avoid $D$.
It must use **every** site and an old selection $T$ of size
$c-p$. Independent packets exclude all their points by bare
edges. Thus $T$ misses $X$, $A_+$ and the third kind of packet.
The second kind excludes bare neighbours of its owner within
$A_0$ and forbids selecting both ends of any link edge there.
This is why a large collection of zero-weight points needs
no colouring.

For any safe $S\subseteq B\subseteq X$, remove
$T\cap Z\cap N_H(B)$ and insert $S$. No heavy conflict remains.
A bare conflict or a triangle with one inserted point is ruled
out by types 2 and 4. A triangle with two inserted points is
ruled out by types 3 and 4. Safety inside $S$ is original
safety. The result is still outside $D$, so comparison with
$c-p$ proves (2) simultaneously.

## 2. Consequences at Ramsey order

Assume $|H|=L(c)-p$. For $x\in U$ put
$$
             P(x)=\sum_{d\in D}\min(b,|N_H(d)\cap U\cap N_H(x)|).
$$
For $b\ge3$ every $x$ with no heavy neighbour has
$P(x)>b^2/16$ by (1) with a singleton. In particular there
are more than $b^2/16$ distinct last edges and more than
$b/16$ distinct destinations. Even discarding any $\lfloor
b/32\rfloor$ contacts leaves more than $b^2/32$ such edges.
This uses no condition on marks at $x$.

For a global form choose $j\ge1$ with $3j+\lfloor j^2/4\rfloor\le b$.
Call $x\in U$ cheap if $P(x)\le b^2/(16j^2)$. For any
$Z'\subseteq Z$ put
$$
           B(Z')=\{x\text{ cheap}:N_H(x)\cap Z\subseteq Z'\}.
$$
For every safe subset of $B(Z')$ of size $t\le j$, (1) holds
since a safe set induces a triangle-free graph, so
$e_H(X)\le t^2/4$ (sum degree sums along edges and use
Cauchy), and $W\le\sum_{x\in X}P(x)$ by subadditivity of truncation.
Take $c$ at or below a least failing cap. If
$a=s_H(Z')<c$ and $a<j$, then
$$
            s_H(B(Z'))\le a,\qquad |B(Z')|\le M(a).                         \tag{3}
$$
Indeed a safe set of $a+1$ such points contradicts (2) because
$T\cap Z'$ is safe. Intrinsic safety on the induced subgraph
implies original safety, so smaller-cap comparison proves the
order bound. Only $a+1$ simultaneous owners are needed even
when $M(a)$ is much larger than the packet budget. If the
cheap region is independent one can just require $3j\le b$.

The same condition controls **dispersed** heavy neighbourhoods.
Write $h=|Z|$ and let $n_i$ count cheap points with $i$ heavy
neighbours. For $0\le q<\min(j,c)$ with $q\le h$, applying
(3) to a uniform $q$-subset of $Z$ gives
$$
            \sum_{i=0}^q n_i\frac{\binom qi}{\binom hi}
                       \le M(q).
$$
In fact $n_0=0$, and $n_1\le h$ for $j\ge2$. For the latter,
all points with the same sole heavy neighbour lie in its safe
link, so (2) on two such points is already impossible. In
particular for $j=2$ and $b\ge7$,
$$
 |U|\le |Z|/2+\frac12\sum_{z\in Z}|N_H(z)\cap U|
                 +\frac{64}{b^2}\sum_{x\in U}P(x).
$$
Indeed the noncheap count is bounded by the last term, and
the cheap points require at least twice their count minus $h$
incidences in total.

There is also a version with no search for cheap points.
For $A'\subseteq U$ let $Z'=N_H(A')\cap Z$, with the same
hypotheses on $a,j$. Then
$$
 |A'|\le M(a)+\frac{16j^2}{b^2}
       \sum_{z\in U} w(z)|N_H(z)\cap A'|.                         \tag{4}
$$
Sum $P(x)$ before truncation and use (3) on the cheap points.
One can retain all truncations in the sum for a sharper test.
Failure of (3) or (4) under the remaining hypotheses locates
an actual $p+1$ installation, because no $T$ in (2) can exist.

These screens still allow widespread heavy neighbours and
large dispersed contact loads. In particular they do not
supply a suitable opening in every first failure.

## 3. Safe contact sets and the two-pivot opening

There is no need for independence of $D$ in the installation.
Allow any safe $D$. Exclude the isolates of $H[D]$ from
$V(H)$ to form $F$, keeping the **nonisolated** contacts in
$F$. Require the clear bound of [ExteriorRows](ExteriorRows.md):
safe selections inside $F$ containing no edge of $H[D]$ have
size at most $c-p$. Define $w,Z,U,A,n_d$ as before on this
larger $F$ and restrict owners to $U-D$. Count incidences
$(z,d)$ with $z\in A,d\in D$ even if both orientations occur.
The assertion (2) holds with $T$ clear.

Indeed keep exactly $E\cup(D-N_H(E))$ as row, using the
**open** neighbourhood union. If these two pieces overlap,
their common points have no neighbours in either piece.
The row is safe. Dropping just $D\cap N_H(E)$ from an old
selection using this site makes it clear. Every remaining
internal contact edge is in the row, and any original isolate
of $H[D]$ that remains is isolated there because $E\subseteq F$.
All packet exclusions in §1 still hold. The insertion of owners
cannot introduce an edge internal to $D$. This proves the claim.
In §2 restrict owners and all counts of owners to exterior points but continue
counting all light intermediates, including contacts. In the
bound on $|U|$ use $|U-D|$ on the left.

In particular take the two-pivot setup of ExteriorRows with
$|Y|=h+1=p$. Use $H=G-Y+oj$, $D$ the surviving neighbourhood
union, and exclude both pivots from eligible owners. Use original
safety plus exclusion of $oj$ throughout, including in $s_H$.
The clear bound follows by restoring both pivots. No packet
contains a pivot, since the owners see neither. All row edges
were supported in $G$ even if their tips were deleted, so the
old projections respect this safety rule and $oj$ stays bare.
The link and common-neighbour checks hold in $G$ on surviving
points. Hence (2) holds, and the same $T$ extends by the missing
pivot to a size $C-h$ original witness through both. Intrinsic
safety on an induced set of owners implies original safety,
as needed in (3). Thus a failed Ramsey screen here constructs
a larger graph at cap $C$ in the original comparison.

## 4. Why direct pair coverage loses a power

Here is a control for the packet condition, below maximum
order. Let $p$ grow, $b=\lfloor p/4\rfloor$ and
$m=\lfloor b^2/40\rfloor$. Use two independent shores of $m$
points each with all edges across, and join $x$ to both shores.
Give each shore vertex its own contact in $D$. On each shore
separately use the binary-tree switches of
[ContactTables §3](ContactTables.md), with the shore as
candidates. Finally attach one leaf to each contact except
for $p$ of them, leaving at least one paired contact on each
shore. Take $p$ large enough that $m>p$. There are no other
edges. This is connected and four-clique-free. The only
triangles use $x$ and one point per shore.

Each shore with switches contributes at most $m-1$ plus one
if any candidate there is taken. Indeed selecting $j>0$
candidates disables both ends of exactly $j-1$ switch edges,
the binary branching nodes of the subtree to those leaves.
Taking $x$ excludes using both shores together, so the two
shores, switches and $x$ contribute at most $2m$ altogether.
The clear rank is $2m+(2m-p)$ with the contact leaves, and
the overall cap is $c=4m$ by adding the $p$ unpaired contacts.
To attain the latter choose one candidate on each shore whose
contact is paired, all contact leaves, all unpaired contacts
and compatible switch ends. For **every** link edge a clear
optimum uses exactly those two shore points, all contact
leaves and compatible switch ends. The pair is its sole
blocker at $x$.

To require each of the $m^2$ link edges contained in one of
at most $p$ packets of omission cost at most $p$ is impossible.
Every shore point costs a distinct contact, so these packets
contain at most $p^3/4$ link edges together. Yet $P(x)=2m$
passes (1). Independent packets within each shore exclude
all link edges from a selection using every site. This
separates the sufficient coverage tests. The installation
rule itself already allowed such packets.

[Checks](light_links.py) test the installation and simultaneous
rank conclusion on physical graphs, including adjacent owners
and saturated contacts. They also check the two-shore rank
calculation separately.
