# Spending the empty-trace deficit on exterior vertices

[ContactTables](ContactTables.md) permits every monotone profile
in its section 3. Even the pointwise most resistant such profile
at fixed empty deficit can be overcome by using the exterior.
The extra order comes from original vertices that can be inserted
**together** if their tests all pass. There is no bound on the
number of maximum traces. We also get a witness when the tests
cover only some of the obstructions.

## 1. The order comparison

In a four-clique-free graph $H$, safety excludes bare edges and
triangles. Write $L(c)$ for maximum order at safe rank at most
$c$. Take $s(H)\le c$ and $k=L(c)-|H|$. A safe row $D$ is any
safe subset of $H$. Call a safe $T$ clear if it contains no
isolated vertex of $H[D]$ and no edge of $H[D]$. Assume
$$
                   |T|\le c-p\quad(T\text{ clear}),\qquad p\ge1.
                                                               \tag{1}
$$
For independent $D$ this is just $d(\varnothing)\ge p$ in
ContactTables. Attaching $p$ independent sites on $D$ gives
$k\ge p$. For the stronger test take any independent
$X\subseteq V(H)-D$ of size $t$. At each $x\in X$ the tests are

* the singleton $\{x\}$,
* each singleton bare neighbour of $x$,
* each pair completing a triangle at $x$.

To cover tests at $x$ use packets $E$, each either $\{x\}$ or
a subset of $N_H(x)$. A test is covered if contained in such
a packet assigned to its owner. One can ignore tests impossible
in a clear selection. For each packet put
$$
              O(E)=D\cap N_H[E],\qquad
              R(E)=(D-O(E))\cup E .
$$
Here $N[E]$ includes $E$. Suppose the total number of packets
is $r\le p$ and
$$
                    |O(E)|\le p-r\qquad\text{for every packet}.   \tag{2}
$$
Repetitions count separately. The union in $O(E)$ charges each
physical contact once per packet.

**Theorem.** Full coverage implies
$$
                          L(c)\ge |H|+p+t .                       \tag{3}
$$
More generally, if $k<p+t$, any partial coverage satisfying
(2) forces **one clear selection** $T$ of size $c-p-a$,
$0\le a<t$, and an integer $0\le m\le k-p-a$ with these properties.

1. At most $m$ owners have a covered test contained in $T$.
2. After discarding those owners, at least $t-m-a\ge p+t-k$ distinct
   owners can be matched to distinct points of $T$ in their
   uncovered tests contained in $T$. One may first specify any one
   point per such test and use only the specified points.

**Proof.** Suppose $k<p+t$. Install $k+1-r$ independent sites with row $D$ and
one site per packet with row $R(E)$, all mutually nonadjacent.
The two parts of the packet row are disjoint and anticomplete.
Every neighbourhood is safe by four-clique-freeness and its
centre witnessing its internal edges. Hence each row is safe.
No four-clique arises and no old bare edge gains a tip. A selected
site rules out isolated row vertices by bare edges and internal row
edges by triangles. In particular its old part is safe in $H$.

If only packet sites are used and at least one is used, dropping
$O(E)$ for any used packet makes the old selection clear. Indeed
every remaining edge of $D$ is in the row and every remaining
isolate of $D$ is isolated there. Thus (1) and (2) pay for all
$r$ packet sites. With no sites the original bound suffices.

An excess therefore uses a full row. Its old selection $T$ is
clear. Let $m$ be the number of unused sites. An excess requires
$m+a\le k-p<t$. Each covered test present in $T$ disables its packet
site, since an original bare neighbour is isolated in the link
and a pair is an edge. The singleton packet for $x$ also
isolates $x$ in its row. Thus at most $m$ owners are discarded.

For each remaining owner list the points specified for its tests present
in $T$. For any subset $B$ of remaining owners, dropping the
union of their lists permits inserting all of $B$. This includes
dropping an already selected owner before reinserting it.
Independence prevents joint conflicts, and insertion outside $D$
preserves clarity. By (1) the lists for $B$ cover at least
$|B|-a$ points. Hall with $a$ dummy points gives a matching of
at least $t-m-a$ real points.

Such an excess exists because the order is $L(c)+1$.
With full coverage there are no such real points, proving (3).
Equivalently in the full case one can install all $p+t$ sites
directly. An excess would have $a+m<t$ and the same matching
argument would require at least one uncovered test.

At $k=p$ the conclusion for partial coverage is especially
simple. **Every** packet is used and one clear maximum of size
$c-p$ supplies the whole matching, with no discarded owners.
If the singleton packets for the owners were installed, every
matched point is a neighbour. These statements also hold
with any additional packets included within (2).

For application at a least failing cap $C$, start at order
$n=L(C)>M(C)$. For any actual remainder $H$ built by deletion
with $s(H)\le C$, use $k=n-|H|$ at $c=C$. For $c<C$ with
$s(H)\le c$ instead use $k=M(c)-|H|$. Thus the same construction
gives a smaller-cap contradiction whenever
$n-|H|<n-M(c)+p+t$ and the coverage hypotheses hold. All tests
use the actual edges and tips of $H$. One example at $c=C$
is deleting an independent set of $p$ unmarked vertices with
independent neighbourhood union $D$. Then (1) holds by returning
all deleted vertices and $k=p$. No equality $n=M(C)+1$ is used.

### Two pivots with deleted tips

In [ContactTables §2](ContactTables.md) take a maximum-order
$G$ at cap $C$, nonadjacent pivots $o,j$, a deletion $Y$ off
the pivots containing every common neighbour, and
$D=(N_G(o)\cup N_G(j))-Y$ safe in $G$, with each original
bare neighbour of either pivot in $D$ isolated there. Suppose
the original safe sets through both avoiding $Y$ have size
at most $C-h$, $h\ge0$. Use
$$
 H=G-Y+oj,\quad k=|Y|,\quad p=h+1,\quad c=C .
$$
The theorem holds with $X$ outside $D$ and the pivots, using
**original** bare neighbours and original triangle pairs on
surviving points. In particular full coverage forces
$|Y|\ge h+1+t$.

Here is the support check. On old points use original safety
together with exclusion of the new bare pair $oj$. For this
rule any clear selection can restore both pivots in $G$, since
it lacks each original bare blocker and each link edge. At
least one pivot is missing, proving (1). The full row avoids
the pivots, as does every packet row because no owner sees
a pivot. Thus $oj$ stays bare. All row edges were marked in
$G$, even if the deletion removed all their tips. No original
bare edge receives a tip. Consequently every old part used
in the proof satisfies the stated rule. When owners are
inserted for Hall's bound, they cannot introduce $oj$, and
their original tests suffice. This proves the extension
without requiring intrinsic safety of $D$ after deletion.

At equality $|Y|=h+1$ the common matching lives in a selection
of size $C-h-1$ with exactly one pivot. Missing both would
allow restoring two, exceeding $C-h$. Thus the matched points
survive together in an original optimum through both pivots
avoiding $Y$.

## 2. A local order bound with no trace counts

Take $k=p$, independent $D$, and $x$ outside $D$. Write
$w(z)=|N_H(z)\cap D|$ for $z$ outside $D$. Cover $\{x\}$ with
one packet. Only $U=N_H(x)-D$ needs further attention since
clear selections miss $D$. Fix $2\le r<p$ and $b=p-r$.
Suppose $w(x)\le b$.

* If $x$ is unmarked and each $z\in U$ has $w(z)\le b$,
  then
  $$
                   \sum_{z\in U} w(z)>(r-1)b/2 .                 \tag{4}
  $$
* In general take $q\ge2$ with $\binom q2\le r-1$ and
  $B=\lfloor b/2\rfloor\ge1$. If each $z\in U$ has
  $w(z)\le B$, then
  $$
                     \sum_{z\in U} w(z)>qB/2 .                   \tag{5}
  $$

Indeed partition the points into bins by weight, starting
a new bin only when the next point does not fit. Consecutive
bins have combined weight above capacity, so more than $j$
bins implies total weight greater than $j$ times half the
capacity (sum the consecutive inequalities). In (4) use
capacity $b$ and one packet per bin. In (5) use capacity $B$,
pad to $q$ bins with empties and use every union of two bins.
This covers every singleton and pair simultaneously. In either
case failure of the displayed inequality gives (3) for $t=1$,
impossible. The packet count can be below $r$, which only
relaxes (2).

Thus with $r=\lfloor p/2\rfloor$ and maximal $q$ the alternative
to a single heavy point is $\Omega(p^2)$ or $\Omega(p^{3/2})$
two-edge paths into $D$ respectively, counting only paths
whose interior is outside $D$. The actual test uses the union
of neighbours in a bin, which can cost far less. For instance
if all $U$ together see at most $p-2$ contacts and $w(x)\le p-2$,
two packets suffice regardless of marks.

These path totals alone can overstate resistance. Apply the
same recipes just to light neighbours of several independent
owners, budgeting all packets together. With singleton owner
tests included, §1 matches each owner to a point in a test
involving a heavy neighbour. Specify the heavy end of every
uncovered pair and the unique point of every uncovered singleton.
Thus even in the marked case **the heavy points themselves must
be distinct and jointly safe** in one clear maximum. More
generally if the chosen points all belong to $Z$ and $s_H(Z)$
is their region's largest safe size with supports frozen in $H$,
then
$$
                  L(c)\ge |H|+p+t-s_H(Z).                        \tag{6}
$$
This follows from the matching or directly by dropping $T\cap Z$
before inserting the remaining owners. In particular concentrated
heavy neighbours can be charged just once.

## 3. Separating the two order tests on a connected family

Take $t\ge1$, $q\ge2$, $r=t(q+1)$ and $p>r$ such that
$u=q(p-r)\ge2p-1$. For example fix $q=4$ and take $p=12t$.
On an independent set $D$ of $u$ contacts realize
$$
                    d(S)=\max(0,p-|S|)
$$
by [ContactTables §3](ContactTables.md). This is the least
possible table for empty deficit $p$. All candidates see at
least one contact, and the first level has a candidate for
every $p$-subset, seeing its complement. Thus the host is
connected since any two contacts share a candidate.

Add $t$ separate copies of the following graph to this host,
sharing only the contacts. Split $D$ into $q$ equal parts.
Make a vertex $x$ adjacent to $q$ independent points $z_i$,
each seeing just part $i$ among $D$. Put the binary-tree
switches of ContactTables on the $q$ points as candidates.
No new triangle arises. If no candidate is used, $x$ and
one end of each switch give $q$ points. With any positive
number $j$ of candidates, $x$ is lost and $j-1$ switches lose
both options, again giving at most $q$. Thus every conditional
rank increases by exactly $tq$ and the table at the new cap
$c$ is unchanged. On the empty trace any single candidate can
be the only selected neighbour of its owner in an optimum.

No four-clique-free installation of more than $p$ sites seeing
only $D$ and one another works. Each site needs bare contacts
to all but at most $p-1$ points of $D$. Otherwise take $p$
exceptions and a maximum with exactly those contacts. It can
take the site, since no two contacts are adjacent. Two sites
therefore share a bare contact, precluding adjacency. The empty
trace now bounds their number by $p$.

In contrast, take all $t$ centres as owners. For each use its
singleton and each individual neighbour as packets. The largest
cost is $p-r$, so (3) installs $p+t$ points. Starting from the
same host with $p$ universal sites on $D$, replacing those sites
gains $t$ at unchanged cap. A single packet containing all
neighbours of even one centre would cost $u$. The family
separates the constructions below extremal order. It does not
prove that every first failure supplies (1) with a small enough
bill and affordable exterior tests.

[Checks](exterior_rows.py) verify the joint installation and
matching on small graphs with true triangle supports, and the
switch contributions and contact-only obstruction separately.
