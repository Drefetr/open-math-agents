# Forcing the other tips out of a shared omission

In [UnrestrictedLoads](UnrestrictedLoads.md) different sources
could save an omission of the same recipient point. A crossing
triangle with another recipient tip could consume the saving.
Here the other tip can itself be forced out by adding a blocker
from **any** source. All earlier requests stay in place.
The estimates allow arbitrarily high reuse of the extra points.

The result below gives a hierarchy inside one prescribed maximum.
In the sparse case almost every point starts a test in which
every surviving recipient tip is itself testable at the preceding
level. The number of levels and the allowed request size can
both tend to infinity. The construction uses the same sources
throughout. The threshold for sparse crossing conflicts depends
on these parameters.

## 1. A finite test with arbitrary additions

In one four-clique-free graph of safe rank $C$ freeze the original
bare edges and triangles. Use disjoint safe $R,T_1,\ldots,T_k$
with $|R|=C$. For $Y\subseteq T_i$ let $c(Y)$ be the least number
of omissions from $R$ permitting insertion of $Y$. Set
$$
 d_i=C-|T_i|,\quad h_i=\max_{Y\subseteq T_i}(c(Y)-|Y|-d_i)_+,
 \qquad D=\sum_i(h_i+d_i).
$$
A blocker of $r$ on $Y$ is a bare neighbour or two points of $Y$
forming a triangle with $r$. A crossing conflict is an original
forbidden clique in these banks meeting two or more distinct
sources. For a common deletion $Q$ in the banks, draw the edges
between different sources of crossing conflicts missing $Q$.
Let $E_Q$ count the distinct drawn edges.

A test at $r\in R$ takes arbitrary $Y_i\subseteq T_i$ of total
size at most $b$. Write
$$
 F_i=\{z\in R:z\text{ has a blocker on }Y_i\},\quad
 F=\bigcup_i F_i,\qquad m_r=|\{i:r\in F_i\}|.
$$
Require $m_r\ge2$. Form the list of all crossing conflicts in
$\bigcup_iY_i\cup R$ missing $F\cup Q$. Let $\tau$ be its
transversal number, allowing both source and recipient points.
A test fails if $\tau<m_r-1$. In particular *one* crossing
conflict must remain when $m_r=2$. The sets forcing omissions
are computed before deletion. Extra points may be in new sources
or in the original sources. They need not see $r$.

**Load intervals.** Let $1\le w_0<\cdots<w_{b+1}$. The number
of distinct $r$ admitting a failed test is at most
$$
 \boxed{\displaystyle
 \sum_{i=0}^{b}
 \left(s_i+w_i\sqrt{2s_i E_Q}\right),\qquad
 s_i=D+|Q|+bC/w_{i+1}.}                                           \tag{1}
$$

Fix one failed test per such point. Count how many tests use
each source point, before deleting anything. Total load is at
most $bC$. Each test misses one load interval $(w_i,w_{i+1}]$
among its at most $b$ vertices. Assign it to one missed interval.
In that class discard all points of load above $w_{i+1}$ at the
end, costing at most $bC/w_{i+1}$ once for the class. Each
surviving point in this class is used at most $w_i$ times.

Join two tests in the class when their surviving requests see
one another along a drawn edge. This costs at most $w_i^2E_Q$
edges. In an independent family combine all original requests
source by source. For each combined request take actual minimum
omissions on $R$. Their union costs at most the total number of
distinct requested points plus $D$ minus the sum of $m_r-1$
over the family. Indeed each principal point occurs in at least
its specified omissions and the principal points are distinct.

Now remove $Q$, the high-load points and the individual
transversals. Any surviving crossing conflict has its source
points connected by drawn edges. They must lie in one test,
even if some requests coincide. Its recipient tip, if present,
is outside that test's forced union since all forced points were
omitted. The conflict would therefore have been hit. All other
conflicts are excluded by the actual source comparisons.
Each test contributes at least one net point, so the independent
family has size at most $s_i$. The random-order bound on
independence gives (1) after summing the classes.

This argument has to list bare cross edges and triangles entirely
on request points. The neighbourhood safety shortcut for
[SharedTips](SharedTips.md) no longer holds after additions.

## 2. A hierarchy at Ramsey order

Fix $0<\epsilon<1/2$, integers $b\ge6$ and $u\ge1$. Put
$$
 \rho_0=\epsilon/10,\quad \rho_j=\rho_{j-1}/(16\cdot3^b),
 \quad \lambda=\rho_u/10,\qquad k=\lfloor C^\lambda\rfloor .
$$
These parameters may vary with $C$ for fixed $\epsilon$, provided
$$
 \rho_u\log C\gg \log(b+u+2)                                      \tag{2}
$$
where the ratio must tend to infinity. For instance both $b,u$
can be $\lfloor\sqrt{\log\log C}/3\rfloor$ for sufficiently large
$C$, since then $\rho_u=(\log C)^{-(\log 3)/9+o(1)}$.

At a least failing cap with $n>M(C)$ prescribe any maximum $R$
and take $k$ successive intrinsic maxima outside it and previous
sources. These sets are originally safe. Suppose each
$h_i\le C^{1-\epsilon}$ and there is a $Q$ with
$$
                   |Q|\le C^{1-\epsilon/2},\qquad
                   E_Q\le C^{1+3\lambda}.                         \tag{3}
$$
Otherwise we have a payment or robust density at these scales.
For each such $Q$ there are nested sets
$$
 Q\subseteq Q_0\subseteq\cdots\subseteq Q_u,\qquad
 Q_j-Q\subseteq R,\qquad |Q_j|\le C^{1-\rho_j}
$$
with the following properties.

* Every $r\in R-Q_0$ has a blocker in all but at most two sources.
* For $1\le j\le u$, every $r\in R-Q_j$ passes **every** test of
  §1 with common deletion $Q_{j-1}$. In particular, any surviving
  recipient tip in such a test is in $R-Q_{j-1}$.

**Proof.** By [smaller-cap comparison](RankLoss.md),
$d_i=O(\sqrt{kC\log C})$ since the deletion before each choice is
at most $kC$. Hence $D=O(C^{1-\epsilon/2})$. Use
[UnrestrictedLoads (2)](UnrestrictedLoads.md) with
$A=\lceil C^{\epsilon/8}\rceil$. For $s=5D+|Q|$ the number
missing blockers in three or more sources is at most
$$
               5D+kC/A+(1+4A)s+\sqrt{2sE_Q}.
$$
Since $\lambda\le\epsilon/100$, this and $|Q|$ sum to
$o(C^{1-\rho_0})$. Add those points to obtain $Q_0$.

At stage $j$ add all remaining recipient points failing any test
with deletion $Q_{j-1}$. The drawn edge count cannot increase.
In (1) take $w_i=C^{a_i}$, $a_i=4\rho_j3^i$. For $i\le b$
we have $3a_i\le3\rho_{j-1}/4$, so
$$
 s_i=O(bC^{1-3a_i}),\qquad
 w_i\sqrt{2s_i E_Q}=O(\sqrt b\, C^{1-a_i/2+3\lambda/2}).
$$
Since $a_i\ge4\rho_j$ and $\lambda\le\rho_j/10$, the sum in
(1) plus $|Q_{j-1}|$ is at most $C^{1-\rho_j}$ for large $C$,
uniformly by (2). This proves the assertion. The sets are
exceptions to tests in the original graph. We have not assumed
a payment bound on any modified graph.

## 3. Activating the extra tips

Take $r\in R-Q_j$, $j\ge1$. In every source where it has a
blocker, every blocker is a pair. Indeed a bare neighbour cannot
see any point of a blocker in another source since they all see
$r$. This would leave an empty list for the two requests.
Choose any two blockers from distinct sources. Their union lies
in $N(r)$ and is safe. Every remaining crossing conflict is a
triangle on a cross edge with a recipient tip in $R-Q_{j-1}$
outside the forced union. Call the set of all those tips $Z$.
It is nonempty. Every such tip and $r$ are nonadjacent by
four-clique exclusion.

**One joint activation.** If $2|Z|\le b-4$, choose one blocker
for each $z\in Z$ in any source where available. Add all of them
at once. They force out every old tip. Some new crossing conflict
must survive and must use an added point. It can be a new tipped
edge, a bare edge or a triangle on requests. This holds for
every joint choice of the extra blockers, with no requirement
of disjointness. In particular the new conflict is measured
after charging the entire enlarged forced union.

There is a physical contact consequence. For any third source
where every $z$ has a blocker, remove from consideration in it
all drawn neighbours of the four original request points, using
the graph for $Q_{j-1}$. Some $z$ must lose **all** its blockers
there. Otherwise choose all the extra blockers away from the
four neighbourhoods in this single source. No new crossing
conflict touching those extra points could survive, since it
would need a drawn edge to an original request. At least
$k-2-2|Z|$ third sources qualify. Thus for some one $z$, in at
least
$$
                    (k-2-2|Z|)/|Z|
$$
different third sources **every** blocker of $z$ meets those
neighbourhoods. When $j\ge2$ this same $z$ passes all the next
level's tests. If $Z$ is large instead, there are already more
than $(b-4)/2$ different testable tips at the preceding level
(with blocker availability only at level zero).

**Several simultaneous savings.** More generally take $m\ge2$
distinct sources, one blocker pair per source at the same $r$,
with $2m\le b$. Call the residual tip set $Z$ as above and fix a
further source. A tip is accessible there if it has a blocker
missing the drawn neighbourhood of the $2m$ request points.
Strike out **any** at most $q=\lfloor(b-2m)/2\rfloor$ accessible
tips and their triples. The remaining original list still has
transversal number at least $m-1$. Indeed append their avoiding
blockers in that one source. No new crossing conflict can survive,
and the enlarged list is contained in the remaining list.
The enlarged forced union may remove still more triples.

In particular, either $|Z|\ge m-1+q$ or at least $m-1$ tips
are inaccessible in **each** further source. To see this, strike
out as many as possible up to $q$ and count surviving tips.
In the latter case, across the $k-m$ further sources there
are at least
$$
                   (m-1)(k-m)-2|Z|
$$
incidences of a tip having blockers there with **every** blocker
touching the drawn neighbourhood. This pays for missing sources
only twice per tip. The transversal conclusion holds for every allowed choice of tips to strike.

**Successive activation in one test.** Alternatively start with
the four points and repeatedly choose one surviving crossing
triangle with recipient tip, forcing out that tip by any of its
available blockers. Stop on a surviving conflict entirely among
requests. Until then there is always a next triangle while the
test is within budget. Consequently either a bare edge or triangle
among requests survives, or at least $\lfloor(b-4)/2\rfloor$
distinct additional recipient points can be forced out in
succession, with a further conflict still present. Tips cannot
repeat because the forced union only grows.

The two operations use different quantifiers. Descending the
hierarchy allows fresh tests at a new principal point. Successive
activation keeps every request in the same test and pays for
its size. There is no assertion of a single completion across
different tests.

## 4. Control and scope

There is no constant bound on the number of additions that
suffice in the local test. Use two sources. In the first take
pairs $a_i,b_i$ for $0\le i\le m$ and in the second take $y,v$.
Use recipient points $r,z_1,\ldots,z_m$. Install exactly the
edges of these triangles, with $z_0=r$ as follows.
$$
 (a_i,b_i,z_i)\ (0\le i\le m),\qquad (y,v,r),\qquad
 (a_i,y,z_i),\ (a_i,y,z_{i+1})\ (0\le i<m).
$$
For $m\ge1$ the initial cross edge $a_0y$ has both $r,z_1$.
Each new pair forces its own tip out and, except at the end,
introduces the next. The source union is triangle-free and the
recipient independent. Give every source point its own private
pendant in the recipient, making the recipient a maximum by
the resulting bare matching. The only way to force $r$ in both
sources is to take the two initial pairs. A zero-transversal
test must then contain $a_1,b_1$ to force $z_1$, inductively
all pairs. With all pairs it succeeds. This tests local depth
only and has large source deficits.

[Checks](shared_omission_chains.py) cover the control, the simultaneous
insertion and the load accounting. The unrestricted comparison
remains open. Neither high crossing density nor the surviving
conflicts in these tests have yet supplied an order gain.
