# Distributed tests for dense contacts between pivot neighbourhoods

A common row in [ExchangeCubes](ExchangeCubes.md) can fail even
when every pair of trimmed neighbourhoods has just one edge
between them. Here the tests are distributed over the replacement
vertices. **One extra vertex at unchanged cap** is available
unless a specific simultaneous selection exists.

For disjoint pivot neighbourhoods with a separate bundle for
each partner, allow contacts for *every* pair, of unbounded
multiplicity. Maximum order then forces both of the following.

* Through any prescribed pivot, a maximum whose blockers of all
  the other pivots point towards that pivot, for at least five
  pivots.
* Avoiding all $t$ pivots, at least $(7/128)2^t$ distinct
  blocker traces of maxima, for $t\ge4$.

These statements concern one original graph. The witnesses
for different prescriptions can differ.

## 1. A general test on the rows

In a four-clique-free graph $H$ of safe rank at most $c$ let $P$
be an independent set of $t$ pivots. Work on $D=V(H)-P$ with
safety frozen in $H$ (no bare edges or triangles). A blocker
at $j$ is a bare neighbour singleton or a pair forming a
triangle with $j$. Say $j$ is free on $T\subseteq D$ if $T$
contains no blocker at $j$. All free pivots return together.

An admissible row $R\subseteq D$ is safe in $H$. It tests every
singleton isolated in $H[R]$ and every pair spanning an edge
in $H[R]$. A set passes the row if it contains none of those
tests. A union of test lists below always means the tests of
the individual rows, with no additional tests from their union.

Remove $P$. Install sites indexed by $P$ and a
bonus site $*$, with respective neighbourhoods $R_j$ and $R_*$
in $D$. Also put one edge between two ordinary sites $u,v$
whose rows are disjoint. Assume each ordinary row tests all
blockers of its own pivot. For every $j$ suppose the two test
lists at $j,*$ together cover every blocker of $\pi(j)$, for a
map $\pi:P\to P$. Require every nonempty forward-closed subset
of $\pi$ to contain both $u,v$. For example use a single
directed cycle with all other vertices flowing into it and
choose $u,v$ on the cycle.

**Conclusion.** The output has order $|H|+1$, is four-clique-free
and has rank at most $c+1$. Its rank exceeds $c$ only if there
is a safe $c$-set in $H$ avoiding $P$ and passing $R_*$. In this
set **every pivot has an actual blocker**.

Indeed the added edge is bare by disjointness. Each triangle at
a site uses an old row edge, which had a tip in $H$, and the
row contains no triangle. Old bare edges survive on $D$.
A selected site therefore enforces its tests on the old part
$T$, which is safe in $H$. If the selected ordinary indices
are $J$, they all return. An excess needs the bonus, and then
all of $\pi(J)$ return too. As
$$
             |T|+|J\cup\pi(J)|\le c<|T|+|J|+1 ,
$$
$J$ is forward-closed, hence empty by the bare edge. Now
$|T|=c$, proving the claim by maximality. Extra edges becoming
bare in the output may strengthen the test further.

Write $L(c)$ for maximum four-clique-free order at cap $c$.
For $|H|=L(c)$ the witness is compulsory. This includes
$|H|=M(c)$ below the least failing cap, by smaller-cap
comparison. In any proposed remainder of order $M(c)$ at such
a cap, ruling out this witness directly builds the contradiction.
At the failing cap use maximum order, without assuming a
one-vertex excess. More generally, if a veto $Y\subseteq D$
hits all possible witnesses, delete it before installation and
restrict every row. The same proof with the original tests gives
rank at most $c$ and net order gain $1-|Y|$.

### Repeated contacts without a bundle partition

Suppose the $t\ge4$ pivots are unmarked and have disjoint
neighbourhoods $N_j$. Choose any independent $R\subseteq D$.
Allow an arrow $i\to j$ between different indices when
$$
                    N_j\cap N_H(N_i)\subseteq R.
$$
If there is a directed cycle of length at least four reachable
from every index, use that cycle and take successors decreasing
distance to it elsewhere. Put $R_*=R$ and
$R_i=N_i\cup(N_{\pi(i)}-R)$. These are independent by the
arrow test, and nonconsecutive cycle sites have disjoint rows.
Hence at maximum order some maximum avoids both $P$ and $R$,
and selects a neighbour of every pivot. This allows a point
to contact arbitrarily many other neighbourhoods.

For example, choose a uniform cyclic order and include in $R$
exactly the compulsory targets $N_j\cap N_H(N_i)$ for its
successive arcs $i\to j$. For each $v\in N_j$ put
$D_v=\{i:v\in N_H(N_i)\}$. The expected number of edges
inside $R$ is exactly
$$
 \frac{\sum_{vw\in E(H[N_H(P)])}
     (|D_v||D_w|-|D_v\cap D_w|-1)}{(t-1)(t-2)} .
$$
Indeed for $v\in N_j,w\in N_k$ exclude equal predecessors
and the two-cycle $k\to j\to k$. Each remaining pair of
arcs occurs with probability $(t-3)!/(t-1)!$ by contraction.
Thus if the numerator is below $(t-1)(t-2)$ an independent
choice exists. The formula charges reuse, vanishing even at
unbounded edge multiplicity when every contact sees just one
other neighbourhood. For any such cycle every independent
extension of its compulsory targets may also be used as $R$.

## 2. Allowing dense incompatible neighbourhoods

Let $N_j=N_H(j)$ be pairwise disjoint. Partition each into a
private part and parts $B_{jk}$ for $k\ne j$. Require that

* no edge of $H[N_j]$ runs between its parts,
* every edge between $N_j,N_k$ runs from $B_{jk}$ to $B_{kj}$.

Parts can be empty. For example all contacts between unmarked
pivots' neighbourhoods can be arbitrary bipartite graphs on
their respective paired parts. No assumptions are made on
edges to the rest of $D$. A union of whole parts taking at
most one side per pair is admissible. Inside it, bare neighbours
of their own pivot are isolated, and each included part tests
all its own blockers. Indeed internal edges have the pivot as
a tip and each link is triangle-free.

Choose a tournament on $P$, writing $j\to k$ when the part
$B_{jk}$ is left untested at the bonus. Let
$$
 U_j=\bigcup_{j\to k} B_{jk},\qquad
 R_*=\bigcup_j (N_j-U_j).
$$
Choose $\pi$ along tournament arrows with a unique directed
cycle of length at least four. Put
$$
                       R_j=N_j\cup U_{\pi(j)} .
$$
The second part misses the bundle towards $j$ since
$j\to\pi(j)$. Thus the row is admissible and tests $j$.
Together with the bonus it tests $\pi(j)$. Two nonconsecutive
cycle vertices have disjoint rows because their two pairs of
indices are disjoint. Apply §1.

At maximum order there must be a safe $c$-set outside the pivots
with at least one active blocker at each pivot and **all**
active blockers at $j$ contained in $U_j$. These are actual
bare neighbours or triangle pairs. In particular even when
every pair of full neighbourhoods conflicts, the argument
does not have to pay for a single crossing edge.

### Counting different traces

Number the pivots from 1 to $t$. Fix the cycle
$1\to2\to3\to4\to1$. Require each later index to have at
least one arrow to a smaller index, and choose one as its
successor. Among uniform tournaments the fraction meeting
these conditions is at least
$$
     2^{-4}\left(1-\sum_{j=5}^t 2^{-(j-1)}\right)\ge 7/128 .
$$
A trace records the set of all ordered pairs $(j,k)$ for which
the selection contains a blocker at $j$ in $B_{jk}$. For a
witness covering a tournament it fixes at least $t$ distinct
orientation bits, one outgoing per pivot and no opposite pair.
Thus each trace covers at most $2^{\binom t2-t}$ tournaments,
proving the stated count.

## 3. Forcing a prescribed pivot and simultaneous exchanges

Fix $r\in P$, $t\ge5$. For each pair outside $r$ distribute
one part to $R_*$ and the opposite part to $R_r$. Include
$N_r$ in both rows. Include the private parts of all other
pivots in both. Thus each of the two rows is admissible.
Together they test all blockers except those in $B_{jr}$
for $j\ne r$. Choose a cyclic permutation $\sigma$ of the
other pivots and set
$$
                   R_j=N_j\cup B_{\sigma(j),r}\qquad(j\ne r).
$$
Again these rows are admissible. Join two nonconsecutive
ordinary sites on this cycle by a bare edge.

An excess must use $*$ and $r$, since the bonus already
returns $r$ and every ordinary site returns its index. With
both present, selecting $j\ne r$ permits returning $\sigma(j)$
as well. Thus the selected indices off $r$ are closed under
$\sigma$ and must be empty. Hence $T+r$ is a maximum in $H$
through $r$ missing every other pivot. For every $j\ne r$
there is at least one blocker in $T$ and all of them lie in
$B_{jr}$. Independence ensures that adding $r$ does not itself
block $j$.

If each such bundle has a point $a_j$ covering its blockers,
these points are all selected and distinct. For every subset
of the other pivots one can simultaneously replace $a_j$ by
$j$ on that subset. This gives $2^{t-1}$ maxima through $r$.
In particular this works for the single-contact case despite
the complete graph of conflicts among the trimmed rows.

## 4. An order gain missed by individual pair tests

Start with $t\ge5$ independent pivots. For every pair install
one length-three path between them with private interiors and
no other edges. Write $m=\binom t2$. This triangle-free graph
has rank $m+1$. With $s$ pivots selected at most
$m-\binom s2$ interiors can occur, giving the upper bound.
One pivot and one interior per path suffice. Any prescribed
pair of pivots occurs together in a maximum by taking one
interior from each of the other paths. But three pivots cannot
occur together, precluding the full exchange family of §3.
Also the exterior alone has rank $m$. Thus either §2 or §3
gains one point without raising the cap.
The §2 output has rank exactly $m+1$ since the bonus and the
untested end of every path coexist. Every pair of full rows
was incompatible and any common deletion clearing a proposed
set of full-row pairs costs at least one point per pair.
This is a control below failure order.

### Tightness for a fixed installation

Conversely fix the orientation of §2 on the same paths.
Give every interior in the bonus row a new private leaf.
The $m$ pendant pairs contribute at most $m$. Of the remaining
$m$ interiors, selecting a pivot removes at least one distinct
interior by the successor condition. Hence rank is at most
$2m$, attained by the leaves and the untested interiors.
The bonus lifts this set to $2m+1$ in the output.

For §3 instead give a private leaf to every interior in
$R_*\cup R_r$. Only the $t-1$ interiors directed into $r$
remain unpaired, and each is adjacent to its own nonroot
pivot. Thus all vertices except $r$ are covered by $2m$
disjoint edges. Taking the private leaves, unpaired interiors
and $r$ attains $2m+1$, with all the exchanges in §3.
The two special rows together lift the exterior part to
$2m+2$. These examples resist the particular installation
used to define them, without asserting simultaneous resistance
or extremality.

The missing step is global. A vertex of one neighbourhood may
contact many different neighbourhoods, preventing the partition
in §2, and the exterior may itself have enough maxima to
satisfy all the tests. Section 1 permits other assignments,
but does not prove that a profitable one always exists.

[Checks](directed_rows.py) test both installations, including
marked links, and the separation family. This is a paper proof.
