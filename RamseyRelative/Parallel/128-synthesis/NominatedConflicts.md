# Paying for returns with one endpoint per diamond

For every safe pool of size comparable to the cap at a maximum-order
least failure, one can pack $\Omega(C^2/\log C)$ **vertex-disjoint
original forbidden cliques outside the pool**, with distinct projected
pivot pairs. Each point comes from a nominated obstruction to returning
a pivot. For a one-pivot triangle we may nominate either endpoint,
reserve the whole exterior diamond evidence, and change nominations
after every deletion. The exterior evidence stays disjoint across
records. Overlaps of rows, and ordinary marked edges between rows,
do not count as conflicts.

The proof gives an affordable smaller-cap reduction if the final pair
graph is cheaply colourable on any profitable subpool. It uses the
price of opening *all* pivots even when returning only some. This
removes the support feedback of [ActiveContacts](ActiveContacts.md)
from the deletion argument. The other pivots are absent throughout.

## 1. A common bill for any safe pool

Let $G$ be four-clique-free of safe cap $C$ and order $n>M(C)$
at the least failing cap. Here $M(i)$ is maximum triangle-free order
at independence at most $i$, with $M(0)=0$. Write $B(a)=n-M(C-a)$
for $1\le a\le C$. Fix an originally safe pool $P$ of $t$ pivots.
It contains no original bare edge or triangle. Adjacencies in $P$
are allowed. Delete any additional exterior set $Y$ and put
$W=V(G)-(P\cup Y)$.

Give each pivot $i$ an initially empty payment row $U_i$ in $W$.
Make the following choices in this one graph.

* For each original bare edge $ix$ with $i\in P,x\in W$, put $x$
  in $U_i$.
* For each triangle $ijx$ with $i,j\in P,x\in W$, put $x$ in
  the row of **either** pivot.
* For each triangle $ixy$ with $i\in P,x,y\in W$ for which $xy$
  has a tip $z\in W$, put **one** of $x,y$ in $U_i$. Choose any
  such $z$ and remember $\{x,y,z\}$ as evidence for that entry.

The first two entries cost just $\{x\}$ as exterior evidence.
Repeated entries may keep any one of their justifications.
Each row lies in a single neighbourhood, so it is originally safe.
Indeed the neighbourhood is triangle-free and every internal edge
has the pivot as a tip.

For any nonempty $A\subseteq P$, let $U(A)=\bigcup_{i\in A}U_i$.
The induced graph on $W-U(A)$ has safe cap at most $C-|A|$.
An intrinsically safe selection there is originally safe and can
take all of $A$ back. Only the last type of blocker needs checking.
A selected edge $xy$ must have a surviving tip, hence had one in
$W$ and one endpoint was removed if its pivot was requested.
This is the unconditional part of [SafePivotBlocks](SafePivotBlocks.md).
In particular
$$
                   B(|A|)\le t+|Y|+|U(A)|.                    \tag{1}
$$
If this fails we have explicitly constructed a smaller counterexample.
No row is installed as a new neighbourhood.

## 2. Disjoint records with adversarial projections

Start with any preliminary $Y_0$ and any graph $J$ of exempt
pivot pairs. At each step compute the rows afresh, with arbitrary
legal choices. Take an original forbidden clique $Q$ in $W$ (bare
edge or triangle) and assign each of its points $x$ to any pivot
$i_x$ with $x\in U_{i_x}$. For every such assignment project to
**any** pair of distinct assigned pivots. One exists by row safety.
Choices may depend on the history.

If some projection is outside $J$ and has not been used, take the
record, mark its pair used, and add to $Y$ the union of the chosen
evidence for every point of $Q$. Recompute and repeat. Stop when
all projections of the current system are exempt or used. It
suffices to inspect one projection per assignment, including all
assignments. Each step costs at most nine exterior points and
removes the entire clique. Let $m$ be the number taken and $F$
the union of $J$ and the used pairs. Every recorded clique and
all its evidence coexist in $G$. Distinctness of evidence is
between records, with no restriction on repeated pivot vertices.

**Joint price.** For every nonempty $A\subseteq P$, with
$\chi_f$ fractional chromatic number,
$$
 \boxed{\quad B(|A|)\le t+|Y|+|U(A)|
             \le t+|Y_0|+9m+C\chi_f(F[A]).\quad}              \tag{2}
$$
For each independent $L$ of $F$, the entire terminal union $U(L)$
is originally safe. A conflict in it could be assigned exclusively
to members of $L$, contradicting the stopping rule regardless of
its projection. Cover $A$ fractionally by independent sets of
$F[A]$, with weights summing to $\chi_f(F[A])$ and each pivot
covered to weight at least one. Each point of $U(A)$ is counted
to weight at least one by choosing just one of its owners. Each
covering set contributes at most $C$ points before weighting.
Apply (1). In particular overlaps cause no additional charge.

This is also a constructive test before termination. At any stage
put into a graph all chosen projections of current assignments.
Any colouring on $A$ with $q$ colours and
$t+|Y|+Cq<B(|A|)$ gives the deletion $P\cup Y\cup U(A)$.
One can also use the measured sizes of the colour unions, or the
exact size of their union. The same choices serve all $A$.

## 3. Ramsey order forces a dense graph of used pairs

Put $a=\lfloor t/2\rfloor\ge1$. Trim pivots of degree greater
than $4m/t$ in the graph of used pairs, keeping at least $a$.
On any $a$ survivors greedy colouring uses at most $1+4m/t$
colours for the used pairs. Intersect these colour classes with
a fractional colouring of $J$ (each independent set in the latter
is split by the greedy colours). Thus
$$
 (9+4C\chi_f(J)/t)m\ \ge\
 B(a)-t-|Y_0|-C\chi_f(J).                                     \tag{3}
$$
There is a stronger additive estimate for exemptions of bounded
maximum degree $D$. Colour the union greedily after trimming, giving
$$
 \boxed{\quad (9+4C/t)m\ge B(a)-t-|Y_0|-C(1+D).\quad}          \tag{4}
$$
In particular with no exemptions, $B(a)\ge M(a)$ by disjoint union.
For fixed $\eta>0$ and $t\ge\eta C$, [Ramsey growth](RankLoss.md)
therefore gives $m=\Omega_\eta(C^2/\log C)$ even after any
$|Y_0|\le c_\eta C^2/\log C$ and $D\le c_\eta C/\log C$ for
a sufficiently small constant. On using the additional order
upper bound discussed in [DensePools §5](DensePools.md#5-positive-fractions-and-concentration)
this scale is $\Omega_\eta(n)$. The finite prices and the
$C^2/\log C$ conclusion need no such upper bound.

For example, partition the pivots arbitrarily into parts of size
at most $1+D$ and exempt all internal pairs. Every packed record
then joins different parts. More generally (2) controls every
subpool in the same terminal graph even when nominations changed
during packing.

**A direct diamond case.** If $P$ is independent, one may include
all its original bare neighbours in $Y_0$ when they fit the budget.
Then every point of every recorded clique comes with a triangle
$ixy$ and an exterior triangle $xyz$ on the same spine, with
$i$ its actual assigned pivot. The tips $i,z$ are nonadjacent.
In particular both projected pivots are direct diamond tips.
For a safe pool the same conclusion holds on also paying for
the exterior tips of internal pivot edges. When these singleton
costs are large, (4) still holds for the mixed records.

## 4. Two simultaneous safe shores at nearly linear size

We can insist on balanced pivot loads. For $t\ge\eta C$ fix
$L=\lceil C/\log C\rceil$ for large $C$. During the packing stop
using a pivot as soon as it occurs in $L$ records, counting **all**
assigned owners and both pivot tips of any two-pivot singleton.
Each record uses at most six pivots. At any stage allow just
assignments using available pivots with evidence using only
available pivots. To avoid losing a payment of an available owner
because of a second, retired pivot, construct the rows for the
available pivots from scratch ignoring triangles with a retired
pivot. These triangles cannot interfere with the return of a
subset of available pivots since all of $P$ is open. Evidence for
a one-pivot charge always has its other tip outside $P$.

If at least $t/4$ pivots retire, we already have $tL/24$ records.
Otherwise more than $3t/4$ pivots remain. Apply (2) on subsets
of those available pivots, still paying $t$ for the original pool.
Trimming degrees greater than $4m/t$ leaves at least
$\lfloor t/4\rfloor$ available vertices. Thus (4) holds with
$a=\lfloor t/4\rfloor$ in this case. With the constants for
$Y_0,D$ sufficiently small as before, either case gives
$m=\Omega_\eta(C^2/\log C)$ with pivot load at most $L$.

Join two records for any of the following reasons.

* They use a common pivot.
* Their exterior supports have an edge between them.
* An exterior support point of one sees a pivot used by the other.

There are at most $3mL$ pairs of the first kind and $9mC/2$
of the second, by disjoint supports and maximum degree at most $C$
(neighbourhoods are safe). The third kind costs at most $LtC$
pairs **in total**. Count all edges out of $P$ once, then allow
at most $L$ records at their pivot end. This is $O_\eta(mC)$.
Taking earliest vertices in random closed-neighbourhood orders
and using convexity, a graph on $m$ vertices with $e$ edges has
an independent set of size at least $m^2/(m+2e)$. We obtain
$$
                  \Omega_\eta(C/\log C)
$$
records without any of those interactions. Edges between pivots
of different records are allowed.

For each projected pair $i,j$, choose distinct points $x,y$ of
its clique assigned to $i,j$ respectively. Then $i,x,y,j$ is a
path and the two shores
$$
           A=\bigcup\{i,y\},\qquad B=\bigcup\{x,j\}
$$
are disjoint and originally safe, with the unions over the selected
records. The pivot portions lie in $P$. Exterior points on each
shore are independent. The only possible mixed edges are diagonals
within a record, marked by the intervening path point and forming
a matching. The separation includes off-path evidence. For
independent $P$ even the complete selected records are pairwise
anticomplete.

Taking any maximum for $P$ improves the
[earlier two-shore supply](RecordSplits.md#two-safe-shores-are-available-at-a-growing-scale).
In [SwitchTemplate](SwitchTemplate.md) use $p=2r$ indices for $r$
selected paths. The order gain before its exterior and site cover
is $M(p)-2p=\Omega_\eta(C^2/\log^3 C)$ by trimming to
$r=\Theta_\eta(C/\log C)$. Across records the only possible
arcs of the switch come from pivot-pivot edges, and an independent
pool removes even those. No bound on the remaining cover sufficient
to force positive **net** gain follows here.

## 5. What the projection rules out

For an independent pool of $t$ labels make a separate exterior
triangle $x_e y_e z_e$ for each label pair $e$. Join both labels
of $e$ to $x_e,y_e$ only in this triangle. There are no other
edges. This graph is four-clique-free. Every label pair has a
common point with direct diamond evidence, disjoint over all
pairs. Even the full activated rows of
[ActiveContacts](ActiveContacts.md) have no original conflict
in their union. Nominating $x_e$ for both labels leaves just one
independent set of payments. The new packing has size zero.
Indeed (1) for $A=P$ leaves the edges $y_e z_e$ bare, and every
intrinsic selection there takes back every label. This example
is below Ramsey order. The distinction survives arbitrary numbers
of disjoint triangles per pair.

This result converts failure of a common deletion into original
conflicts with disjoint evidence. It does not prove that a cheap
colouring or a profitable subpool exists in every first failure.
In particular disjoint records do not automatically give a safe
union of the paid points.

[Finite checks](nominated_conflicts.py) exercise the projection,
recomputation and simultaneous return.
