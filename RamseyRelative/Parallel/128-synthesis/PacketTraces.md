# Splitting a whole packet on the actual exterior selections

[DeepPacket](DeepPacket.md) forced disjoint blockers in the whole
exterior if common deletion fails. Here we use blockers **inside
each competing exterior selection**. Different selections need
not have any blockers in common. One installation of split rows
works against a bank of selections and against all traces near
them on the assigned points. A common triangle tip can stay in
place. Even the points of an individual triangle blocker may be
assigned differently in different copies.

There are two useful regimes. One tests exponentially many
representatives in the credit per label. Another forces separation
by a growing multiple of the deficit while only testing sublinear
deficits. Section 5 separates this from full requests on a family
approaching Ramsey order from below.

## 1. The installation and the test

As in DeepPacket take a four-clique-free $H$ of order $n-k$, with
independent labels $I$ of size $l$, exterior $V=V(H)-I$, and
integers $p\ge1$, $d\ge1$ such that
$$
 |S|+(p-1)|S\cap I|\le c=C-d
                  \qquad(S\text{ safe in }H).                    \tag{1}
$$
Always use the bare edges and triangles of $H$, even on $V$.
A blocker for $i$ is a singleton bare neighbour or the opposite
pair of a triangle through $i$. A trace $S$ is a safe subset of
$V$, of deficit $j=c-|S|$.

Use a triangle-free template $Q$ on $m$ points with independence
at most $t$ and a proper colouring with $h$ colours. Use $r$
copies per label. Write $B=rt$, $X=p/h^2$. Assume
$$
 X\ge 128\log(2rh+2),\qquad
 L=\min\{X/(64t),p/(64B)\}\ge 2.                                \tag{2}
$$
For each label in each copy independently partition its whole
neighbourhood into $h$ rows. Remove $I$ and put in all $lr$
copies with no edges between copies. Each site sees the row
of its colour, in addition to its template neighbours.

Take a bank of at most $\exp(X/128)$ records. Each record specifies
some labels and, for each such label $i$, a fractional list of
blockers with total weight at least $p/4$. Within **one record**
the total incident weight over all labels at each exterior point
is at most one. Write $W$ for the union of the listed points,
and $u$ for the number of unspecified labels. A trace is covered
by this record if
$$
             j+1>uB,\qquad
 |W-S|< L(j+1-uB)+X/64.                                         \tag{3}
$$
If all traces with $j<lB$ are covered, the rows can be chosen
to give cap at most $C-d$ at loss
$$
                         K=k+l-lrm.                             \tag{4}
$$
In particular $K<\Delta_d(C)=M(C)-M(C-d)$ pays, with $M$ the
triangle-free Ramsey order at a given independence bound.
In fact the size bound on the bank applies separately to the
number of **different weighted lists per label**. The global bank
may contain all combinations meeting the point capacities.
One can also test only inclusion-maximal traces if the records
and (3) are used for the maximal traces **with their actual
deficits**. See the qualification below about extension.

## 2. Why the same rows work

Each row lies in a neighbourhood, so is triangle-free and gives
no bare edge of $H$ a tip. Adjacent sites have disjoint rows.
Consequently the output is four-clique-free, all site edges
stay bare and the exterior part of a safe selection is a trace.
A listed singleton in the site's row is isolated there, so is
forbidden with its site. A listed pair in the row is forbidden
in full with the site. This tests old conflicts even if other
tips are lost.

Fix one label, and assign each neighbour a uniform colour
independently in every copy. For one record and any $s\ge1$
distinct (copy, colour) choices, call a blocker hit when it lies
wholly in at least one chosen row. For a copy with $a$ choices,
its chance of catching a given blocker is at least $a/h^2$.
Thus each blocker has miss probability at most $\exp(-s/h^2)$.

Here is the weighted tail proof, including correlations. If
nonnegative functions $f_e$ depend on independent inputs indexed
by the points of $e$ and the weights satisfy $\sum_{e\ni v}w_e
\le1$, then
$$
 \mathbb E\prod_e f_e^{w_e}\le\prod_e(\mathbb E f_e)^{w_e}.
$$
Integrate one input at a time, using Hölder with the incident
weights and a constant function for unused weight. The inputs
here are whole vectors of colours at individual neighbours.
Write $Y$ for total weight hit and $w\ge p/4$ for total weight.
With $f_e$ equal to $\exp(-1)$ on a hit and one otherwise,
$$
 \mathbb E e^{-Y}
 \le \exp(-(1-e^{-1})(1-e^{-s/h^2})w).
$$
For $s\le h^2$ this gives
$\Pr(Y<Xs/32)\le \exp(-Xs/32)$, since
$1-e^{-s/h^2}\ge s/(2h^2)$.
For $s>h^2$ we also need a tail decaying in $s$ to sum over choices.
Put $z=s/h^2>1$. Apply the same inequality to the exponential
of $z/2$ times each miss indicator. This gives
$$
 \Pr(Y<w/8)
 \le \exp\big(w[(e^{z/2}-1)e^{-z}-7z/16]\big)
 \le \exp(-wz/8),
$$
using $(e^{z/2}-1)e^{-z}\le1/4$. Hence with failure probability
at most $\exp(-Xs/32)$ in either case,
$$
                         Y\ge\min(Xs,p)/32.
$$
Sum over at most $(rh)^s$ choices and the distinct lists for this
label in the bank. By (2)
the sum is below one. Choose a successful outcome separately
for each label. This needs no union bound over $l$ because
different labels use different copies and may share exterior
points freely.

If a safe selection takes $v>0$ sites of this label, it uses
at least $v/t$ distinct (copy, colour) choices and $v\le B$.
The hit weight is therefore at least $Lv+X/64$, using (2) and
$s\ge1$. Each hit loses a point from the exterior selection.
The incident weight constraint adds these losses across the
specified labels of the **same** record. An excess over $c$ would
need at least $j+1$ sites, of which at least $j+1-uB>0$ are
specified, contradicting (3).

For clarity, a larger exterior trace need not still admit the
selected sites. To extend the test from maximal traces to all
traces, keep its covering record. Removing $a$ points increases
$|W-S|$ by at most $a$ and the right side by $La$, so (3)
persists. No compatibility of the extension with the sites is
needed.

## 3. Obtaining the records without an ownership assumption

Take any reference trace $T$, $a=c-|T|$. For **every** $D\subseteq I$
the minimum cover in $T$ of all blockers there at labels of $D$
has size at least $p|D|-a$. Indeed after removing a cover one can
add all of $D$ and use (1).

Pack blockers contained in $T$ fractionally with point capacity
one and per-label capacity $p/2$, maximizing total weight. The
value is at least $(pl-a)/2$. To see this, take any nonnegative
dual prices $x_i$ on labels and $y_v$ on points with
$x_i+\sum_{v\in e}y_v\ge1$ for each blocker $e$ of $i$ in $T$.
For $0<s\le1$, points with $y_v\ge s/2$ cover all blockers of
labels with $x_i\le1-s$. Integrating the cover lower bounds gives
$$
 2\sum_v y_v\ge p\sum_i(1-x_i)_+-a.
$$
This proves the claim by finite linear programming duality.
The shortfall from total capacity is at most $a/2$, so at most
$2a/p$ labels have weight below $p/4$. Forget them. This gives
one record supported on $T$ with $u\le2a/p$.

In particular a trace $S$ of deficit $j\ge a$ is covered if
$$
                     |T-S|< (L/2)(j+1)+X/64,                     \tag{5}
$$
since $uB\le 2aB/p\le j/2$. The test is simultaneous over the
bank. It does not use a different installation for each $T$.

If (4) pays at a first failure, order the maximal exterior traces
of deficit below $lB$ by increasing deficit. Keep the first and
then every trace not satisfying (5) with an earlier kept trace.
There must be **more than** $\lfloor\exp(X/128)\rfloor$ kept
traces. For each earlier $T$ and later $S$,
$$
        |T-S|\ge (L/2)(j+1)+X/64,\qquad |S-T|\ge |T-S|-j.
$$
These are selections in one graph. They may rely on support
from labels, so are not claimed intrinsically safe in $H-I$.

### A local obstruction even for different choices on every trace

For each label prepare an arbitrary menu of at most
$\exp(X/128)$ weighted lists, each of mass at least $p/4$ and
point loads at most one. Include no requirement that lists from
different menus be compatible. For any trace of deficit $j$ one
may look for a jointly feasible choice, one list contained in
the trace for each of all but $\lfloor j/B\rfloor$ labels,
respecting the common unit capacities. Every success of this
test satisfies (3) with $W\subseteq S$. Thus when (4) pays in
a first failure, **every menu system** misses some maximal trace
with $j<lB$. This includes menus designed after inspecting all
traces. The LP above can serve each trace individually with
at most $2j/p$ exceptions. The obstruction concerns reusing
the lists. Mere multiplicity of global traces is insufficient
if they use few different local lists in compatible combinations.

## 4. Two choices at packet scale

Assume $p\to\infty$ and $k+l\le Apl$ for fixed $A\ge1$.
Use a triangle-free extremizer at $t$ with $m=M(t)$ and take
$r=\lceil 2Ap/m\rceil$. Then (4) is negative.
By [Ramsey growth](RankLoss.md), $m=\Theta(t^2/\log t)$.
One can use $h=O(t/\log t)$ colours as in
[SplitNeighbourhoods](SplitNeighbourhoods.md), by greedily taking
independent sets in dyadic size ranges. Use $h$ of this order
by allowing empty colours.

* Taking $t$ a sufficiently large constant gives $X=\Theta(p)$,
  and $L$ can be any prescribed constant lower bound. This forces
  $\exp(\Omega(p))$ separated traces.
* Taking $t=\lfloor(p\log^3 p)^{1/4}\rfloor$ gives
  $X=\Theta(\sqrt{p\log p})$,
  $L=\Theta((p/\log p)^{1/4})$ and
  $lB=O(pl(\log p/p)^{1/4})=o(C)$ by (1).
  Thus even among traces of sublinear deficit the separation
  factor over the larger deficit diverges, with at least
  $\exp(\Omega(\sqrt{p\log p}))$ traces.

Both options allow preliminary common exterior deletions charged
to $k$ while retaining (1), by applying the result to the induced
remainder. There is no assumption on independent Ramsey jumps.

## 5. A split wins where every linear full request loses

At a large scale $N$ put $p=\lceil\log N\rceil$,
$l=\lfloor N/(p\sqrt{\log N})\rfloor$, $f=4pl+1$.
Choose $C\in[N,2N]$ with
$\Delta_1(C)=O(N/\log N)$ and $\Delta_f(C)=O(fN/\log N)$
by telescoping over the interval and taking four times each mean.
Put $b=C-f$. Take a triangle-free extremizer $F$ at $b$.
Remove a maximum independent set $A_0$ for purposes of choosing
the next sets, then take a maximum independent $A_1$ in the
remainder and a maximum independent $A_2$ after that. Keep the
whole of $F$ in the graph. Both later sets have size at least
$\lfloor b/2\rfloor$ since $M(\lfloor b/2\rfloor)\le M(b)/2$
and $2b=o(M(b))$. As in [DeepPacket §4](DeepPacket.md), Hall
matches $A_2$ into $A_1$.

Add independent labels $I$ in two nearly equal classes, each
label joined to its entire corresponding $A_1$ or $A_2$. Add
a seed $x$ seeing only $4pl$ points of $A_1$. For each label
$i$ give it $p$ separate gadgets. In each use an edge $uv$ with
tips $i,z$ and two pendant leaves at $z$, with no other edges.
All auxiliary vertices are fresh. This is four-clique-free.

Each gadget contributes at most four vertices apart from the
label, attained by $u,v$ and both leaves. With the label selected
the maximum is three. Thus the original cap is exactly $C$,
attained with $A_0,x$ and all the fours. Open $x$ by deleting
its closed neighbourhood. This gives $k=1+4pl$, $d=1$ and (1),
since selecting any label loses at least $p$ gadget points.
In particular $n/M(C)\to1$ by the choice of $C$ and $n<M(C)$
for large $N$ since $\Delta_f(C)\ge M(f)$ dominates $O(pl)$.

Use **one record** listing all $pl$ private pairs with weight
$1/2$ each. Every trace of deficit $j$ misses at most $j$ of
their endpoints. In a gadget omitting $z$ this is immediate.
Taking $z$ excludes both leaves and at least one endpoint,
so the local loss is at least the number of missing endpoints
there too. Consequently (3) holds for every trace. Section 4
gives order gain at cap $C-1$ with no additional deletion.
The rows can ignore the large classes completely in this example,
by restricting the random partitions to the listed points.
The argument for safety in §2 only uses those points.

In contrast allow an additional exterior deletion of $O(pl)$
and remove $I$. Consider any triangle-free site graph with
requests, with independent site sets of size at most $p$ times
their number of distinct requested names, rows containing all
surviving bare neighbours of requests, adjacent rows disjoint,
and no surviving bare edge given a tip. Both classes retain
a common bare neighbour for their users and a matching edge
survives between classes since $pl=o(b)$. So no site can
request both classes, and all sites requesting a given class
are independent. No site can have empty request. This bounds
the total by $pl$ sites. The loss exceeds $\Delta_1(C)$ even
before charging any additional deletion.

This is a separation at one opening and at costs linear in
the total ticket count. The example also admits other reductions,
including deletion of the private gadgets with the labels.
The unresolved case needs many separated traces despite a
common packet. The theorem supplies no universal upper bound on
their number. [Checks](packet_traces.py) exercise the weighted
tail, the projection, and the split versus full requests.
