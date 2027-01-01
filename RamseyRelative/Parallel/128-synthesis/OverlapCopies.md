# Paying for copies when a selection overlaps the reference maximum

The reservation in [OriginalColours](OriginalColours.md) compared
disjoint sets and paid for no copies by itself. Here a third set
transfers the bill to **all** old selections. This gives a construction
which increases order if a restricted family of excesses can be hit.
At maximum order the remaining family has a simultaneous packing
property, even when the deletion is chosen after seeing the labels.

## 1. Transfer through an actual third set

Freeze the bare edges and triangles of a four-clique-free graph $G$
of safe rank $C$. Fix a maximum $R$ and labels $X$ outside it.
Write $d_V=C-|V|$ for a safe set $V$ and $c_E(Y)$ for the minimum
omissions on a disjoint safe set $E$ needed to insert $Y$ safely.
Let $H$ bound the nonnegative part of
$$
            c_E(Y)-|Y|-d_E-d_V
$$
for disjoint safe $V,E$ and $Y\subseteq V\cap X$. Only these
labels need to be priced, but the comparison bank may vary.

Take any safe $S$ and $Y\subseteq S\cap X$. Put
$e_R(S,Y)=c_R(Y)-|Y|-d_S$. Direct restriction to $S-R$ gives
$e_R(S,Y)\le H+|S\cap R|$. A second bound is
$$
 \boxed{\qquad e_R(S,Y)\le 2H+2d_W\qquad}                         \tag{1}
$$
for **any** safe $W$ outside $S\cup R$. Indeed first compare
$S$ against $W$. Then insert $Y$ into $W$ at minimum cost to
obtain $V$, and compare $V$ against $R$. The two actual payments
are
$$
 c_W(Y)-|Y|-d_W-d_S,\qquad c_R(Y)-c_W(Y)-d_W.
$$
Their sum is $e_R(S,Y)-2d_W$. This also locates a large disjoint
payment if (1) fails for a proposed bound. The bridge may be
chosen after the entire selection is known.

At a least failure of order $n>M(C)$, choose $W$ intrinsically
maximum outside the union. If $d_W>0$,
$$
      M(d_W)\le M(C)-M(C-d_W)<|S\cup R|\le 2C
$$
by disjoint union and smaller-cap comparison. Thus with
$b=\max\{j:M(j)<2C\}$ one may take a uniform allowance
$$
              E_0=2H+2b,\qquad b=O(\sqrt{C\log C})                 \tag{2}
$$
using [Ramsey growth](RankLoss.md). In finite controls one can
also bound $e_R$ directly. No comparison is applied to an
ambient-safe set as if it were intrinsically safe.

## 2. One construction and its exact residual problem

Suppose each $x\in X$ has $t$ reserved blockers in $R$, all
disjoint across and within lists, as in OriginalColours.
Assume $e_R(S,Y)\le E_0$ throughout. Choose an integer
$1\le h<t-1$ and put
$$
                  a=\left\lfloor {E_0-1\over t-1-h}\right\rfloor
$$
for integral $E_0\ge1$ (use $a=0$ for zero). For any safe $S$
and $Y\subseteq S\cap X$,
$$
                      (t-1)|Y|\le d_S+E_0.                         \tag{3}
$$
This uses actual disjoint blockers, even if some are triangles.

Choose **any** preliminary deletion $K$ and integers
$0\le u_x\le h$ supported on $X-K$. Add $u_x$ independent twins
of $x$ to the induced remainder, with complete adjacency between
fibres over edges. Its order is $n-|K|+\sum u_x$. For each
nonempty $Y\subseteq X-K$ define
$$
    f_K(Y)=C-\max\{|S|:S\supseteq Y,\ S\text{ intrinsically safe in }G-K\}
$$
and use infinity when there is no such selection.

**Exact test.** The output has cap at most $C$ if and only if
$$
                  \sum_{x\in Y}u_x\le f_K(Y)
             \quad(1\le |Y|\le a).                                 \tag{4}
$$
Only positive-demand labels are needed. In particular if these
inequalities hold and $\sum u_x>|K|$, this is an actual order
gain. The deletion need not include $R$ and may destroy tips.

Indeed positive fibres preserve the triangle and bare status
between retained vertices of $G-K$. A safe output projects to
an intrinsically safe set there and every such set lifts with
all its copies. This proves necessity. If there is an excess,
take its projection $S$ and let $Y$ be the positive-demand labels
in $S$. Intrinsic safety implies original safety. Now
$d_S<\sum_{x\in Y}u_x\le h|Y|$, so (3) gives
$(t-1-h)|Y|\le E_0-1$. This proves sufficiency. One may use
the bounds even when $K$ removes reserved blockers because (3)
was applied in the original graph.

There is a useful sharper alternative without a prior payment
hypothesis. Any excess involving $q$ positive-demand labels
gives a disjoint payment at least
$$
                 \tfrac12((t-1-h)q+1)-b                            \tag{5}
$$
at a least failure, on that very label set. Thus checking through
a prescribed cutoff either suffices for the order gain or forces
the corresponding payment when the output fails above it.

## 3. What must coexist when the order gain fails

Choose $G$ now of maximum order at the least failure. For the
same $K$, put $m=|X-K|$ and use the inclusion-minimal nonempty
sets $Y\subseteq X-K$ with $f_K(Y)<h|Y|$ as edges of a hypergraph
on the labels. Each edge has size at most $a$ by (3). All its
witnesses can be taken **in the same intrinsic remainder**. More
precisely each optimizer for such an edge has deficit in
$$
                  [h(|Y|-1),h|Y|-1],                              \tag{6}
$$
since deleting one requirement cannot increase the minimum
deficit, and proper subsets are not edges or supersets of edges.
For singletons use nonnegativity.

Every subset of more than $|K|/h$ labels contains an edge, by
(4) with demand $h$ there and zero elsewhere. Consequently every
maximal disjoint edge packing covers at least
$m-\lfloor |K|/h\rfloor$ labels. There is also a weighted version.
For **any** $0\le u_x\le h$ choose inclusion-minimal violations
of (4) for these demands. Every maximal disjoint packing covers
weight at least $\sum u_x-|K|$, since one could otherwise keep
all the uncovered demands. The upper endpoint of (6) becomes
$\sum_{x\in Y}u_x-1$, and the lower one becomes
$\sum_{x\in Y}u_x-\min_{x\in Y}u_x$ by testing the largest proper
demand. Disjointness refers to labels and reserved blockers.
The old maximizing sets can overlap.

**Packing with a second exclusion.** Let $B\subseteq X-K$ and
$p$ be a positive integer with $h|B|>|K|+p$. Suppose each
intrinsic witness of a violation using only $B$ with deficit
below $ha$ has a specified set of at most $p$ points outside
$B\cup K$ belonging to that witness. One may prescribe, for
example, one or more points of its intersection with a fixed
region. Then the specified sets have transversal number at least
$h|B|-|K|$. A smaller transversal could be deleted in addition
to $K$, retaining all demands on $B$. Any new excess would give
a witness already intrinsically safe before the further deletion
and avoiding the transversal, impossible. In this statement use
**all** violating selections, not just optimizers. The same
proof allows an empty specified set, interpreted as having no
finite transversal. If all specified sets are nonempty a maximal
disjoint packing has size at least $(h|B|-|K|)/p$ rounded up.

### Whole conflicts in different selections

Here is a way to use the budget simultaneously on labels and on actual
cliques. Assume $h=\lfloor(t-1)/2\rfloor\ge1$ and
$k=|K|\le hm/2$. At maximum order there exist intrinsically safe
selections $S_j$ in the **same** graph $G-K$ such that

* Their full label traces $Y_j=S_j\cap X$ are nonempty and disjoint,
  $q_j=|Y_j|\le a$, $d_{S_j}<h q_j$, and $\sum q_j\ge m/8$.
* There are at least $hm/120$ records, each consisting of an original
  blocker at a label $x\in Y_j$, a point $p$ of that blocker missing
  from $S_j$, and a second original forbidden clique containing $p$
  and meeting $S_j-(X\cup R)$. Every point of the second clique lies
  in $R\cup(S_j-X)$. The blocker and the second clique are recorded
  whole. Across records all vertices except the labels are disjoint.
  Each label is charged at most $t$ times.

In particular a positive fraction of the $m$ labels have
$\Omega(t)$ records each. For $K=\varnothing$ the whole packing
is in the original graph. For general $K$ the witnesses avoid $K$,
but the original reservations and second cliques may use deleted
points of $R$.

**Proof.** For every intrinsically safe $S$ in $G-K$ with
$q=|S\cap X|>0$ and $d_S<hq$, choose one missing point per
reserved blocker of its labels. This is possible by original
safety. These $tq$ different points form a set $P\subseteq R-S$.
In $(S-X)\cup P$ take a maximal family of disjoint **original**
forbidden cliques. Every clique uses a point of $P$ by safety
of $S$ and a point of $S-(X\cup R)$ by safety of $R$.
Removing the union of the cliques leaves an originally safe set.
Its order bound forces at least
$
                 (tq-q-d_S)/3\ge hq/3
$
cliques. Retain exactly $\lceil hq/3\rceil$ and take as a packet
the points of these cliques in $S-X$, at most $2hq$ points.

Choose a maximal list of these selections with disjoint full
label traces and disjoint packets. Put $Q=\sum q_j$. Delete
all their labels and packets in addition to $K$. Give $h$ extra
copies to each of the $m-Q$ remaining labels. If the order
increases, maximal order forces an excess. But its projection
is intrinsically safe already in $G-K$ and avoids every retired
point. Its full label trace and packet therefore extend the list.
Thus $h(m-Q)\le k+(2h+1)Q$, giving $Q\ge m/8$. This argument
uses full traces, not minimal violations, so the lower bound
in (6) is not claimed here.

For each retained clique choose one of its $P$ points and attach
that point's entire reserved blocker. Within each list of cliques
a point can be chosen only once. Globally the attached blockers
are disjoint by the disjoint label traces and reservations.
Each nonlabel point belongs to at most two expanded records.
Indeed as a missing point in $P$ (including an unchosen one)
or a mate of a chosen point it is in at most one record in that
role, since each reserved blocker contributes just one missing
point. As a point of the selection it occurs in at most one
packet. There are at most four nonlabel vertices per record.
Thus greedily keeping a record rules out at most four others.
At least $hQ/15$ records survive. Since $t\le 4h$, the bound
on heavy labels follows by discarding labels with fewer than
$h/240$ records.

The second cliques are actual conflicts of the mixed return.
Two of their vertices may be missing reference points. They
need not obstruct a return of the distinguished point alone.

## 4. Scales and scope

Take $t,m_0=|X|,L$ from [OriginalColours, §1](OriginalColours.md),
so $m_0=\lfloor L/t\rfloor$, and $h=\lfloor(t-1)/2\rfloor$.
The three available scales are $L=\lambda C/\log C$ with independent
labels, $\lambda C/\log\log C$ with independent labels, and
$\lambda C$ with unrestricted labels. The last two use the
independence preprint cited there. If $H=o(L)$ then
$$
 a=O((H+\sqrt{C\log C})/t)=o(m_0),\qquad
 ha=O(H+\sqrt{C\log C}).
$$
For every deletion avoiding $X$ of size at most $hm_0/2$, the
minimal-violation packing therefore has
$\Omega(L/(H+\sqrt{C\log C}))$ disjoint edges and covers at
least half the labels. Each edge has its own near-maximum
witness in the common remainder, within the narrower band (6).
The same choices of $R,X$ and reservations work for every
deletion, while the packing may change. If $a=0$, (4) already
gives a gain with no deletions. Separately the full-trace construction
gives $\Omega(L)$ whole records on disjoint nonlabel points, with
each witness using only $o(m_0)$ labels. This contrast of scales
holds simultaneously for any one allowed deletion.

The estimate puts the burden on **small** jointly requested
subsets and on the much less understood large-payment branch.
It does not guarantee an affordable transversal. Even a linear
number of independent singleton requirements could each have
many distinct witnesses. The order mechanism here is ordinary
copying, as in [FullStarts](FullStarts.md). The new restriction
comes from pricing all overlapping selections and bounding the
sizes and deficits of the minimal violations for the entire
range of demands. No assumption that a single maximum realizes
different edges of the packing is made.

## 5. A selective deletion that gains order

For arbitrary $m\ge2,t\ge3$ let the first component be $K_{t,t}$
with label $x_1$ in its left shore. Put its right shore in $R$.
For every remaining label take $t$ triangles meeting only at
that label and put their other $2t$ points in $R$. These are
all the edges. This is a below-order control with the prescribed
reservations and $C=|R|=t+2t(m-1)$. The triangles are important
here because their opposite pairs can be selected together in
the presence of the external tip.

Each label after the first costs $t-1$ in deficit when present.
Thus $E_0=t-1$ works directly for all overlapping selections, with
equality on a maximum using $x_1$. At $h=\lfloor(t-1)/2\rfloor$
the cutoff is one. Before deletion the first label alone prevents
giving every label $h$ extra copies. Delete $h$ other left-shore
vertices. The rank stays $C$, but the first label now needs
deficit $h$ and all singleton tests pass. The net gain is
$(m-1)h$ without deleting any of $R$. No first-failure property
is asserted for the example.

[Finite checks](overlap_copies.py) compare intrinsic output rank
with the cutoff, exercise the bridge and whole-clique payments,
and test the selective deletion.
