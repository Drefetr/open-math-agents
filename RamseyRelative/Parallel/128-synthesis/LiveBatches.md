# Disjoint records witnessed together after deleting their labels

[CommonTipCost](CommonTipCost.md) gave two disjoint records per
label with bounded use of each resource. Here a large matching
of records can be required to occur on **one actual near-maximum
selection which survives removing every matched label at once**.
There is a version with independent labels. The labels can be
chosen in any prescribed positive-density region, but one cannot
specify each label in advance by this argument.

## 1. Results

Use a four-clique-free graph $G$ of order $n>M(C)$ and safe
rank $C$ at the least failure. Write $B_j=n-M(C-j)$, so deleting
fewer than $B_j$ points leaves intrinsic rank above $C-j$.
An intrinsic selection avoids triangles and edges without a
common neighbour in its host. Degrees are at most $C$ since
neighbourhoods are safe.

Fix constants $\eta,\epsilon>0$ and $A$ of order at least $\eta n$.
For large $C$ there are labels $P\subseteq A$ and an intrinsic
safe selection $T$ in $G-P$ of size at least $(1-\epsilon)C$.
Each label $x$ has one of the following records.

* A point $a\in T$ with $xa$ originally bare.
* Points $a,b\in T$ and $z\notin T\cup P$ with triangles $xab$
  and $zab$. These four vertices induce a diamond.

All records including the labels are vertex-disjoint. With the
input of [AdaptiveSampling §1](AdaptiveSampling.md) one obtains
$$
 \boxed{|P|=\Omega_{\eta,\epsilon}(C/\sqrt{\log C}).}                \tag{1}
$$
Alternatively one obtains $\Omega_{\eta,\epsilon}(C/\log C)$
labels with each new label nonadjacent to **all vertices**
of earlier records, in particular with $P$ independent. There
is no restriction on contacts in the other direction between
new resources and earlier labels. If the prescribed region has
no original bare contacts, all records are diamonds.

In both versions above the labels may be chosen so that **every**
originally safe $U$ satisfies
$$
       |T-U|\ \ge\ \Omega_\eta(\sqrt{\log C})\,|U\cap P|.           \tag{1a}
$$
This holds simultaneously for all $U$, even those using vertices
outside the construction. In particular a safe selection of size
at least $|T|$ taking $h$ labels must bring in at least
$(\Omega_\eta(\sqrt{\log C})-1)h$ further outsiders.

Both versions permit any common initial deletion of at most
$\delta n$ vertices for a sufficiently small fixed $\delta>0$
depending only on the two parameters. The records avoid it and
$T$ remains intrinsic with that deletion in force. Thus one can
also take $\Omega(n)$ vertex-disjoint records in successive
batches of the stated size, each batch witnessed in one selection.
The selections themselves need not be disjoint.

The asymptotic bounds above inherit the [Davies et al. preprint,
Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5) through
AdaptiveSampling. The finite theorem below has no such dependence.
With only [classical Ramsey growth](RankLoss.md), it yields the
ordered version with $\Omega_\eta(C/\log^3 C)$ labels,
$|T|\ge C-O_\eta(C/\log C)$ and initial deletion allowance
$\Omega_\eta(n/\log^2 C)$.

## 2. A finite price test

Use integers $j\ge1$, $L\ge1$, $m\ge1$, $b\ge1$, $a\ge1$,
where $j\le C$. Assume every originally safe $S$ of size at least
$$
                  C-j+1-m(L+1)
$$
has fewer than or equal to $b$ exceptional vertices outside it.
An outsider is exceptional if it has no original bare neighbour
in $S$ and the graph on its neighbours in $S$ has matching number
less than $2L-1$. Only exceptions in $A$ need be counted.

Choose an integer probe size $0\le w<n$ with
$$
         \exp(-bw/n)\sum_{i=0}^C\binom ni<1 .
$$
Let $e=e(G)$, $q=\lfloor e/(aL)\rfloor$, and allow an initial
deletion of size $d_0$. Sufficient conditions for $m$ records are
$$
\begin{aligned}
 d_*&=d_0+2mq,\qquad d_*+w<B_j,\\
 |A|&\ge d_*+C+4m+2b+a+\Gamma,                                    \tag{2}\\
 \Gamma&=\binom{2m}{2}\quad\text{or}\quad 4mC
                         \quad\text{for the ordered version}.
\end{aligned}
$$
The final selection has at least $C-j+1-m(L-1)$ points.
A failure of the rank guarantee in this construction supplies
an actual smaller-cap deletion.

### Preparing one attempt

Let $D$ be the deletion accumulated so far, initially the given
one. Keep $|D|\le d_*$. Write $H=G-D$. For each set $T_0$ of
size at most $C$ in $H$ list the vertices which are the unique
tip in $H$ of some edge inside $T_0$. A uniform $w$-deletion
inside $H$ hits every such list of size at least $b$ simultaneously
with positive probability, by (2)'s probe hypothesis and a union
bound. Take an intrinsic selection of size $C-j+1$ after that
deletion. Restore the probe immediately. The resulting $T_0$
is safe in $H$ and fewer than $b$ vertices were unique tips
for it in $H$, since none of those vertices could have been hit.
The probe is chosen afresh for the current graph. There is no
union bound over adaptive histories.

### Growing a matching

Start with $T=T_0$ and no records. Maintain intrinsic safety of
$T$ in $H-P$ where $P$ consists of current labels. Write $K$
for all record vertices including labels, and protect the endpoints
$K\cap T$. The other tips are outside $T$ and never labels.

At any stage before reaching $m$, put $S=T-K$. We will have lost
at most $L-1$ selected points per step and protected at most two
per step, so the exception hypothesis applies. Consider labels
$x\in A$ outside $D,T_0,K$, excluding the exceptions for $S$ and
the original unique tips for $T_0$ in $H$. Also exclude current
sole tips in $H-P$ of edges between protected endpoints. This
last exclusion costs at most $\binom{2m}{2}$. In the ordered case
instead exclude the neighbours of $K$, which suffices for the
same purpose. At least $a$ candidates remain by (2).

For a candidate $x$ inspect the edges of $T$ whose only tip
in $H-P$ is $x$. If there are fewer than $L$, remove one
unprotected endpoint per such edge, using a trial copy of $T$.
The remaining selection is intrinsic after deleting $x$ too.
If there is a record for $x$ on this trial selection disjoint
from $K$ with any required tip outside $K$ in $H-(P\cup\{x\})$ outside
the trial selection, commit that step. Otherwise undo the trial.
An original bare contact on the surviving part of $S$ is
sufficient. The old records persist because their endpoints
are protected and their tips remain available.

### Why a stall consumes edges

If no step succeeds, each of the at least $a$ candidates exposes
$L$ distinct edges in $S$ or $T$ as follows.

* With at least $L$ current sole-tip edges, use any $L$ of them.
  An edge might have one protected endpoint. It cannot have two.
* Otherwise make the trial above. If the candidate has only bare
  witnesses and no matching of size $2L-1$, one must account
  for the possibility of removing its bare witness. In fact a
  bare neighbour of $x$ cannot be an endpoint of any edge with
  tip $x$. It survives the trial and gives a successful step.
  Thus a stalled candidate has the matching. At least $L$ edges
  of it survive the at most $L-1$ trial losses. Every tip of
  each such edge in $H$ other than $x$ belongs to $K$. Indeed
  any tip outside $K\cup\{x\}$ is outside the trial selection
  by triangle-freeness and would give a successful diamond.

In both cases the tip set in $H$ contains $x$, is contained in
$K\cup\{x\}$ and has size at least two by the original unique-tip
exclusion. Thus distinct candidates expose distinct edges.
Permanently delete only $K-T$ and start again. All tips of
exposed edges are outside $T$ by triangle-freeness, so each
exposed edge has exactly one tip immediately afterwards. It can never
be exposed again. This is the change from the bare-edge accounting
of [TipCharges](TipCharges.md): a transition to **one** tip is
enough because the next probe screens out sole tips.

One may replace $e$ by the maximum number of edges in a subgraph
of $G$ in which every nonempty edge subset has an edge lying on
at most one triangle of that subset. Indeed take the earliest
exposed edge in any such subset of the charged edges. A third
point completing a triangle there is still present just after that
stall, since it is an endpoint exposed then or later. Only one
tip remains at that time.

At most $q$ stalls are possible. Each costs at most $2m$ points,
so every attempt including the final one has the stated rank
guarantee. A successful selection stays intrinsic on restoring
previous deletions except the initial deletion and the final
labels. The final labels are disjoint from all the restored
points. This proves (2).

## 3. Keeping several blockers per label

Strengthen the input to at least $4L$ bare neighbours or a
matching of size $5L$ for all but $b$ outsiders in $A$ whenever
$|S|\ge C-j+1-9mL$. Under (2) we obtain at least $m/2$ labels
and (1a) with coefficient $2L$.

Keep $K$ exactly as before, with **one primary record** per
label. In addition reserve $4L$ disjoint subsets of the selection
per label when committed, including the selected part of its
primary record. These are either bare neighbours as singletons
or opposite edges as pairs. For the next $S$ exclude all surviving
reserved points, even the surviving half of a damaged pair.
At most $8mL$ points are excluded in addition to the fewer than
$mL$ trial losses on committed steps.

A trial with fewer than $L$ losses keeps all bare neighbours
of the candidate, or leaves at least $4L$ edges of its matching.
In the latter case require the primary record to use one of
these matching edges with a spare tip outside $K$ distinct
from the candidate. If none exists, all these edges qualify
for the stall charge, of which only $L$ are needed. Secondary
pairs need no dedicated spare tips. Intrinsic safety guarantees
support whenever their two points survive. Only primary endpoints
are protected during future trials, so the cost of exclusions
and permanent deletions in (2) does not increase.

At most $m(L-1)$ reserved subsets are damaged in total, since
they are disjoint and each lost point damages at most one.
Discard labels with fewer than $2L$ intact subsets, restoring
those labels to the host. At least half remain. Taking one
of them in $U$ forces one omission from each of its intact
subsets by an original forbidden clique. Summing proves the
claim. In fact this gives a matching of $2L$ omissions to each
taken label using original edges.

## 4. Parameters

Write $l=\log C$. Here $n=\Theta(C^2/l)$ by classical Ramsey
growth, since a one-vertex return costs at most $C+1$ and leaves
order at most $M(C-1)$. Also $e\le nC/2$. Take $0<\eta\le1$,
$b=\lfloor\eta n/16\rfloor$, $a=\lfloor\eta n/4\rfloor$
and $w=O_\eta(C\log C)$ large enough for the probe.

For the strengthened version with the AdaptiveSampling estimate choose a small fixed $\xi>0$
below $\epsilon$ such that the exception hypothesis holds for
all original selections of size at least $(1-\xi)C$, with
$L=\lfloor c_\eta\sqrt l\rfloor$ for a sufficiently small positive
constant. Use that estimate with exceptional fraction $\eta/32$.
Take $j=\lfloor\xi C/3\rfloor$, so $B_j\ge M(j)+1=\Omega_\xi(n)$
and $q=O_\eta(C/\sqrt l)$. Take $m=\lfloor\gamma C/\sqrt l\rfloor$
in the first version and $m=\lfloor\gamma C/l\rfloor$ in the
ordered version. For sufficiently small fixed $\gamma>0$,
$9mL\le\xi C/3$, $2mq=O_\eta(\gamma n)$ and
$\Gamma=O(\gamma n+\gamma^2 n)$. Hence (2) holds with a small
positive initial deletion fraction. Repeating with earlier
successful records as the initial deletion until that budget is
filled gives the claimed disjoint batches.

In the ordered version we can even retain all $C-j+1$ points
of the initial selection. Keep the same $L$ for the reserves,
but reject a trial with **any** sole-tip edge. Charge just one
edge per candidate at a stall in either case, using
$q=\lfloor e/a\rfloor=O_\eta(C)$ instead. Since $m$ is only
$\lfloor\gamma C/l\rfloor$, we still have $2mq=O_\eta(\gamma n)$.
All $4L$ subsets per label survive. Here $T_0$ comes from the
successful attempt, not from a prescribed maximum.

For the elementary version put $L=1$ and
$j=\lfloor\gamma_0 C/l\rfloor$. Every exceptional point can
be individually returned to $S$ in $G$. Any independent group
of them can return together, so there are at most
$(C+1)(C-|S|)$ exceptions by greedy colouring. With
$m=\lfloor\gamma C/l^3\rfloor$ this is at most $b$ for small
enough $\gamma_0>0$. Now $q=O_\eta(C)$ and
$B_j=\Omega_{\gamma_0}(n/l^2)$, which dominates the probe.
Taking $\gamma$ small relative to $\gamma_0$ permits both
$2mq$ and $d_0$ within this last price and gives (2).

This proves existence of actual simultaneous blockers. It does
not force an affordable return or show that the blocked labels
can be profitably replaced. [Checks](live_batches.py) exercise
the probe, the protected endpoints and the irreversible charges.
