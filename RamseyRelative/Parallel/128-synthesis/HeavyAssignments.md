# Allocating heavy contacts using the actual traces

There is a way to use [CommonDeficit](CommonDeficit.md) even
when **every single withdrawal exceeds the entire price**.
The tests can be assigned to sites according to what occurs
in old safe sets. Two obstructions remain. At deficit $d$ there
can be $d+1$ different points each individually seeing the same
whole trace. Otherwise an auxiliary graph must resist list
colouring for **every** allowed choice of projections. Both
the graph and the repeated contacts use witnesses in the same
remainder. No degree threshold on an individual point is required.

## 1. Separate the two kinds of selection

Use a four-clique-free remainder $B$ at safe cap $c$ with
$k=L(c)-|B|$. Safety excludes triangles and edges without a
tip. Below the first failure use the Ramsey order $L(c)=M(c)$.
Take independent $I\cup P$ with $I,P$ disjoint, and write
$$
 a=c-\max_{T\text{ safe},\ T\cap I=\varnothing}|T|>0,
 \qquad s=k-a\ge0 .
$$
The inequality follows by adding $a$ independent sites on $I$.
Choose $1\le t\le k$, and a set $Y$ outside $I\cup P$.
For each $y\in Y$ give a nonempty list $L_y\subseteq[t]$.
A proper list colouring of $B[Y]$ partitions $Y$ into independent
tests $X_j$, possibly empty. Install $k+1-t$ full sites on
$I\cup P$ and one site per colour on
$$
                     X_j\cup (I-N_B(X_j)).
$$
There are no edges among sites. All new edges are bare and
nothing changes the old supports. The order is $L(c)+1$.

Require the following condition for the **empty trace**.
For every safe $T$ avoiding $I\cup P$,
$$
       c-a-|T|+\#\{j:X_j\cap T\ne\varnothing\}>s.               \tag{1}
$$
We will use lists guaranteeing (1) for every proper colouring.
For example give each centre its own disjoint palette. Include
in $Y$ a set of its neighbours meeting every blocker there
that avoids $I\cup P$, with those test points assigned to
that palette. This example requires disjoint assigned sets for
different centres. If there are more than $s$ such centres,
(1) follows. Each centre without a hit can join $T$, and
different hit centres use different colours. Other sufficient
conditions work equally well.

With $t>a$ one must also check $|T|+\#\{j:X_j\cap T=\varnothing\}
\le c$ for safe $T$ avoiding $I$ but meeting $P$, since these
cannot use full sites. We assume this for every proper colouring
as well. It is automatic for $t\le a$.

For a safe $S$ with **nonempty trace** $R=S\cap I$ and deficit
$d=c-|S|<t$, put
$$
 Y_S=Y-S,\qquad B_x=Y_S\cap N_B(x)\quad(x\in R).
$$
Ignore the selection if any $B_x$ is empty. Otherwise a colour
is open precisely when its class avoids $S$ and meets every
$B_x$. Indeed a full site is impossible and this condition
is exactly the test site's compatibility with $S$. Thus the
remaining obligation is
$$
                         \#\text{open colours}\le d .            \tag{2}
$$
It is necessary and sufficient, since all compatible sites
can coexist. In particular $|R|\ge a-d$ by dropping $R$.
This version prices the withdrawals by actual traces, in place
of the cardinality bound of CommonDeficit §1.

## 2. A projection theorem for the whole assignment

At each $S$ pay for any set $D_S\subseteq Y_S$ of at most $d$
points. This pays for at most $d$ colours. Ignore $S$ if some
$B_x\subseteq D_S$. Otherwise, among the unpaid points, call
$y$ complete if $R\subseteq N_B(y)$. If at any $S$ there are
more than $d$ complete points **before payment**, we have a
physical obstruction
$$
            K_{d+1,|R|}\text{ across }Y-S,\ S\cap I,
                   \qquad |R|\ge\max(1,a-d).                    \tag{3}
$$
The notation asks only for all crossing edges. A repeated
contact on a trace that is never selected at this deficit
does not qualify.

Suppose (3) never occurs. Include all complete points in $D_S$.
For each remaining $S$, choose one $x_0\in R$. For every
$y\in B_{x_0}-D_S$ choose **any** $x(y)\in R-N_B(y)$.
Add edges from $y$ to all of $B_{x(y)}-D_S$ in an auxiliary
graph $F$ on $Y$, starting with $B[Y]$. The new edges need
only be included for pairs with intersecting lists.
There are no loops. Choices may vary independently with $S$.

**Theorem.** Under the empty-trace hypotheses, either (3)
occurs or every such $F$ has a nonempty induced subgraph on
$U$ with
$$
                      \deg_{F[U]}(y)\ge |L_y|
                              \quad(y\in U).                     \tag{4}
$$
In fact each $F$ is insoluble for the specified lists.

For if properly coloured, an open colour avoiding $D_S$ must
use some $y$ on the first list $B_{x_0}$ and then some $z$ on
$B_{x(y)}$, both unpaid. Their edge forbids that colour.
Hence every open colour is paid, proving (2) and giving an
order gain. To obtain (4) take a minimal induced subgraph
with no list colouring and extend a colouring after deleting
one vertex. Equivalently successful peeling constructs the
wiring in reverse order. Auxiliary edges are never installed
in the physical graph.

This also gives a direct sufficient condition without solving
the list problem. In a common palette of size $t$, if **one**
compression is $(t-1)$-degenerate, the gain is funded. A
bipartite compression suffices for a common palette of at
least two colours. The common-palette statements still require
the empty-trace hypotheses. One can include genuine occurrences
of (3) in this test if all their complete points can be
confined to at most $d$ colours by the lists. In that case
pay for those colours instead of individual points, removing
only the complete points for that test.

## 3. Tight witnesses for changing one physical assignment

There is a second certificate independent of the sufficient
projection test. Restrict the nonempty-trace problem to a
subset of $Y$ by replacing $Y$ by this subset everywhere
in §1, keeping the same old selections $S$ and the same $t$.
Under the empty-trace hypotheses the full nonempty-trace
problem is insoluble. Choose an inclusion-minimal insoluble
subset $U$. This step needs no monotonicity under deleting
points, and the empty-trace requirements are not imposed on
smaller subsets. The empty subset works because $R$ is nonempty.

Fix $y\in U$ and a solution on $U-\{y\}$. Every colour in
$L_y$ not already forbidden by a neighbour in $B[U]$ has
a witness $S$ for which

* exactly $d$ colours were open before assigning $y$,
* the proposed colour was closed, avoids $S$ and opens on
  assigning $y$, with $y\notin S$,
* some $x\in R\cap N_B(y)$ has **no** previous neighbour
  in that colour in $U-\{y\}$.

Only one class changes, proving all three assertions.
All these witnesses refer to the same partial solution.
If a single $S$ responds to $l$ different proposed colours,
then **each** $x\in R-N_B(y)$ has at least $d+l$ distinct
neighbours in $U-(S\cup\{y\})$, one in each old open colour
and each proposed colour. Thus with
$r=\max_{x\in I}|N_B(x)\cap U|$, each such witness can serve
at most $r-d$ colours unless $y$ sees its entire trace.
In the latter case every trace point still sees $d$ distinct
old open colours in addition to $y$. These tight witnesses
are for the exact assignment problem. Different selections
need not coexist.

## 4. Charging the same marked hub cut

One may instead use the original graph, ordered cut and
adjusted starts of [CommonDeficit §4](CommonDeficit.md).
With its notation set $B=G-Y_{\rm old}$, $c=C$ and
$k=|Y_{\rm old}|+|A|-|Q|$. Here $Y_{\rm old}$ denotes the
preliminary deletion, distinct from the assignment set $Y$.
Take $I,P,Y$ outside the hub labels, and test only $T,S$
avoiding $A$ in §1. Compute all supports in $B$.
The same theorems hold. Install the sites after the ordered
operation, dropping $A$ from their rows. All new contacts
are bare, and returning the ordered labels cannot introduce
a point of any site row. Thus (1),(2) preclude an excess.
The order tie is excluded by the same profile comparison
as in JointCutCredit. Here these tests are sufficient, since
not every $B$ selection need lift to the ordered graph.

## 5. Arbitrarily expensive contacts, two outcomes

Use integers $b>a\ge2m\ge2$. Start with the $m$ triangle
gadgets of [CommonDeficit §6](CommonDeficit.md), now with
three groups $I_j$ of $b$ independent points each. In gadget
$l$ the centre $p_l$ sees three points $y_{lj}$, each joined
to its corresponding triangle point $z_{lj}$ and all of $I_j$.
Add an independent set $W$ of $3b-a$ points joined to all
of $I$ and to nothing else. Let $P$ be the centres and $Y$
all the $y$ points. The only triangles are the indicated
triples of $z$ points.

The cap is $c=3b+3m$. Each gadget contributes at most three,
by the bare matching $y_{lj}z_{lj}$ when $p_l$ is absent,
and by triangle exclusion otherwise. Taking $I,P$ and two
triangle points per gadget gives equality. Replacing $I$
by $W$ proves the avoidance price is exactly $a$.

Try $k=a+m-1$ as a proposed budget, so $s=m-1$. Give each
gadget two private colours, $t=2m$. Condition (1) holds
for **every** assignment. In a selection missing $I,P$,
each gadget either contributes at most two or hits at least
one colour, and $W$ contributes at most $3b-a$.

Every individual $y$ costs $b>a$ withdrawals. Nevertheless
a safe $S$ meeting $I$ with $d<t$ misses $W$, meets every
$I_j$ since $b>t$, and so misses all of $Y$. Use column 1
as the first point in §2 and column 0 as the missing point
for each of its neighbours, numbering from zero. The resulting
graph has just the edges between these columns within each
gadget. Put column 1 on one colour, the other two on the
second. No test opens at these deficits. Thus the construction
gains $a+m$ vertices at unchanged cap. Even the ratio $b/a$
is unrestricted. The gain exceeds the $a$ full copies by $m$.

Now make just $y_{00}$ see all of $I$. The cap, price, and
empty-trace calculation are unchanged. The displayed maximum
using all $I,P$ opens whichever colour takes $y_{00}$, giving
a genuine deficit-zero obstruction for **every** assignment.
This is the complete-point case of (3). It defeats this test
family, not all possible recoveries. Both controls are below
extremal order.

## 6. The other obstruction at arbitrary palette size

For $t\ge2$ set $n=t+1$. Use a single centre $p$ with $n$
neighbours $y_j$ and matching partners $z_j$ as above, with
a triangle on just the first three $z$ points. Use $n$ groups
of $b>t$ points in $I$. Join $y_j$ to all groups except
group $j$, and use $nb-t$ points in $W$ complete to $I$.
Give every $y$ the same palette of $t$ colours. Use $k=a=t$.

The cap is $nb+n$, attained on $I,p$ and all $z$ points
except one triangle point. The matching and triangle bounds
prove optimality as before, and replacing $I$ by $W$ gives
the stated price. Missing $I,p$ and every $y$ costs at least
one beyond the price, proving (1). At nonempty trace and
$d<t$ every group is represented, hence all $y$ are absent.
No single $y$ sees the trace. But **every two** see the
whole trace between them. In the displayed maximum $d=0$,
so no payments are available. Whichever group supplies
$x_0$, all $y$ except the one missing that group are used
in the projection. Each missing-point choice joins its owner
to every other $y$. Thus every projection contains $K_{t+1}$.
This is exact for the physical assignment too, since a repeated
colour opens on that maximum. Every proper subset of $Y$ can
satisfy the nonempty-trace problem by distinct colours. On
the remaining $t$ points any such partial solution has all
$t$ recolourings certified by the one displayed maximum.

[Checks](heavy_assignments.py) verify the projections, the
two outputs and the local empty-trace bill. The universal
gap is to exclude both complete points and insoluble projected
graphs for some affordable choice of tests in a first failure.
