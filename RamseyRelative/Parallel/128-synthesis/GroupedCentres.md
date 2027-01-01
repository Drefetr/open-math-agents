# Grouping correction centres at several scales

Repeated tickets at the same label give a smaller-cap test for
[CentreSavings](CentreSavings.md). It applies to bundles of
unbounded degree. At linear opening cost, if a linear set of
tickets has no supported private pairs, the graph of their
two-owner contacts **on a single near-maximum** must give
$C^{2-o(1)}$ triangles after identifying equal labels, provided
there are $o(C)$ labels. Each such triangle requires five or
six distinct centres. The physical graph on the centres remains
triangle-free.

The source of the gain is a bound on the sum of the edge counts
over many different group sizes. Section 4 realizes the group
constraints with a tight ticket inequality. It explains why
triangle-freeness cannot just be passed to the labels.

## 1. The groups on a selection

Use [CentreSavings §1](CentreSavings.md), with the following
label-wise assignment. Each label $i$ has $b_i$ tickets. Each
surviving target pair tipped by $i$ is assigned to exactly one
ticket at $i$, and tickets receive only pairs tipped by their
label. This requires a bundle test within each label. Repetitions
within a label can be dropped before defining private pairs.
A pair is private when it has only one ticket owner. Let $L$
count the labels, $B=\sum b_i$, and $c=C-d$, $d\ge1$.
Take the induced exterior after any further common deletions,
at total loss $k$ from the input of order $n$. Use the original
ticket lists on surviving endpoints. The comparison concerns
the intrinsic rank of this one exterior.

Fix a set $A$ of $s$ tickets. In an intrinsic safe selection
$S$ of size $c-a$, suppose no private pair belonging to $A$
is live (both ends selected). For instance, it suffices that no
private pair of $A$ has a surviving supporting triangle. For
each ticket with live pairs choose a common end of those pairs.
Let $r$ be $B$ minus the number of distinct chosen centres.
Let $X$ consist of the centres chosen just once, by a ticket
in $A$, and $D$ be the live target graph on $X$. Then
$$
        |X|\ge s-2r,\qquad r+\alpha(D)\le a.                     \tag{1}
$$
Indeed an empty ticket or a repeated centre accounts for at
most two missing tickets per unit of $r$. Every live target at
a point of $X$ must lead to another centre, as otherwise it
would be private. Removing all centres except an independent
set of $D$ permits returning the whole label set. This proves
(1) by the ticket inequality. The induced selection contains
no triangle, so $D$ is triangle-free.

Group $X$ by the labels of the choosing tickets. Write $G_i$
for a group and $N_i$ for its external neighbourhood in $D$.
Then
$$
          G_i\text{ and } N_i\text{ are independent in }D,
          \qquad |N_i|\le a-r.                                 \tag{2}
$$
An edge of $D$ has exactly the two endpoint tickets as owners,
which must have different labels. Every member of $N_i$ is
adjacent to label $i$ in the opening. An edge within $N_i$
would therefore also have an owner at $i$, impossible because
neither endpoint belongs to $G_i$. In particular two members
of a group cannot be the ends of a three-edge path in $D$.

Let $Q$ be the simple graph of contacts between the nonempty
groups. A triangle of $Q$ gives three actual double targets by
choosing one edge per contact. If the choices coincide at two
corners they give either a physical triangle or a three-edge
path with ends in one group. Thus there are at least five
distinct centres. The three supporting tips exist in the same
exterior outside $S$ but are not asserted distinct.

## 2. A sum over scales

Fix an integer $b\ge2$. Split each group into parts of size $b$
and discard its last incomplete part. Write $P$ for the number
of retained parts. Thus $bP\ge s-2r-bL$. For each power of
two $t\le b$, divide each part into chunks of $t$ points,
discarding remainders. Join two chunks in $Q_t$ if there is
any edge between them. Let $N_t,e_t$ count vertices and edges.
Then
$$
 N_t=P\lfloor b/t\rfloor,\qquad t\alpha(Q_t)\le a-r,\qquad
 \boxed{\sum_t t e_t\le 2 b P(a-r).}                           \tag{3}
$$
An independent family lifts to its entire union. For the sum,
let $m$ be the number of edges between two parts. They contribute
at most $\min(m,b^2/t^2)$ chunk edges. Summing after multiplication
by $t$, splitting at $b/\sqrt m$, costs at most $4b\sqrt m$
for $m>0$. If the edges use $u,v$ points in the two parts then
$\sqrt m\le\sqrt{uv}\le(u+v)/2$. For each fixed part the sum
of the numbers of used points in all other parts is at most
$a-r$ by (2). This proves (3) for arbitrary splits, without
randomness or compatibility between scales. With
$J=1+\lfloor\log_2 b\rfloor$ and $P>0$, some scale has
average degree at most $8(a-r)/J$ since $tN_t\ge bP/2$.

Here is a finite triangle test for any scale. Write $T_t$ for
its triangle count, take $0<p\le1$ and an integer $D_0\ge2$.
Then
$$
 a-r\ \ge\
 t\left(pN_t-p^3 T_t-2p^2e_t/D_0\right)
              \frac{\log_2 D_0}{16D_0}.                         \tag{4}
$$
Sample each chunk independently with probability $p$. Discard
points of sampled degree above $D_0$ and one point per remaining
triangle. The parenthesis lower bounds expected surviving
order. Lift an independent set from a surviving graph of at
least that order.

For completeness, a triangle-free graph of maximum degree at
most $D_0$ has independent fraction at least the last factor.
Take a uniform independent set $I$. At a vertex $v$ condition on
$I$ outside its closed neighbourhood. If $j$ neighbours remain
available, the conditional probability of $v$ is $1/(1+2^j)$
and the expected selected neighbour count is
$j2^{j-1}/(1+2^j)$. If $j\ge(\log_2 D_0)/2$ the latter is at
least $(\log_2 D_0)/8$. Otherwise $D_0$ times the former is
at least $D_0/(1+\sqrt{D_0})\ge(\log_2 D_0)/8$. Sum over
vertices. The two terms together sum in expectation to at most
$2D_0\,\mathbb E|I|$, proving the claim.

## 3. A funded consequence

Fix $\epsilon>0$ and $0<\eta<1$. Suppose $s\ge\epsilon C$,
$L=o(C)$ and take
$$
 b=\left\lfloor\min\{\log C,\epsilon C/(8L)\}\right\rfloor,
 \qquad J=1+\lfloor\log_2 b\rfloor .
$$
Assume the labels with more than $\log^3 C$ tickets carry
$o(C)$ tickets altogether, automatic at first failure for the
opening costs below. Unmarked logarithms are natural. For sufficiently
large $C$ there exists $\delta=\delta(\epsilon,\eta)>0$ such
that in the setting of §1,
$$
       \#K_3(Q)\le C^{2-\eta}
       \quad\Longrightarrow\quad
       a\ge \delta\sqrt{C\log C\,J}.                            \tag{5}
$$
In particular at the ticket scale $L=\Theta(C\log\log C/\log C)$
this gains a factor of order $\sqrt{\log\log C}$ over merely
applying the triangle-free Ramsey bound to the physical centres.

To prove it, suppose $a<H=\delta\sqrt{C\log C\,J}$ for a
small fixed $\delta>0$. Then $bP\ge\epsilon C/2$. For bounding
triangle multiplicity there is a precaution when a label has
many parts. If each label has at most $\log^3 C$ tickets then
$T_t\le\log^9 C\,\#K_3(Q)$, since every chunk triangle projects
to three distinct labels. Otherwise first remove from $X$ all
labels having more than $\log^3 C$ tickets. This costs $o(C)$
points under the first-failure comparison at $k=o(C^2/\log C)$,
as detailed below. Alternatively the following argument works
without any order assumption by using a graph on **parts**
in place of $Q$ in (5).

Choose the low average degree scale from (3) on the retained
points. Set $p=C^{-1/2+\eta/4}$ and
$D_0=\lceil32pH/J\rceil$. The edge term in (4) is at most
$pN_t/4$. The triangle term is $o(pN_t)$ since
$N_t\ge\epsilon C/(4\log C)$ and
$p^2 C^{2-\eta}\log^9 C/N_t=o(1)$. Now $\log_2 D_0$ is at
least a positive constant times $\eta\log C$ for large $C$.
Equation (4) gives $a\ge c_1\epsilon\eta C J\log C/H$ for
an absolute $c_1>0$. This contradicts $a<H$ for sufficiently
small $\delta$.

Precisely, (5) for the **label** graph assumes either the stated
ticket bound, or that the labels above it carry $o(C)$ tickets.
The latter is automatic at a first failing cap with
$k=o(C^2/\log C)$. As in [SharedTargets §3](SharedTargets.md),
delete all their neighbourhoods at additional cost at most
$cB/\log^3 C$, using $B\le c$ and safety of neighbourhoods.
All these labels can be returned together. Their ticket total
$w$ satisfies $M(w)\le k+cB/\log^3 C$ by smaller-cap comparison
and disjoint union. Hence $w=o(C)$ by [Ramsey growth](RankLoss.md).
For the graph on parts, each triangle has at most $b^3$ lifts,
so no ticket bound is needed.

**Order test.** Suppose $n>M(C)$ at the least failing cap,
$B\ge\epsilon C$, $L=o(C)$ and $k=o(CJ)$. The induced exterior must have an intrinsic selection
of deficit less than $h=\lfloor H\rfloor$, since otherwise
$$
                   k\ge n-M(c-h)\ge M(h)=\Omega(CJ).
$$
Here $c\ge B\ge s$ ensures the cap is nonnegative. On this one
selection, for every set of at least $\epsilon C$ tickets with
no live private pairs, the corresponding label graph must have
more than $C^{2-\eta}$ triangles for every choice of centres.
The constants are uniform. Thus the following simpler condition
suffices to give a smaller-cap output: for such a set of tickets
exclude all its private pairs by induced deletion, and leave at
most $C^{2-\eta}$ triangles in the graph on labels joined by
surviving supported targets with exactly the corresponding two
owners in that set. Count $k$ including the deletion. This static
graph contains every $Q$ used for that ticket set.

The live conclusion is stronger than density in a union of
witnesses. It also applies after removing any fixed fraction
of the relevant tickets as long as the remaining set has the
required size. No general bound on that triangle count or on
the cost of excluding private pairs is proved here.

### One packing with almost every ticket saturated

For a physical consequence take $B=\Theta(C)$ and fix
$0<\epsilon<B/C$ bounded away from $B/C$. Pack the following
records on disjoint vertices of the exterior.

* A private pair and its supporting tip, using its one ticket.
* Three double pairs between three labels as in §1, with their
  supporting tips. Require five or six distinct centres, using
  distinct tickets at distinct centres and the same ticket
  whenever a centre repeats. Require the centres to coexist in
  an intrinsic selection of deficit below $h$ in the exterior
  before packing. Tips may coincide within this record.

Give each ticket capacity $m=\lfloor\gamma J\rfloor$ for
sufficiently small fixed $\gamma>0$. **Every maximal packing
saturates all but fewer than $\epsilon C$ tickets.** Indeed
delete its vertices, at additional cost at most $9mB$.
Choose $\gamma$ so that $k+9mB<M(h)$ by the order estimate.
The remaining induced graph still gives a selection of deficit
below $h$. It is also intrinsically safe before those deletions.
No unsaturated ticket has a live private pair there, since
its current tip would complete another record. If at least
$\epsilon C$ tickets remain unsaturated, use just these as
$A$. The label triangle conclusion gives a new record of the
second kind, using the same selection and actual surviving
tips. This contradicts maximality. Only the centres within a
record need a common selection. This packing gives
$\Omega(CJ)$ records even without a matching hypothesis.

## 4. Realizing the group constraints

Take any triangle-free graph $D$ without isolates partitioned
into independent groups whose external neighbourhoods are
independent. For each group add a label seeing exactly the
group and its external neighbourhood. Give it one ticket per
group member, the bundle of that member being its incident
edges of $D$. Add a separate tip on each edge of $D$ and a
private leaf on each tip. There are no other edges.

The graph is four-clique-free since each label neighbourhood
is bipartite and new tips have just two adjacent neighbours
and a leaf. The only bare edges are the leaf edges, also after
opening. Every edge of $D$ has precisely its endpoint
labels as label tips by the external neighbourhood condition. Every label contact has a tip
since there are no isolates. All bundles are stars.

Put $B=|D|$ and $m=e(D)$. The exact ticket cap is
$c=m+B+\alpha(D)$. In a safe set selecting core vertices $W$,
each nonisolated point of $D[W]$ forces its group's label absent.
These absent tickets pay for all such points. The remaining
isolates are independent and at most one point per tip-leaf pair
is selected. Equality holds with all labels, a maximum independent
set and all leaves. After opening, all core vertices and leaves
give the exact rank $m+B$. Thus the deficit is precisely
$\alpha(D)$, and choosing each star's own centre recovers the
prescribed $D$.

Even a complete label graph is possible. Index labels by the
binary strings of length $j\ge2$. Give each label one vertex
per bit position. Between two labels join just their vertices
at the first differing bit. Each bit layer is a disjoint union
of complete bipartite graphs indexed by the earlier prefix.
Each group's external neighbourhood uses just one shore in
each such component and is independent. This realizes all
label triangles on the same trace with $j$ tickets per label.
Its independence number is $B/2$, so it does not meet the
small-deficit obstruction of §3. The example separates the
two triangle conditions and makes no first-failure claim.

[Checks](grouped_centres.py) verify the finite inequalities and
realizations. The general proofs are on paper.
