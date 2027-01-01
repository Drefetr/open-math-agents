# Returning copies of the actual correction centres

The graph on correction centres can itself supply sites.
Its edges are supported in the exterior. We use them as
**bare contacts to new vertices**, retaining the old tips.
One group of copies can select both ends of such an edge.
When that happens both owner tickets must be empty on the
exterior selection. This also works across disjoint lists of
centres with the same tickets.

The construction gives a smaller-cap graph conditional on
one simultaneous availability test. In §4 it installs twice
the maximum order affordable by a disjoint triangle-free
addition at the same cap. Removing either reference set
alone saves no rank in that example.

## 1. Rows from actual witnesses

Take the induced exterior $U$ of [GroupedCentres](GroupedCentres.md),
at loss $k$ from order $n$, with ticket bound $c=C-d$, $d\ge1$.
Write $F$ for the forbidden pairs, bare in $U$. The $B$ tickets
are assigned label-wise, each target at one ticket per tipping
label. On each intrinsic safe $S$ in $U$ (avoiding triangles
and bare edges), the live pairs of a ticket have a common end
if nonempty. Hitting the live targets allows all labels back
in the opening. In particular for the set $E(S)$ of tickets
with no live pair,
$$
                          |E(S)|\le c-|S|.                         \tag{1}
$$
Use the four-point version of the bundle hypothesis: disjoint
pairs of a ticket have an edge of $F$ between them. Indeed
their four endpoints lie in the triangle-free neighbourhood
of their common label, so absence of such an edge would violate
the one-point property on traces avoiding $F$ and triangles.
The explicit crossing assumption is needed if testing only on
intrinsic selections with a smaller $F$.

Take disjoint sets $X_i$ of physical centres, each contained
in one intrinsic safe selection of $U$. The selections may
differ. Within $X_i$ use a graph $D_i$ of targets with exactly
the tickets at their ends as owners. Each centre has one
ticket, distinct inside its set, possibly repeated in other
sets. For example take the graphs of unique centres of
[CentreSavings §1](CentreSavings.md) after restricting to
unused points. Write $X=\bigcup X_i$, $D=\bigcup D_i$,
$F_X=F[X]$ and $J=D\cup F_X$.

For $x\in X$ use the following row in the full exterior:
$$
                      R_x=N_F(x)\cup N_D(x).
$$
It is independent in $U$. The $D$-neighbours lie with $x$
in one safe set and any adjacency would make a triangle.
No $F$-neighbour can see any other neighbour of $x$ by
bareness. Moreover $R_x\cap R_y=\varnothing$ on every edge
of $J$. This is immediate on $F_X$. On $xy\in D$, a common
row point using an $F$-edge is impossible, and a common
$D$-neighbour would make a triangle in one safe set. The
same argument shows $J$ triangle-free.

## 2. Installation and exact test

Add one copy of $X$ inducing $F_X$, and $l\ge0$ further copies
each inducing $J$. Put no edges between copies. Attach every
copy of $x$ to $R_x$ in the unchanged $U$. No triangle meets
a new vertex by the two row properties. In particular all
new edges are bare and all exterior witnesses remain intact.

For an intrinsic safe selection $S$ in $U$ put
$A=A(S)=\{x\in X:R_x\cap S=\varnothing\}$. The exact output
rank is
$$
 \boxed{\max_S\big\{|S|+\alpha(F_X[A])+l\alpha(J[A])\big\}.}     \tag{2}
$$
Indeed the remaining choices are independent sets on the
available indices of each copy. Thus if for every $S$ the
two extra terms sum to at most $c-|S|$, the order at cap $c$
is $n-k+(l+1)|X|$. This pays at a first failure whenever
$$
                      k-(l+1)|X|<n-M(c),                        \tag{3}
$$
where $M$ is triangle-free Ramsey order. The test may also be
used with any smaller subset of the reference points,
rebuilding the rows as needed.

### The correction paid by a selected edge

For $Y\subseteq A$ independent in $F_X$, let $P$ be the
nonisolated vertices of $D[Y]$, and $I=Y-P$. Then
$$
 \begin{split}
 &\text{the tickets on }P\text{ are distinct and in }E(S),\\
 &I\text{ is independent in }J[A],\qquad
       |Y|\le |E(S)|+\alpha(J[A]).                             \tag{4}
 \end{split}
$$
For $xy\in D[Y]$, availability of both ends forces $x,y$
both outside $S$ because each is in the other's row. A live
pair of either ticket would be disjoint from $xy$ and hence
cross it by $F$, again contradicting availability. This handles
overlap of the new selection with the reference sets. Using
only $N_F$ in the rows would miss the disjointness step.
If two members of $P$ have the same ticket they come from
different lists. Choose an incident selected edge in each
list. These two pairs must clash by $F$, violating independence
of $Y$. This proves (4).

A sharper residual test follows. For any $P\subseteq A$
independent in $F_X$ and without isolates in $D[P]$, including
the empty set, let $A_P=A-(P\cup N_J(P))$. Then
$$
          \alpha(F_X[A])=\max_P\{|P|+\alpha(J[A_P])\}.           \tag{5}
$$
One direction decomposes a selection as above, and the other
adjoins an independent set in $J[A_P]$. Hence if (3) holds
at a first failure, the same exterior selection and some
such $P$ must satisfy
$$
 \alpha(J[A_P])+l\alpha(J[A])>
       (c-|S|-|E(S)|)+(|E(S)|-|P|).                             \tag{6}
$$
Both terms on the right are nonnegative. The gap concerns
available independent sets after the paid edges have been
accounted for. A small independence number on each reference
set separately does not prove the reverse inequality.

## 3. A sufficient bound using just one reference set

For one reference $X$ the first copy is independent. Write
$W=S\cap X$ and $a=\alpha(D)$. Suppose $D$ has
$|N_D(W)|\ge |W|$ for all $W\subseteq X$ (open
neighbourhood, possibly meeting $W$). Then
$$
         |A|+\alpha(D[A])\le |X|-|W|+a.
$$
This follows from $A\cap N_D(W)=\varnothing$.
More generally $A$ misses all $D$-neighbours of points of $S$
in $X$ and all $F$-neighbours of $S$ in $X$. Thus for $l=1$
it suffices to exhibit any set $W'$ of indices such that
$$
 N_D(W')\cap A=\varnothing,\qquad
                 |S|\le c-|X|-a+|W'|.                          \tag{7}
$$
Such a set can depend on $S$. The flexibility to use points
outside $X$ in bounding $|S|$ matters in the next example.

## 4. Two interchangeable sets at the exact Ramsey price

Take a triangle-free extremizer $D$ of order $B=M(a)$ and
independence $a\ge1$. For any independent $I$ of $D$, deleting
$I$ and its neighbours leaves independence at most $a-|I|$.
Thus $|N(I)|\ge M(a)-M(a-|I|)-|I|\ge |I|$ by disjoint union
with $|I|$ edges. This extends to all $W$ by using
$I=W-N(W)$: $N(I)$ lies outside $W$ and the other $|W|-|I|$
points already lie in $N(W)$. In particular there are no
isolates.

Use two layers of the core $V(D)$, writing $x_0,x_1$ for
copies of $x$. Put in all four lifts of each edge. At each
$x$ add one label with one ticket seeing both lifts of
$N_D(x)\cup\{x\}$. In each layer at $x_i$ add a tip seeing
$x_i$ and its within-layer neighbours, and a private leaf on
that tip. Add a separate path of length three from $x_0$ to
$x_1$ with fresh interior. These are all the edges. Write
$p=3B$ for the number of tip-leaf pairs plus paths.

The lifted core is triangle-free, the labels and tips have
triangle-free neighbourhoods, and the paths introduce no
triangle. Thus there is no four-clique. All path and leaf
edges are bare. Each contact from a label or tip into the
core is supported since $D$ has no isolates. After opening
the labels, every cross-layer core edge becomes bare, and
each within-layer core edge retains a tip. Take $F$ to
include all exterior bare edges. The remaining targets are
the two within-layer copies of each edge, owned precisely
by the tickets of its ends. Within one layer each ticket
is a star, and pairs of that ticket in different layers
clash on a bare cross edge. Hence the four-point test holds.

For any selection let $W'$ be the projected set of chosen
core vertices. The tip-leaf pairs and paths together with the
core contribute at most $p+|W'|$. A path contributes at most
one interior and loses that point if both its terminals are
chosen. In the labelled graph every nonisolated point of
$D[W']$ excludes its own label, even if the selected lifts
are in different layers. Thus the exact labelled cap is
$$
                            c=p+B+a .
$$
For equality take all labels, one layer of an independent
$a$-set, all leaves and one compatible interior per path.
The opened exterior has exact rank $p+B=c-a$: take one
whole layer, all leaves and one compatible interior per path.

Use that layer as $X$ and its graph as $D$. Every row sees
both layers of every neighbour, through $D$ in its own layer
and $F$ in the other. Consequently (7) holds for the projected
$W'$ of every exterior selection. The installation with $l=1$
adds $2B$ vertices at cap $c$. Equality is possible by taking
no core, all leaves, one interior per path, the entire first
copy and a maximum independent set of the second.

In contrast, any disjoint triangle-free addition at cap $c$
has order at most $M(a)=B$ because the exterior already uses
$c-a$. Restoring the original labels also gives just $B$.
Deleting either entire reference layer leaves rank $p+B$,
witnessed by the other layer. Thus the gain cannot be
explained by a rank drop on removing one reference set.
The example compares the order recoverable at the same cap
on the same exterior.

There is a further sharp distinction between the rows in (4).
With only $N_F$ contacts, the selection using the reference
layer and leaves can be filled on the paths **if** the chosen
interiors avoid the new rows. In this version choose the
interior next to the unused lift on each path. Then every
first-copy site is available, giving $p+2B>c$ since $B>a$.
The within-layer contacts are essential for this test.

### Separation at a prescribed Ramsey jump

Let $a$ grow. Write $c_0=p+B+a$ for the component cap above.
For a sufficiently large ambient cap $C$ put
$$
       g=\lfloor B/2\rfloor,\qquad
       u=M(C)-M(C-1)+g.
$$
Adjoin a disjoint $K_{u-1,u}$ and triangle-free Ramsey
padding of cap $C-c_0-u$. Open one seed on the larger shore
and its neighbours, leaving $u-1$ isolates. The remaining
weighted cap is $C-1$. Opening the component labels as well
costs $k=u+B$ in total. At output cap $C-1$ the disjoint
triangle-free addition still has at most $B$ vertices, so the
loss exceeds the one-rank jump by $g$. The two copies give
loss $u-B$, strictly below that jump. The comparison allows
neither competitor to change the prescribed exterior or depth.

One can choose $C$ for each $a$ so that the input approaches
Ramsey order in ratio from below. Indeed on $[N,2N]$ the mean
one-rank jump is $O(N/\log N)$ by telescoping and
[Ramsey growth](RankLoss.md). Choose $N$ with $c_0=o(N)$
and an integer $v=o(N)$ at least $c_0+g$ plus four times
that mean. The mean $v$-rank jump is $O(vN/\log N)$.
Choose $C$ meeting four times both means. Then $c_0+u\le v$
and the padding alone has order $(1-o(1))M(C)$. Strictness
follows since the labelled component has $9B$ vertices,
less than $M(c_0)$ for large $a$, and both other components
are triangle-free. This does not exclude cheaper openings or
other reductions at greater depth.

[Checks](centre_returns.py) exercise the rows, the empty-ticket
charge, (5), and both layers of the construction. The universal
obligation is still to dominate the independent terms in (6)
or use a different opening. These are paper proofs.
