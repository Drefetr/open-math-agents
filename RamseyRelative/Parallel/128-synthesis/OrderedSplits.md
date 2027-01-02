# An individual exemption at every bare hub neighbour

The full tree in [TopComponents](TopComponents.md) could
use a two-step root path even when the common point was the
only contact of any centre there. Such paths can now be
forbidden **all at once** on bare hub edges. Even at a
multiply used bare point, choose one incident centre freely
and forbid that route. All path interiors remain disjoint.

The construction allows the split to retain arbitrarily many
physical common neighbours. The copies have to be ordered.
The contact pattern at a shared point switches sides exactly
at its owner.

## 1. Statement

Use the one extremizer and hub $h$ of
[TopComponents §§1–2](TopComponents.md) at maximum safe order
$L(C)>M(C)$. Safety in a four-clique-free graph forbids triangles
and bare edges. Recall $X=N(h)$ and the split $X=H\sqcup U\sqcup V$.
Put $B$ equal to the bare neighbours of $h$, precisely the
isolates of the link, all in $U$. The sets $H,U$ are independent,
every link edge meets $U$ or lies inside $V$, and the components
on $V$ are below the highest link type. The split is constant
on equal nonisolated open neighbourhoods in the link. In
particular $H$ may include any one prescribed marked neighbour
by the core construction in that paper.

Take **any** independent extension $P+h$. At each $b\in B$
exempt at most one centre $i$ adjacent to $b$. There is a
spanning tree with internally disjoint paths outside the labels
using only the following routes.

* Centre to centre: two steps through a point outside $X-H$.
* Hub to centre: two steps through a point of $X-H$, except
  that $h,b,i$ cannot be used for the centre exempted at $b$.
* Hub to centre: three steps $h,x,y,i$ with $x\in X-H$ and
  $y$ outside $X-H$.

The change in the middle-point domain matters. A point of $H$
can serve as a centre contact, but never as the first step
out of the hub. A point of $B$ is spent at most once, including
when used on a three-step path.

## 2. A split with surviving overlaps

Open a nonempty set of centres $D$ as well as $h$, and delete
$Y$ outside the labels. Write $W$ for the exterior survivors
and $R_i=N_G(i)\cap W$. Test these three conditions:

1. The $R_i$ are pairwise disjoint.
2. $R_i\cap X\subseteq H\cup B$ for all $i$.
3. No point of $(X-H)-Y$ has a neighbour in any $R_i$.

Then
$$
                            |Y|\ge |D|.                           \tag{1}
$$
A shared point in $B$ may have been marked at the centre in
the original graph. The third test ensures that no incident
link edge there survives in the centre row.

**Construction.** Order $D$ arbitrarily. Keep the induced
exterior. Give each $i$ two copies $i_0,i_1$, both seeing $R_i$.
Let all copies zero see $(U-B)-Y$ and all copies one see $V-Y$.
Install just the cross edges $i_0j_1$ with $i<j$.

Each surviving $b\in B$ outside all rows sees all zero copies.
If $b\in R_i$, let it see
$$
             \{j_1:j\le i\}\ \cup\ \{j_0:j\ge i\}.               \tag{2}
$$
This includes both copies of $i$ as required. It is independent
in the ordered copy graph: an edge inside it would require
$i\le j<k\le i$. It also meets every pair of copies.

**Safety.** Opposite ends of a cross edge have disjoint
neighbourhoods in the exterior. Outside $B$ this follows from
the first two tests, and on $B$ from (2). Thus cross edges stay
bare. All copy contacts to $B$ are bare by the third test and
isolation in the hub link. The same holds on $U-B$ by the third
test and independence of $U$. In each copy row the ordinary
centre part and the extra part outside $B$ are anticomplete.
All triangles are old exterior triangles, lifts of surviving
centre triangles, or copies of hub triangles on $V-Y$. In
particular no four-clique is created and no originally bare
exterior edge gains a tip.

Every selected copy in a safe set certifies its own centre's
return to the selected exterior by the original bare contacts
and triangles. At most one centre occurs twice because the
earlier zero and later one would conflict. When one does,
the exterior misses all of $U$, including $B$ by (2), and
takes no edge in $V$. Thus the hub returns too. All returns
coexist by independence. The order gain is $|D|-1-|Y|$.

**Order tie.** For clarity, the objective of TopComponents
first minimizes the largest link component type at maximum
order, then the number of distinct nonempty top profiles,
then their class sizes sorted smallest first. A profile keeps
the actual edges in whole components of highest type. The
hub lies in a smallest class.

The profile transport proof there still applies. At a point
in $B$ all new copy contacts are isolated in its link, so
any ambiguity between the hub and centre roles affects no
profile edge. At points outside $B$ every copy triangle
has exactly the old source specified in that proof. In
particular a point of $H$ sees copies only in their centre
role. Thus the same formula lifts surviving profile edges
through centres and restores profile edges through $h$ only
within $V$ at copies one. The equal-neighbourhood condition
on the split is unchanged. No higher type occurs, no class
splits and empty profiles stay empty.

If $i$ had the hub profile, both endpoints of any surviving
edge of this profile would be common neighbours in $H\cup B$,
an independent set. So the copies would have empty profiles.
At an order tie no class can disappear or merge, so no such
$i$ occurs. The smallest hub class therefore shrinks, which
rules out the tie and proves (1).


## 3. Routing and a physical cut inequality

Use the subpartition formula of [RootedPaths §2](RootedPaths.md)
with first-step set $A=X-H$. Each physical point $y$ outside
$A$ seeing centres has lists $S_y=N(y)\cap P$ and $N(y)\cap A$.
For $x\in A$ add one formal resource with singleton lists
$\{i\},\{x\}$ for each **nonexempt** two-step route to $i$.

In a subpartition into $d$ nonroot blocks choose $Z\subseteq A$.
Pay a physical resource touching a block if it also sees a
centre outside that block or has a first step outside $Z$.
Delete $Z$, the paying physical points, and the steps of
paying formal resources. Choose one centre per block.
Surviving contacts outside $A$ cannot be shared between these
centres by physical payment. Inside $A$ only exempt contacts
survive, hence only points of $B$ and at most one owner per
point. A surviving edge between $A$ and a centre row would
have to end outside $A$ in that row, since surviving row
points inside $A$ are isolates of the hub link. Its outer
endpoint would have paid. This gives all three tests in
Section 2. Thus $d$ is at most the number of payments plus
$|Z|$, as required by the formula.

In fact one can count distinct first steps and optimize the
exemptions **after seeing the cut**. Let $S$ be the union
of the nonroot blocks and $q$ the physical payment count.
For every subpartition and $Z$ as above,
$$
 d\le |Z|+q+
 |\{x\in A-(Z\cup B):N(x)\cap S\ne\varnothing\}|+
 |\{b\in B-Z: |N(b)\cap S|\ge2\}|.                            \tag{3}
$$
Exempt the unique user in $S$ wherever possible and delete
a paying formal step just once. The proof above gives (3)
without a choice of compatible trees across cuts.

## 4. A fan even at distance two

Suppose the centre neighbourhoods are pairwise disjoint and
all their hub overlaps lie in $H\cup B$. Exempt each bare
overlap at its unique user. Then **every** centre needs a
three-step path, simultaneously with distinct interiors.
Indeed there is neither a centre-centre option nor an allowed
two-step hub option. If all hub overlaps are bare, the middle
point just before a centre lies outside $X$. For each subset
of centres the number of distinct available first steps outside
$H$ must be at least the subset size, however large the bare
overlaps were.

To see the distinction, give the hub and $r$ independent
centres separate pentagon links. For each centre add $l\ge1$
points seeing exactly it and the hub. The former tree test
has a two-step star for every choice of forbidden marked
steps. There are no three-step paths to centres. The ordered
split gains $r-1$ with no deletion for arbitrary $l$. At
$r=1$ it gives class descent if the objective hypotheses hold.
The examples are below maximum order. They demonstrate a
separation of the two routing tests, not of all earlier repairs.

The [checks](ordered_splits.py) test the physical contacts,
the decoder on forbidden cliques and the forest formula with
individual exemptions. The remaining two-step options include
multiply used bare steps, unexcluded marked steps and shared
exterior points. The result does not exclude all three in a
first failure.
