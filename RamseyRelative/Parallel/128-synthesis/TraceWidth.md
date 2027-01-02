# Pricing shared bare neighbours by the width of actual traces

A bare neighbour can belong to arbitrarily many centre rows.
In the two-copy construction below, when every centre owns
some bare point, the exact test is to choose **one partial order** on the centres. On
each surviving trace of deficit $d$, the represented centres
must have width at most $d+1$. The order is fixed, but the
chains witnessing the bound may depend on the trace.

Ignoring which centres coexist gives exactly the chromatic
number of the overlap graph as the worst-case multiplicity.
The gap is unbounded. Section 5 gains $r-1$ vertices with a
single hub even when all $r$ centres share a bare point and
every centre individually occurs with the hub in a maximum.

## 1. Physical opening

Use [OrderedSplits §§1–2](OrderedSplits.md). In a four-clique-free
graph $G$ of safe cap $C$, open the independent set $D+h$ of
$r$ centres and a hub. Delete also $Y$, leaving exterior $W$.
Safety excludes bare edges and triangles. Write $X=N(h)$, $B$
for the original bare neighbours of $h$, and $R_i=N(i)\cap W$.
Use the hub partition $X=H\sqcup U\sqcup V$ with $H,U$
independent, $B\subseteq U$, and every link edge meeting $U$
or inside $V$. Assume

* $R_i\cap X\subseteq H\cup B$ and no surviving point of
  $X-H$ has a neighbour in any $R_i$,
* distinct rows intersect only in $B$.

Use the induced exterior. The two copies $i_0,i_1$ see $R_i-B$
and respectively the surviving $U-B$ and $V$. Each $b\in B-Y$
must see both copies of every owner $i\in O_b=\{i:b\in R_i\}$,
and at least one copy of every other centre. Its copy neighbours
must be independent. The only allowed copy edges are $i_0j_1$
for distinct $i,j$. Write $F$ for the graph on $D$ making each
$O_b$ a clique.

Cross edges are bare. Indeed the two rows share no exterior
point off $B$, and independence at $b$ handles the rest.
All contacts to $B$ are bare by the first hypothesis and
isolation in the hub link. The same holds for contacts to
$U-B$. The two row parts outside $B$ are anticomplete.
Consequently all triangles are exterior triangles, lifts
of surviving centre triangles, or triangles from $V$ at
copies one. There is no four-clique and no originally bare
exterior edge gains support. In particular **the exterior
safety test with all output tips present is fixed** across
all choices of copy edges and contacts to $B$.

## 2. Why partial orders suffice

Draw an arc $i\to j$ for a copy edge $i_0j_1$. A directed
path of positive length cannot start and finish in $O_b$,
even at the same owner. Indeed its first zero copy sees $b$,
so the next one copy cannot, forcing the next zero copy to
see $b$. Continue to the final owner, a contradiction.

Contract strongly connected components and take the reachability
order. No owner of any $b$ belongs to a nonsingleton component.
Within each component order its members arbitrarily, keeping
all comparisons between components. This gives a strict partial
order $<$ in which all $O_b$ are antichains and every old arc
has comparable ends. Call such an order admissible when all
$O_b$ are antichains.

Conversely, for any admissible order install $i_0j_1$ whenever
$i<j$. Give $b$ the zero copies at the upward closure of $O_b$
and the one copies outside its **strict** upward closure.
These sets cover the indices, double the owners and span no
cross edge. This also handles an empty owner set.

Indices selected twice in any independent selection of copies
form an antichain in this installation. Conversely, for any
antichain $A$, the same upward-closure prescription with $A$
in place of $O_b$ gives an independent selection doubling $A$
and representing every other centre once. It may be restricted
to any subset of centres containing $A$. For the original
arbitrary arc system, an antichain of the derived order still
admits **both** copies of all its members. Extending to
single copies can fail inside a directed cycle. Section 3 handles this issue explicitly.


## 3. The exact simultaneous test

Use any exterior set $T$ safe with the fixed output witnesses.
Test only sets missing $U$ and containing no whole edge of
$G[V]$. Define $I(T)$ as the centres for which $T$ misses
every isolate and contains no edge of $G[R_i-B]$. These
are exactly the centres available on either side when
testing the copy against $T$. Indeed $T$ already misses
$B$, so the variable contacts are irrelevant. Put
$$
            d(T)=C-|T|-|I(T)|-1.
$$
This is nonnegative: $T$ takes all of $I(T)$ and $h$ back
simultaneously in $G$. Bare centre neighbours off $B$ are
isolates, and any original triangle blocker at a centre
either uses $B$ or is a tested row edge.

If every centre belongs to some $O_b$, the installation
exists at cap $C$ **if and only if** one admissible order
satisfies
$$
               \operatorname{width}(I(T))\le 1+d(T)
                  \quad\text{for every tested }T.                \tag{1}
$$
Indeed the arc graph must be acyclic. An output selection
without a double returns all its represented centres, so
never exceeds the cap. A double forces the exterior to
pass the tests on $U,V$. At a tested $T$ the largest copy
selection in the order construction has size exactly
$|I(T)|+\operatorname{width}(I(T))$ by Section 2. The
original acyclic arc system allows at least that many, since
adding transitive edges only restricts selection, and $B$
is absent. This proves both directions.

**General form.** Partition the centres into blocks, allowing
nonsingleton blocks only among centres belonging to no $O_b$.
Put a partial order on the blocks, still making the owner
sets antichains. Replace the left side of (1) by the width
on blocks $Q$ satisfying $|Q\cap I(T)|=1$. This is again
necessary and sufficient, optimizing the partition as well.

For necessity take the strongly connected components. Complete
all arcs in both directions between distinct members of a
block, and all forward arcs between comparable blocks. This
only adds constraints on a tested $T$. For sufficiency install
these arcs. Assign each $b$ by upward closure at block level,
using a common side throughout every nonsingleton block.
No internal arc clashes with this assignment.

In the completed system a block contributing a double gives
up all its other available centres. Relative to taking one
copy per available centre, this earns $2-|Q\cap I(T)|$.
Doubled blocks form an antichain. Only the indicated singleton
intersections can give positive profit. A maximum antichain
of those blocks realizes all its profits by the same upward
closure construction, taking all available centres on the
designated side in each undoubled block. This proves the
formula even for empty intersections.

## 4. The price in a first failure

In the absence of exterior restrictions, the minimum possible
maximum number of simultaneous doubles is $\chi(F)$. Indeed
the block order has width at least $\chi(F)$ by the chain
partition theorem: each chain gives one independent colour
class after expanding blocks. One may double one centre of
each block of an antichain if no singles are required.
Conversely order each colour class as its own chain, leaving
different chains incomparable. Thus this worst-case price
is sharp within the stated copy rules.

At the hub of [TopComponents](TopComponents.md) use its
prescribed split. If $|Y|\le r-1$, every admissible block
order must admit **one** tested $T$ with an antichain of at
least $d(T)+2$ blocks meeting $I(T)$ exactly once each.
Otherwise the gain $r-1-|Y|$ contradicts maximum order or
the profile tie. For the tie, the only new contacts compared
with [OrderedSplits](OrderedSplits.md) are changes at bare
points or bare cross edges, which affect no triangle. The
transport rule needs disjointness between the two parts of
a row and well-defined roles at exterior vertices. Overlaps
between centres inside $B$ create only isolated contacts.
The same profile argument therefore applies.

One consequence is that for every proper colouring of $F$
some one trace meets at least $d(T)+2$ colours of available
centres. This follows by using the colour chains. It couples
the colouring cost to exact rank in the original graph since
$T\cup I(T)\cup\{h\}$ is originally safe of deficit $d(T)$.

### One simultaneous concentration along any ordering

Suppose every centre owns at least one surviving bare point.
Linearly order $B-Y$ however desired. For each centre use
the closed interval from its first owned point to its last.
Order the centres by strict separation of intervals, left
to right. This is admissible since users of a common point
have intersecting intervals. Consequently, at the price
$|Y|\le r-1$, some tested $T$ has at least $d(T)+2$ available
centres whose intervals contain **one common position**.
Indeed pairwise intersecting intervals all contain the largest
left endpoint among them. This applies to every ordering,
although the trace and position may change.

If each centre's owned set is consecutive in this order, the
position is an actual bare point $b$ owned by all those
centres. The same original safe set of deficit $d(T)$ contains
the hub and at least $d(T)+2$ neighbours of $b$. Without
consecutiveness, a position can be spanned without being owned.
The interval argument then gives only the stated crossing test.

## 5. All centres sharing a point

Let $r\ge2$. Take a triangle $h,a,c$ and a point $b$ joined
to $h$, all $r$ independent centres and a private leaf $t$.
Give each centre $i$ two private neighbours $x_i,y_i$.
Add an option $z_i$ adjacent to $x_i$. Arrange the options
as leaves of a full binary tree. For each internal node add
a switch edge whose two ends see respectively all options
under its two children. No other edges are added. Outside
the triangle every edge is bare.

The switch edges and options contribute at most $r-1$ plus
one if any option is taken. Indeed $j>0$ selected options
disable both ends of exactly $j-1$ switches by branching
in their spanned subtree. A single option attains the bonus.
With $k$ selected centres, the centres, their private pairs,
options and switches together contribute at most
$2r+(r-1)-\max(0,k-1)$. Each selected centre replaces two
private points by one, and with no centres any option costs
at least one private point. The remaining triangle and
pendant edge contribute at most three. Thus the cap is
$C=3r+2$, attained with $h,a,t$, all private points and one
end per switch. Each centre also occurs with $h$ in a maximum:
replace its private pair by itself and its option, choosing
switch ends accordingly.

Use $H=\{a\}, U=\{b,c\}, V=\varnothing$, with no deletion.
All centres own $b$, so the overlap graph is complete.
For any tested $T$, put $k=|I(T)|$. The preceding bound
on the original return gives $d(T)\ge k-1$. Thus even the
order with no comparisons satisfies (1), gaining $r-1$
with no copy edges. The old opening of $r+1$ points now
supports $2r$ points. This is a below-order separation of
the two prices, not a first failure. In particular, the
private neighbours supply substantial rank slack.

The [checks](trace_width.py) compare the block formula with
direct copy selection and verify the physical control. The
open problem is to force an order passing (1) on an affordable
opening, or to exploit the simultaneous antichain witnesses.
