# Turning forbidden cliques into extra hub copies

One physical forbidden clique can pay one extra site without
turning any of its edges bare. The two tests needed for payment
can be made by **different copies**. With $s$ such payments, a
chain of $s+1$ rows gains $s$ vertices before common deletions.
There is a family with a marked hub where this gain is linear
and the single enlarged row of [ExchangeCubes](ExchangeCubes.md)
cannot gain even one on the prescribed centres.

## 1. A simultaneous installation

Use a four-clique-free graph $G$ of safe cap $C$. Freeze its
forbidden sets, namely triangles and edges having no common
neighbour. Choose a hub $h$, delete $Y$ outside it and set
$W=V(G)-Y-\{h\}$. Keep the induced exterior on $W$.

Use rows $R_v\subseteq W$, each safe in $G$. A selection passes
a row if it misses the isolates of $G[R_v]$ and contains no
edge of that induced graph. Require each passing originally
safe exterior selection to admit $h$ in $G$. It suffices to
include $N(h)\cap W$ and keep its originally bare neighbours
of $h$ isolated in the row.

A coordinate $i$ has a nonempty set of candidates $A_i$ in
$W-N(h)$. These sets are disjoint, with independent union.
Give each row a bit at each coordinate. Require that for any
two rows differing at $i$, every originally safe exterior $T$
passing both can insert at least one **absent** member of $A_i$.
The member can depend on $T$. Section 2 supplies local tests.

For a nonempty set $J$ of rows let $d(J)$ count the coordinates
on which they are not constant. If
$$
                 |J|\le 1+d(J)                                   \tag{1}
$$
for every such $J$, replacing $h$ by one site per row, all
mutually nonadjacent, has cap at most $C$. In particular with
$s$ coordinates take the $s+1$ words
$$
                     1^j0^{s-j},\qquad 0\le j\le s.
$$
Only these rows need exist. The difference of the largest and
smallest selected indices is at least their count minus one.

**Proof.** Each site sees just its row. No site creates a
four-clique or supports a bare edge of $G$, by row safety.
An output safe set has originally safe exterior part $T$,
passing all its selected rows. In particular an isolated row
point makes a bare contact to that site. These implications
hold if support lost on opening is restored by a different site.
With no sites use original safety. Otherwise return $h$ and
one missing candidate at each varying coordinate. They are
distinct and independent, so no forbidden clique can use two
returns. This gives $|T|+1+d(J)\le C$ and proves the claim.

The net gain is $s-|Y|$. Thus **at maximum order $s\le |Y|$**.
One can start in the actual graph of [TopComponents](TopComponents.md)
without changing its extremal choices. If starting in a graph
with slack $k$ to maximum order at its cap, the price becomes
$s\le k+|Y|$. No conditional deficit is assumed.

## 2. Paying a coordinate from a conflict

A blocker at $u$ is an originally bare neighbour singleton
or the opposite pair of a triangle at $u$, restricted to
blockers wholly in $W$. A row tests a blocker if it contains
one of its points as an isolate or contains the whole opposite
edge. A point pinned by a row is an isolate of that row.

Take an actual forbidden clique $F_i$ in the exterior and one
distinct candidate $u_x$ per $x\in F_i$, with $u_x$ adjacent
to $x$. For each pair of rows differing at this coordinate
require jointly that

* each $u_x$ is pinned by at least one row,
* every blocker at $u_x$ missing $x$ is tested by at least one row.

Then $T$ omits all candidates and misses some $x\in F_i$.
For that $x$ it contains no blocker at $u_x$. This gives the
required insertion. A bare edge can fund two alternatives
and a triangle three. The argument never treats the two ends
of a supported edge as incompatible on their own.

One can also use a bare edge $xy$ of the packing in
[CommonCutPacking](CommonCutPacking.md) directly, with its
assigned owners as candidates. For a triangle the third point
also needs an appropriate candidate under this rule. Alternatively
one may test every simultaneous choice of one untested blocker
per candidate and require its union to contain some original
forbidden clique. This follows by the same argument and allows
different cliques for different choices.

**The remaining compatibility problem.** The packing guarantees
many records, not these pins. Select distinct owners across used
records and find the chain rows in the *same* remainder. For
example with full hub neighbourhoods a required pin adjacent
to a retained hub neighbour cannot be isolated. Conflicts
between pins needed at different coordinates can also obstruct
a row. Interior disjointness alone controls neither condition.
The construction converts the records conditional on those tests.

### A two-candidate consequence with no menu assumption

At maximum order put $X=N(h)$ and let $D$ be the vertices
at distance at least three from $h$. Take nonadjacent
$i,j\in D$ with no common neighbour in $D$. There must be
one original blocker at each of $i,j$, each meeting the
distance-two layer, whose union is safe. In fact both occur
in **one maximum through $h$ avoiding $i,j$**.

Use the two rows
$$
 X\cup\{i\}\cup(N(j)\cap D),\qquad
 X\cup\{j\}\cup(N(i)\cap D).
$$
The three pieces in each row are pairwise anticomplete, and
the neighbourhood pieces are safe. Each row enforces $h$.
Replacing $h$ by these two sites gains one point, so an excess
exists. Both sites must occur since a single selected site
can be replaced by $h$. The exterior part therefore has size
$C-1$ and returns $h$ to make the claimed maximum. It omits
both pinned candidates. Maximality blocks each, and $h$ itself
cannot participate in either blocker. Every blocker entirely
in $D$ was tested by the opposite row, so the two blockers
have the required form.

In particular if each candidate has a unique distance-two
neighbour, these neighbours cannot form a bare edge. With
unmarked candidates they belong to the very same maximum
and are the two required singleton blockers. This test permits
arbitrary edges **between** the two far neighbourhoods, which
can obstruct their use in one enlarged row.

## 3. Linear gain when a single enlarged row stalls

For $s\ge1$ take $2s$ pentagons
$x_i,a_i,u_i,v_i,d_i,x_i$, grouped in pairs $i,j$.
Within each pair add both $a_i a_j$ and $d_i d_j$.
Give each of the $6s$ points of types $a,u,v$ a separate
new neighbour $b$. Add $t=6s+1$ mutually nonadjacent vertices
seeing precisely all the $b$ points so far. Choose one of these
vertices as $h$ and attach a private triangle $h,p,q$.
No other edges occur. The only triangle is the attached one.

The safe rank is $C=t+4s+1$. The pentagons contribute at most
$4s$. With at least one of the $t$ vertices present all $b$
points are absent, and choosing both $p,q$ requires omitting
$h$. With none present $6s+2=t+1$ additional points suffice
as an upper bound. To attain $C$, use all $t$ vertices and
$p$. In every pair take $\{a_i,v_i\}$ and $\{u_j,d_j\}$,
or the reverse orientation.

Use the $s$ bare edges $a_i a_j$ as records, with candidates
$x_i,x_j$. For each bit put $\{x_i,d_j\}$ or $\{x_j,d_i\}$
on the row, in addition to $N(h)$. These extra points over
all pairs form an independent set anticomplete to $N(h)$.
Opposite bits pin both candidates and both $d$ points. The
only outstanding blockers are $a_i,a_j$, which cannot coexist.
Section 1 gains $s$ vertices with no deletion. The output
still attains $C$ by omitting
all sites and taking the other $t-1$ vertices, both $p,q$
and the displayed pentagon choices if $pq$ retains support.
It does retain support from every site.

For comparison, allow all centres $x_i$ to be excluded for
free in the maximum test, and allow **any one** safe enlarged
row containing $N(h)$, preserving the isolation of all $b$.
There is always a maximum through $h$ avoiding all centres
and passing the row. Indeed no $a,u,v$ point can be on the
row by the $b$ pins. At most one of $d_i,d_j$ can be there
since their edge is bare. Orient each displayed pair to put
the chosen $d$ outside the row. The other old vertices seeing
all $b$ are also excluded from the row by isolation. The
maximum uses $p$ but not $q$, as permitted. Thus even with
free centre exclusions the one-row witness test survives.
The construction splits the other vetoes between different
rows and collects the gain only on varying coordinates.

These controls have no first-failure order claim. The graph
has $22s+3$ vertices and $C=10s+2$, so disjoint pentagons
and edges already give greater triangle-free order at this
cap. [Checks](hub_codes.py) recompute support and optimize
the exterior for each selected word set on small controls.
This is a paper reduction, not a universal comparison.
