# Spending a shared deletion on both routing and recovery

Fix the **same** graph and eligible independent labels $h,P$ as in
[OrderedVetoes](OrderedVetoes.md). The graph has maximum order $L(C)$
at safe cap $C$, with the cumulative link objectives there. Safety
excludes triangles and edges without a tip. The split $H,U,V$ is
chosen in the original hub link, before any deletions.

## A joint price

Delete $Y$ outside the labels, $k=|Y|$, and put $B=G-Y$.
For $A\subseteq B$ write
$$
 f_B(A)=C-\max\{|T|:T\text{ intrinsically safe in }B,\ T\cap A=\varnothing\}.
$$
Use any triangle-free template $J$ of order $q$, assigning each
position $v$ an independent row $I_v$ of $B$ outside the labels.
Rows can repeat. Require for every nonempty independent $D$ of $J$
$$
                  f_B\left(\bigcup_{v\in D} I_v\right)\ge |D|.
                                                               \tag{1}
$$
In particular individual prices at least $\alpha(J)$ suffice.
**Allow adjacent rows to intersect.** Put
$$
             Z=\bigcup_{uv\in E(J)}(I_u\cap I_v),\qquad z=|Z|.
$$
Let $p$ be the maximum number of edges of a forest on $h,P$
routed in $B-Z$ with allowed starts
$$
 ((N_G(h)-H)\cap V(B))\cup\{\text{isolates of the hub link in }B\}. \tag{4}
$$
Use three steps from the hub and two between centres, once
per role as in OrderedVetoes §4. Then
$$
                  \boxed{q+|P|-p\le k+z.}                       \tag{2}
$$
Thus the excess deletion cost after template recovery must still
pay the **entire** shortage of the rooted tree. In particular at
$q=k+z$ a spanning tree must survive avoiding all collision points.
A single row of price $a$ gives $p\ge |P|-k+a$ by $a$ independent
copies. This works even for complete concentration on one row.

More locally, let $Q\subseteq P$ be nonempty and $A$ outside
the labels in $B$ break all allowed hub paths to $Q$ and all
two-step connections between distinct members of $Q$. Then
$$
                        q+|Q|\le k+|A\cup Z|.                    \tag{3}
$$
Here the rows need only avoid $h,Q$. In particular the collision
cost remaining after a specified cut is exactly $|Z-A|$ for
this construction. A vertex reused on arbitrarily many template
edges and arbitrarily many routes costs one deletion.

## Proof including equality

First $q\le k+z$ by installing the template on $B-Z$ with the
trimmed rows. All new edges are bare. For any selected independent
positions the old selection is safe in $B$ and misses their
**original** rows, since removed points cannot occur. This is
the test of [OverlapPlacement §3](OverlapPlacement.md).

For (3) delete $Y\cup A\cup Z$ and run the ordered construction
on $h,Q$. Install the same template on the remaining exterior,
with no contacts to the ordered sites. Its contacts and edges
are again bare. Return the ordered sites first, one centre per
represented index and the hub for a double. These returns are
intrinsically safe in **$B$**. Indeed every exterior row edge
acquiring a site tip already has a tip in $B$, either its own
centre or the hub. A bare centre contact of $B$ stays bare on
both copies if present, since any row edge there would already
supply a tip in $B$. For the hub, move all isolates of its link in $B$
into $U$ before the cut. This is why (4) includes newly bare
neighbours even in $H$. Such points have no edges to the
remaining link, and the cut blocks all their edges to surviving
centre rows. They introduce only isolated contacts, so the
profile transport is unchanged. Every bare hub neighbour in
$B$ is now excluded on a double. Surviving hub triangles are
still tested. This proves intrinsic safety.

If the test in (1) uses safety frozen in $G$ on the vertices of $B$, no
adjustment of starts is needed. Further deletions $A,Z$ never
require another adjustment, since (1) is measured before them.

The returned selection misses the full union in (1), since
no returned label belongs to a row. Thus the cap holds, and
the order change is $q+|Q|-1-k-|A\cup Z|$. Equality in order
is impossible by OrderedVetoes §3. Moving link isolates of $B$
only changes isolated contacts and the template adds no triangles.
The lost hub profile and all higher profile comparisons are
therefore exactly as in that proof. This proves (3).

Apply the [subpartition formula](RootedPaths.md) in $B-Z$.
For a test with $b>0$ blocks delete its first-step cut and its
paying resources, at most the test cost in physical points.
One centre per block now satisfies (3), so the test shortage
is at most $k+z-q$. The empty test is covered by $q\le k+z$.
Maximizing proves (2).

## Concentration after paying for the cut

Fix $A,Q$ as in (3) and set $l=k+|A|-|Q|\ge0$.
Take $a$ least with $M(a)\ge l+1$, where $M$ is the triangle-free
Ramsey order function, and take $l+1$ template positions from
an extremizer. For any distribution on independent rows outside
$h,Q$ of price at least $a$, some positive-weight row must meet
rows of total weight at least $1/a$ **outside $A$** (counting
itself if it survives). Otherwise greedily assign positions,
excluding the rows meeting earlier neighbours outside $A$.
Each position has at most $a$ neighbours. This gives $Z\subseteq A$,
contradicting (3). In particular a price greater than $l$ is
impossible even for one row. The inverse Ramsey threshold here
uses the residual bill $l$, and the concentration cannot be
explained by the points already used to break the routes.

For a general smaller-cap remainder of order $M(c)-k$ at $c<C$,
the same construction works without any profile choices, using
any valid original split, (4), and prices relative to $c$.
Add **one** to the right sides of (2),(3), since equality of
order is now allowed. In the forest argument the empty test
still uses $q\le k+z$. There is no transfer of extremal tie
breaking to a smaller graph.

## One physical bill, two unbounded contributions

Take a wheel with pentagonal rim numbered cyclically from zero
and hub $h$. Give $r\ge3$ independent centres just one common
neighbour $z$, also joined to rim point 1. Take two separate
stars each with $a+1$ leaves, $a\ge1$. Add no other edges.
Use $H=\{0\}$ on the rim. The cap is $5+r+2(a+1)$ by taking
the rim, centres and leaves. The wheel contributes at most
five, and $z$ excludes the centres.

Use the leaves of each star together with $z$ as a row.
Each price is exactly $a$, since avoiding the leaves replaces
them by at most one star centre. Put the two rows on opposite
shores of $K_{a,a}$. The collision set is exactly $\{z\}$,
also a cut clearing all the centre overlaps and all allowed
hub paths. With no preliminary deletion the template alone
gains $2a-1$, the ordered operation alone gains $r-2$, and
together they gain $2a+r-2$. This exceeds their sum by one.
These are gains for the specified operations on a below-order
control, with no optimality assertion.

In fact the ordered operation also drops the cap by two on
this control. On the rim only edge 23 keeps a tip. At most
three rim points can coexist, and with a doubled centre
points 1 and 4 are excluded and 23 is forbidden together.
Thus the rim and sites contribute at most $r+3$, attained
by all first copies and rim points 0,2,3. The template and
stars together still contribute exactly $2(a+1)$.

The [checks](joint_cut_credit.py) verify these orders and
caps and the need to account for newly isolated starts.
The open issue is forcing a cut leaving sufficiently little
row overlap outside it in an actual extremizer.
