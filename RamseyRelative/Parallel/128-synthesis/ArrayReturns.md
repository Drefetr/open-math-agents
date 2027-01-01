# Returning an ordered array without a common quotient

The array at the end of [RepeatedContacts](RepeatedContacts.md) can be
repaired in full. More generally a common quotient may fail at every
large sublist and still allow simultaneous recovery. The new test keeps
only those parts of each merged neighbourhood needed to cover its actual
link edges. A failure costs odd walks with a common deletion price.

There is a separate test on the actual cap. In the one-directional case
an excess forces paths of activated triangles in **one** safe selection.
An unbounded family fails the odd-walk test but passes the cap test.

## 1. One row

Let $H$ be four-clique-free of safe rank at most $C$ and order
$L(C)-k$, for example the surviving conflict graph of RepeatedContacts.
Safety excludes bare edges and triangles. For an eligible pair $x,y$
the ends are nonadjacent with disjoint neighbourhoods. On
$U=N(x)\cup N(y)$ put
$$
       R=H[U],\qquad L=H[N(x)]\cup H[N(y)].
$$
Thus $L$ contains the edges actually forming triangles with an owner.
$R$ may also have edges across the neighbourhoods. Eligibility says $R$
is triangle-free, contains no original bare edge and has every bare
neighbour of either owner isolated.

For a site requesting either owner, keep a row $U-O$, omitting $O$.
Keep all bare neighbours. Each edge of $L$ must either remain or have
a kept end isolated in the kept row. These are the single-owner rules
of [SpineRefunds](SpineRefunds.md). Prescribe omissions $B$ containing
no bare neighbours. Let $D$ be the least set containing $B$ closed under
$$
           a\in D,\quad ab\in L,\quad bc\in R
                       \quad\Longrightarrow\quad c\in D .            \tag{1}
$$
Then a row satisfying these rules exists exactly when $D$ is independent
in $L$. Indeed omitting $a$ forces $b$ to stay isolated, forcing every
such $c$ out. Conversely omit exactly $D$. It contains no bare neighbour
because they are isolated in $R$, and the closure gives every required
isolation.

Equivalently the obstruction is an odd walk between two prescribed
omissions, possibly equal, with edges alternately in $L,R$, starting and
ending in $L$. Two even walks from the roots ending on one $L$ edge give
the obstruction and conversely. This uses no assumption that every edge
of $R$ is an owner constraint.

## 2. Simultaneous formula

Take disjoint eligible pairs indexed by $I$, with endpoints $P$.
For each pair use a row as above, with omissions $O_i$. Require

* the kept row of $i$ contains at most one endpoint of any other pair,
* for every triangle with endpoints $a,b$ at different pairs $i,j$ and
  third point outside $P$, at least one of $b\in O_i$, $a\in O_j$ holds.

Assume $P$ is originally safe. Add the pair edges and an independent
site for each pair on its kept row. Every new pair edge is bare by
the first condition and disjoint neighbourhoods. No four-clique occurs
and no original bare edge gains a tip by eligibility.

Replace every selected site by **any missing end** of its pair.
A conflict with one new point is blocked by the single-row rules.
For two new points $a,b$ of a triangle $abw$, suppose $b\in O_i$.
Then $bw$ is an $L_i$ edge, so $w$ was kept isolated on row $i$.
The selected site excludes $w$. Three new points are safe by hypothesis.
This proves a gain of $|I|$ sites at the same cap. The simultaneous
requirements are a 2-SAT system, with closure implications, negative
clauses for the $L_i$ edges, units keeping bare neighbours and positive
clauses for the two bullets. Necessity is only for this prescribed rule.

### A common price including root choices

Suppose $H[P]$ is bipartite with shores $X=\{x_i\},Y=\{y_i\}$, one
end per shore, and all its edges are marked. For direction $Y$ prescribe
omission at $i$ of all its row points in $Y$. This suffices for both
bullets. The other direction works separately.

For each odd walk in Section 1 with these roots make a record containing

* the index of the row and the indices of both roots,
* every point of the walk outside $P$.

Count indices and vertices as distinct types of resources. Write
$\tau_Y$ for the transversal number of these records. Then
$$
                    \boxed{|I|-\tau_Y\le k,\qquad |I|-\tau_X\le k.}  \tag{2}
$$
Indeed use a minimum cover. Deactivate its indices, keeping their old
vertices, and delete its exterior points $Z$. On remaining rows keep
only the requirements for surviving original conflicts. Use $R_i-Z$
and $L_i-Z$, and prescribe only roots from active indices. The odd walks
are gone. Deactivate no other positions. Install on the induced graph
$H-Z$. Originally marked row edges which lost their last tip can receive
a new one because the decoder returns to $H$. Original bare contacts
stay bare. The preceding proof applies, since the triangles between
active pairs still use the corresponding $L_i$ edges. The gain over
$H$ is $|I|-\tau_Y$. This proves (2) by maximum order.

Every record has an exterior point by bipartiteness on $P$.
Consequently even a transversal using only exterior points costs
at least $|I|-k$. With no further vertex deletion the index records
have size at most three. A maximal family disjoint on indices therefore
has at least $(|I|-k)/3$ members, with no claim of disjoint exterior parts.

### Application to every ordered array

Suppose every $x_i y_j$ for $i<j$ is present, with at least three
indices. Reverse contacts may also occur. The two shores are independent
by eligibility. Forward edges are marked as in RepeatedContacts.
For indices $i,j>1$ even an optional reverse edge $x_i y_j$ is
marked. Indeed $y_j$ sees $x_1$ inside $R_i$, so cannot be a bare
neighbour of $x_i$. Symmetrically all contacts between indices short
of the last are marked. We will use (2) only on such sublists.

For direction $Y$ deactivate the first index. For each other $i$ all
its remaining roots $y_j$ have the common neighbour $x_1$ in $R_i$,
since $x_1y_i$ and $x_1y_j$ are present. If the component containing
$x_1$ is bipartite, no required odd walk exists, even with all other
roots present. Thus **at most $k$ of these components can be bipartite**,
one component counted per index. Otherwise use just the good indices.
Dually use $y_{\rm last}$ and direction $X$. For interior indices the
two anchors lie in the same component because they are adjacent.
All other components can have arbitrary odd cycles. In particular if
the combined neighbourhood of every pair in a matching is bipartite,
its size is below the multicolour Ramsey number with targets
$k+1,4,4,k+3,k+3$. Apply the ordered extraction of RepeatedContacts
with list length $k+3$. This bound has no dependence on the cap.

In the private-tip array of RepeatedContacts the entire $R_i$ is
bipartite. Its earlier $x$ and later $y$ points form a complete
bipartite graph and the incident tips attach as leaves. All roots in
direction $Y$ can be omitted together even at the first index, where
they have separate leaf components. Thus the construction gains one
vertex **per index**, despite the four-cliques in the joint quotient.
No order claim about that control as a first failure is needed.

## 3. What an actual excess must activate

Consider the strictly forward case, with no reverse edges. Use **full**
rows and add all pair edges and sites as before. The diagonals stay bare
since no row sees both ends of another pair. The output is four-clique-free
and preserves old bare edges. Take a safe output selection of size
$C+q$ with $q>0$. Let $J$ index its selected sites, $T$ its old points,
and $e$ count pairs in $J$ with neither end in $T$.

On the two shores of the pairs of $J$ draw $x_i y_j$ just when a tip
of that edge belongs to $T$. The maximum matching size $\nu$ satisfies
$$
                              \nu\ge e+q.                            \tag{3}
$$
Indeed each endpoint occurring in $T$ is isolated in this graph. An
incident edge would put both that endpoint and the tip in the selected
opposite site's row, a triangle. Remove from $T$ all $|J|-e$ old ends
of those pairs. One can now add an independent set of $2|J|-\nu$ ends
by the bipartite matching theorem. Single-point conflicts with the
remaining old points are excluded by the full rows. Two-point conflicts
are exactly the activated edges, and the two shores together are safe.
The resulting original selection has size $C+q+e-\nu$, proving (3).

Orient a maximum matching from index $i$ to $j$ for edge $x_i y_j$.
It is a union of increasing paths since indegree and outdegree are at
most one. An internal index must be empty, and at least $q$ paths have
both ends nonempty. Indeed a path of length $l$ uses at least $l-1$
empty indices, at least $l$ if either end is empty. Such a nonempty-ended
path starts with $y_i$ selected and ends with $x_j$ selected. All their
witnesses coexist in $T$ and are distinct by the disjoint-tip property
of RepeatedContacts. A directed path alone does not establish excess.

### Dense activation by near-maxima

Suppose $k\ge1$. Call a forward cell live if one original safe set
$T$ of size at least $C-k$ contains a tip of $x_i y_j$, misses both
$x_i,y_j$, and admits **either** individually. Then among any $p$
positions of the strictly forward array at least
$$
                         \frac p2\left(\frac p k-1\right)
$$
distinct cells are live. In particular the tips can be chosen distinct
for all these cells, though the near-maxima need not be the same.

Indeed install sites and diagonals only on any $k+1$ positions.
Maximum order forces an excess, which we may take of size $C+1$.
Its old part has size at least $C-k$. By (3) at least one edge is
activated. Its endpoints are absent by isolation of present endpoints
and either is individually admissible by its selected site. Thus the
undirected live graph has independence number at most $k$, proving
the bound by the average-degree inequality. At $k=1$ every cell
therefore has two actual maxima on a common $(C-1)$-set. The path
argument additionally puts both opposite endpoints in that set.

## 4. The odd-walk obstruction can be arbitrarily expensive and harmless

Take $p\ge2$ forward pairs with just the edges $x_i y_j$ for $i<j$ and
one private tip $w_{ij}$ each. For each of the two incident owners
$x_i,y_j$ add a five-cycle through $w_{ij}$ and four fresh exterior
vertices. Join that owner to every vertex of its cycle. No other edges
are present. These are four-clique-free graphs. The exterior away from
the $2p$ endpoints is triangle-free and every edge is marked. A triangle
using two endpoints requires their private tip and there is no fourth
common point. Each merged row is the earlier-later bipartite graph with
its incident tip leaves and a five-cycle attached at each such leaf.
Thus the pairs are eligible.

Omitting $y_j$ at $i$ forces isolation of $w_{ij}$ on its odd cycle,
impossible by (1), and likewise for omitting $x_i$ at $j$. No two sites
pass Section 2 together. For each direction $\tau=p-1$. One can drop
all but one index. Conversely each cell supplies an odd walk using only
its two indices and private exterior points, by walking to the tip,
around its owner cycle and back. Keeping $s$ indices costs at least
$p-s+\binom s2\ge p-1$.

Nevertheless the full-row output gains **all $p$ sites**. Write $E$
for the exterior. The original cap is $|E|+2$. All exterior points and
the two unused ends $y_1,x_p$ are safe. Each other selected endpoint
costs at least two exterior points by two disjoint edges on the four
fresh vertices of one of its cycles. The costs are disjoint across
owners. In the output call an index active if an endpoint or its site
is selected. Each active interior index costs at least two exterior
points by the same argument, since the site sees the cycle too.
There are at most two selections per index by bareness of the diagonal.
At each extreme index the unused end alone contributes at most one,
and selecting anything else there incurs the two-point cost. Thus the
output cap is at most $|E|+2$.

This control has isolated ends and is below first-failure order. It
separates the omission rule from actual recovery. The open problem is
to exclude enough simultaneous paths in (3) in a genuine first failure
or show that another opening pays. [Finite checks](array_returns.py)
exercise both outcomes. These are paper proofs.
