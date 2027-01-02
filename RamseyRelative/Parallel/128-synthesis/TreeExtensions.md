# One missing vertex for an entire tree of requests

The compulsory-intersection assumption of [ExcessPairs](ExcessPairs.md)
can be bypassed for a connected set of joint requests. Replacing
$p$ independent labels by $p-1$ sites gives a graph **one below
extremal order** whose maxima avoid every site. Thus deleting
all the labels costs just one unit in a Ramsey transversal bound.
Filling the missing place forces a common companion for every
site. These are statements about maximum order itself, without
a secondary objective, an unmarked hub or a prescribed excess.

## 1. Compression and an order bound

Let $G$ be four-clique-free of order $L(c)$, maximum at safe
cap $c$. A safe set excludes triangles and bare edges (edges
without a tip). Write $g=L(c)-L(c-1)$. In particular at the
least failing cap $C$ use $c=C$ and
$g=\Delta_1(C)+L(C)-M(C)$. In a tight smaller remainder use
$L(c)=M(c)$. No assumption about monotonicity of jumps is needed.

Open a nonempty independent set $P$ leaving $W=V(G)-P$.
Use rows in $W$ safe in $G$. A selection passes a row if it
misses its induced isolates and contains no induced row edge.
A row tests a label if passing it lets every originally safe
selection in $W$ take that label in $G$. In particular one may
pin all its bare neighbours as isolates and test each opposite
triangle pair by including both points or pinning either.
The full neighbourhood always works.

Use a forest on $P$ with $k$ components, including isolated
vertices. For every edge install one site whose row tests both
ends. Keep $G[W]$. Sites are mutually nonadjacent and see just
their own rows. Call the result $B$. It is four-clique-free,
and no bare edge in $G$ acquires support. Each output selection
has an originally safe exterior passing the selected rows.
If the selected edges form a forest with $j$ edges and $b$
nonempty edge components, their $j+b$ endpoints can return
together by independence. Thus the selection has size at most
$c-b$. This uses the forest count of
[ShoreAlternatives](ShoreAlternatives.md) before inserting any
special sites.

In particular $|B|=L(c)-k$ and **every** size-$c$ selection
lies in $W$. For the family $\mathcal T$ of originally safe
size-$c$ sets in $W$,
$$
                           \tau(\mathcal T)\ge g-k.                \tag{1}
$$
Indeed deleting a transversal in $B$ leaves intrinsic rank at
most $c-1$. A smaller transversal gives a direct order
contradiction at that cap. This remains true if $\mathcal T$
is restricted to sets intrinsically safe in $B$. The bound from
simply deleting $P$ in $G$ would be $g-|P|$.
For a tree the bound is nonvacuous since disjoint union with
an edge gives $g\ge2$.

## 2. Rooted maxima and arbitrary completions

Choose a root in each component and add one site testing that
root alone, with no edges to any sites. Index each other site
by the child of its tree edge. This has order $L(c)$ and cap
at most $c$. Each chosen index returns its label. If any
nonroot index occurs without its parent, one further label
returns, so **every maximum is closed under taking ancestors**.
This holds simultaneously in the same rebuilt graph.

Every vertex of any maximum-order graph at cap $c$ belongs to
a maximum. Add a copy on its neighbourhood. An excess must use
the copy, and the remaining $c$ points must include the original
or they could take it as well. Consequently each root-to-node
path occurs in a maximum of the rebuilt graph and all labels
on that path occur together in an original maximum by returning
the selected indices. This last conclusion is related to
[RequestTrees](RequestTrees.md). The closure of *all* maxima
is what allows a different completion.

For a single tree, fill the missing place of $B$ with any site
$a$ whose safe row $J$ rejects every $T\in\mathcal T$. Then
the result still has cap $c$. Indeed a selection using a tree
edge has already paid for one extra point, and with no edges
the assertion follows from rejection. Every maximum containing
a tree site must contain $a$, even if the new row tests no
label. Here use original $\mathcal T$, since a new site can
restore lost support. In particular **every independent
transversal** is allowable.

More strongly there are no two disjoint such rows. Put the
two sites on them and join them by a bare edge. At most one
can be selected, the same proof works, and order becomes
$L(c)+1$. Thus for every two labels in a connected component
their full neighbourhoods intersect. To apply this to just
one component restore all other labels, using the local
blocker tests above. For general semantic tests one can
restrict a passing selection to the old $W$ first, since the
restored labels are independent of the tested ones.

## 3. Quantitative intersection and opposing paths

In the arbitrary completion let $\mathcal F$ be any nonempty
group of tree sites. Write $U$ for the union of their rows.
Suppose $D\subseteq U$ contains $U\cap J$, and $U-D$ is safe
in the completed graph with bare neighbours of the group
isolated in it. Then
$$
                            |D|\ge|\mathcal F|+1.                 \tag{2}
$$
Indeed the row $\{a\}\cup(U-D)$ is safe, with $a$ isolated.
Adding a point on that row to the completed graph yields a
maximum passing it by maximum order. This maximum misses $a$
and hence all tree sites. For each site in $\mathcal F$ every
active blocker meets $D$. Project each blocker arbitrarily
to a selected point there. Every nonempty subfamily has
strictly more projected neighbours than sites, since otherwise
dropping those neighbours and adding the sites produces an
excess or a maximum missing $a$ but containing a site.
This is the strict Hall argument of
[CompanionForest](CompanionForest.md) with the implication
provided by the completion itself.

In particular **each individual edge row meets every admissible
completion row in at least two points**. For one site its row
is its neighbourhood, so one can take $D=U\cap J$. For many
sites with independent union one gets $|U\cap J|\ge|\mathcal F|+1$.
The selected points for (2) lie in one actual maximum.

These inequalities hold across choices of trees. Draw the
graph of all jointly testable pairs on a fixed independent
opening and suppose it is connected. Any prescribed acyclic
set of pairs extends to a spanning tree. Use any realizing
rows on those pairs and complete arbitrarily. The family
$\mathcal T$ and the admissible $J$ do not depend on this
choice. In particular any two joint rows (even alternatives
for the same edge) meet in at least two points. One can use
the second row as $J$, since testing even one label rejects
every member of $\mathcal T$. For a forest of $f>0$ pairs
whose prescribed rows have independent union, at least $f+1$
points of that union must belong to **each** admissible $J$.
Thus if a subset of the joint edges has independent row
union, the number of its vertices minus its number of
components is strictly smaller than the size of the
intersection with $J$, by taking a spanning forest.

For two distinct unmarked labels $x,y$ in the tree, the
opposing-path argument now works with **no low-degree
exceptions**. Split their common neighbours between their two
full rows, retaining exclusive contacts. By Section 2 no split
can hit every $T\in\mathcal T$ with both rows. The minimal
insoluble family argument of [ExcessPairs §1](ExcessPairs.md)
gives $S_x,S_y\in\mathcal T$ missing the respective exclusive
contacts and sharing exactly one common neighbour $w$ of
$x,y$ in their intersection. Under every projection of
forbidden cliques across their two differences there is a
path from a $y$ contact on the first side to an $x$ contact
on the second. Indeed otherwise flip components to put all
contacts outside the intersection on the first side. On the
other side replace $w$ by $x,y$. Both sets are safe in $G$
but their sizes sum to $2c+1$. The original cap itself suffices.
When the two neighbourhoods have independent union the resulting
odd path between the labels has length at least five.

## 4. A path that requires distant ends

Take $p\ge3$ independent labels in order. For each consecutive
pair give them a private common neighbour. For each nonconsecutive
pair create a separate edge with one end attached to each of
the two labels. There are no other edges. Put $q=\binom{p-1}2$.
The graph is triangle-free. Its rank is $q+p-1$, attained
outside the labels. A proper set of $s$ labels excludes at
least $s$ path neighbours (orient the path away from a missing
label). The full set excludes them all and also all switch
ends.

Only consecutive pairs have independent neighbourhood union,
and every such pair has a common neighbour. Thus no individual
compatible pair gives the disjoint ends. The whole path does.
Use the $p-1$ joint rows and two adjacent sites on the first
and last neighbourhoods. Their rows are disjoint, and any
size-$c$ exterior hits both since it includes all the path
neighbours. This gains one at unchanged cap by Section 2.
Every shorter consecutive subpath with at least three labels
also gives a gain by the same full-row rule. No claim of a
large minimum path length is intended.

The control is below Ramsey order, already by the disjoint
pentagon and edge bound for $p\ge4$ and by $M(3)=8$ for $p=3$.

For a separate check of sharpness in the forest count, take
$p$ disjoint edges with one label at each and use an arbitrary
tree on the labels. Each edge row consists of the two corresponding
mates. The set of all mates is the only size-$p$ exterior
selection. Use all mates as $J$. The full tree has $p-1$
edge rows meeting $J$ in $p$ points collectively, giving
equality in (2). The rooted version with just the root mate
on the extra site instead illustrates ancestor closure.
These are local counting examples without extremality.
[Checks](tree_extensions.py) test the installation, ancestor
closure and the strict count on small examples. The unresolved
issue is to force a profitable component or completion in an
actual first failure. The results apply to every independent
opening, but they do not guarantee a nontrivial joint edge.
