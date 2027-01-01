# Two choices per ticket, paid by joint detection

An isolated available site in [CentreReturns](CentreReturns.md)
need not rule out its own ticket's live pairs. We can instead
rule out a choice of sites **together**. The construction below
recovers two vertices per ticket when the joint test passes.
It requires no separate bound on the independence numbers of
the remaining available sets.

Section 4 gives an unbounded family where every ticket fails
even the single independent row test for its entire list.
Nevertheless the construction pays at a prescribed Ramsey
jump where every disjoint triangle-free addition falls short.
All target pairs have two owners in the same opening.

## 1. Omitting corrections

Use the exterior $U$ of [SharedTargets §1](SharedTargets.md),
with physical loss $k$ from input order $n$, ticket cap
$c=C-d$, $d\ge1$, and $B$ tickets. Safety excludes bare edges
and triangles. Each live ticket list on an intrinsic safe
selection $S$ of $U$ can be hit at one point if nonempty.
Hitting every live target permits all labels to return
simultaneously in the weighted opening. Let $R(e)$ be the
nonempty set of tickets owning a target $e$. Ignore targets
bare in $U$.

If $A$ is a set of tickets such that no live target has
$R(e)\subseteq A$, then
$$
                         |S|+|A|\le c.                          \tag{1}
$$
Indeed hit the live pairs in each list outside $A$. Remove
the resulting at most $B-|A|$ points and return the $B$
tickets. A ticket in $A$ can have many live pairs.

Choose any $Z$ of tickets to omit permanently from the
corrections. For each ticket in a disjoint set $P$ introduce
two adjacent sites, its two choices. Put a triangle-free
graph $Q$ on these sites including the prescribed pair edges.
Attach each site to an independent row of $U$, disjoint on
adjacent sites. Empty rows are allowed. No triangle meets a
site, all new edges are bare, and the old witnesses are intact.

For each target $e$ with $R(e)\subseteq Z\cup P$, consider
the choices of each owner in $P$ whose rows **miss** $e$,
meaning they contain neither endpoint. Require that one cannot
choose one missing site per such owner independently in $Q$.
With no owners in $P$ the empty choice exists and fails the
test. This is a two-variable-clause satisfiability test per
edge: choose a bit at each participating ticket, forbid the
choices which see an end, and forbid choosing adjacent sites
together. The rows and $Q$ must be common to all tests.

The output satisfies
$$
       \boxed{\quad s(\text{output})\le c-|Z|,\qquad
                    |\text{output}|=n-k+2|P|.\quad}             \tag{2}
$$
For any safe output selection take its exterior part $S$.
The tickets represented by its sites, together with $Z$, give
$A$ in (1). Otherwise a live target would supply just the
prohibited independent choice. At a first failure this gives
$$
                k-2|P|\ge n-M(c-|Z|),                          \tag{3}
$$
where $M$ is triangle-free Ramsey order. Violating (3) gives a
smaller-cap graph. Preliminary induced deletions can be included
in $k$, always retesting the surviving pairs with their actual
tips. The test is sufficient, since (1) may have slack.

## 2. Exact edge rule with at most two remaining owners

With fixed independent rows disjoint within each ticket,
start with just the prescribed pair edges. Only targets with
$R(e)\subseteq Z\cup P$ matter. If any participating ticket
sees $e$ in both choices, move on. Otherwise, if there are
at most two participating tickets, the only possible success
is **exactly two tickets, each with one missing choice**.
Add the edge between those choices. Indeed a cross edge set
between two site pairs must be a matching by triangle-freeness.
It cannot cover a nonempty rectangle with a side of size two.

After merging repetitions, check row disjointness on every
required edge and triangle-freeness of the resulting graph.
This is necessary and sufficient for a graph on those fixed
rows passing §1 in this case. With more owners the same rule
on any two of them is sufficient whenever each has just one
missing choice. In particular an underlying bipartite graph
of distinct ticket pairs, each requiring only one consistent
edge, cannot create a triangle: a triangle either uses a pair
edge and two contacts to the same other site, or projects to
three distinct tickets.

## 3. Getting both rows from one pair

For a label-wise bundle with the four-point property of
[CentreReturns §1](CentreReturns.md), fix one of its supported
pairs $xy$. Every disjoint pair of that ticket has an edge
of $F$ to $xy$, with $F$ bare on $U$. The rows
$$
                \{y\}\cup N_F(x),\qquad
                \{x\}\cup N_F(y)                               \tag{4}
$$
are independent and disjoint. Indeed a common neighbour
involving an $F$ edge would contradict bareness. Their union
meets every pair of that ticket, and both meet the reference
pair. One may restrict the rows to ticket endpoints.
This gives the one-missing-choice property automatically.
It leaves genuine simultaneous requirements on the added
edges. For example if every target has two owners, different
tickets share endpoints only on their common target, each
ticket pair owns at most one common target and the ticket
graph is bipartite, (4) suffices with $P$ all tickets. The
two missing rows cannot intersect on the common target.

### Choosing the reference pairs collectively

The bipartite requirement can be weakened. Keep the simple
two-owner and endpoint-intersection hypotheses just stated.
Write $K$ for the graph on tickets joined by a shared target.
Suppose a pseudoforest $H\subseteq K$ meets every triangle
of $K$. Then **all tickets can be doubled**. A pseudoforest
has at most one cycle per component. Orient its cycles cyclically
and trees towards their roots or cycles, so every vertex has at
most one outgoing edge. Choose that edge's target as the ticket's
reference in (4), with arbitrary incident references elsewhere
and empty rows for tickets without targets. Every edge of $H$
now has an owner seeing the target in both choices. The required
cross edges project into the triangle-free $K-H$, at most one
per ticket pair, and the disjointness argument still applies.

This works whenever $K$ has a cut with at most two same-shore
neighbours per vertex: the internal edges are paths and cycles.
In particular maximum degree at most five suffices by taking
a locally maximal cut. Another sufficient condition is an
ordering with at most three earlier neighbours at every vertex.
Place each vertex on a shore with at most one earlier neighbour
on that shore. Each internal graph is then a forest. The
pseudoforest criterion itself has no degree bound. It holds,
for example, for an arbitrary bipartite graph plus a forest
of internal edges on each shore.

One can restrict the construction to any induced ticket
subgraph with these properties, using $Z=\varnothing$ and
leaving the other tickets for the corrections in (1).
Only targets with both owners selected need references.
More generally a physical deletion that removes obstructions
can be used before this argument, paying once as in (3).

## 4. A control without any individual covering row

Take a triangle-free Ramsey extremizer $D$ of order $m=M(a)$
and independence $a\ge1$. It has no isolates, by disjoint
union with an edge at cap $a-1$. Use $D$ as the core. There
are $m$ main labels, one per core point, four auxiliary labels,
and five helper labels indexed by $k=0,\ldots,4$. All labels
are independent with one ticket each, so $B=m+9$. The main
and auxiliary labels form the left side, the helpers the right.

For every left label $i$ and helper $k$ make one new disjoint
pair $e_{ik}$ and join its ends. Both labels see both ends.
A main label $x$ also sees $x$ and all its core neighbours.
Use the following local colours modulo five only to define
edges and rows. A pair of type $t$ has local endpoint colours
$t,t+1$.

* At each left label give its five pairs types $k$. Designate
  one end of each as active, of respective colours
  $1,1,2,4,4$ in order $k=0,1,2,3,4$.
* At each helper the pairs of main labels have type zero,
  with the active end coloured zero. The four auxiliary pairs
  have types one through four, with arbitrary orientations.
* At each label join endpoints of **different** incident pairs
  whenever their local colours are consecutive on the pentagon.
* For main $x$ join each active end of colour one or four
  at $x$ to core point $x$. Join its active end of colour two
  to all core neighbours of $x$.

Put a private leaf on every pair endpoint. On each pair add
a tip seeing just its ends and a private leaf on that tip.
For each core point $x$ add a separate tip seeing its closed
core neighbourhood, also with a private leaf. There are no
other edges. Write $p$ for the number of leaf edges, which
are disjoint.

### Checking the graph

Before adding tips and labels the graph is triangle-free.
A triangle on pair endpoints would lie at a single label
because the incidence graph is bipartite, and local colours
exclude it. A pair endpoint sees an independent core set.
Two adjacent pair endpoints at a left label cannot see a
common core point: the active colours for the same core set
are nonconsecutive. At a helper, active main ends all have
colour zero, and auxiliary ends see no core points.
The core is triangle-free. This proves the assertion.

Adding labels and tips creates no four-clique, since their
nonleaf neighbourhoods lie in that triangle-free graph.
After opening the labels the edges between distinct pairs
and the edges from pairs to core are bare. Core edges and
designated pairs retain their tips. There are no singleton
blockers: each label contact has a tip from the pair itself
or from the core star. Thus the targets are exactly the core
edges with their two endpoint labels and the pairs $e_{ik}$
with their two incident labels. Take $F$ to be all exterior
bare edges. Distinct incident pairs clash via $F$ because any
two edges of the pentagon have a crossing adjacency, including
two copies of the same edge. At a main label each designated
pair clashes with every core spoke via its active end. This
proves the bundle test.

No independent row meets every target of even one ticket.
Its pair endpoints use all five local edge types, so the
colours of the selected endpoints would form an independent
vertex cover of an odd cycle. This rules out the individual
endpoint requirement even for rows allowed anywhere in $U$.

### Installing the sites

At a main label $x$ take one row consisting of $x$ and the
active end of colour two, and the other consisting of its
core neighbours and all active ends of colours one and four.
At an auxiliary label use the same rule without core points.
These rows are independent and disjoint. At each helper take
one endpoint per incident pair, choosing colours respectively
$0,2,3,3,0$ on types zero through four. Put the chosen points
of colours zero and three in one row and those of colour two
in the other. These rows too are independent and disjoint.

Each core edge is seen in both choices at its endpoints.
Each designated pair is seen in exactly one choice at each
owner. Connect the two missing choices for each pair.
The missing rows are disjoint, since the only common possible
points are the two ends just missed. The bipartite criterion
of §2 applies. Thus all $2B$ sites are installed simultaneously.

### Exact cap and comparison

Let $c_0=p+B+a$. In the labelled graph each leaf edge contributes
at most one point. Among selected core points each nonisolated
one excludes its own label, and the remaining isolates are
independent. This proves cap at most $c_0$, attained by all
leaves, all labels and a maximum independent core set. In the
exterior all leaves and all core points are safe, giving exact
rank $p+m$. Each designated pair can also occur in an intrinsic
selection by replacing its two leaves and dropping conflicting
core points. It is a genuine supported pair, although no claim
is made that each pair is essential to the numerical cap.

A disjoint triangle-free addition at cap $c_0$ has order at
most $M(a+9)$. Along an unbounded sequence one has
$M(a+9)<3M(a)/2$: otherwise iteration would give exponential
growth contrary to the elementary quadratic Ramsey upper
bound (sum the degree bound over the greedy independent-set
steps). Thus on this sequence the joint installation beats
that entire class. It also beats restoring all $B$ labels.

For an exact jump comparison adjoin $K_{u-1,u}$ and Ramsey
padding of cap $C-c_0-u$, with
$$
         u=M(C)-M(C-1)+\lfloor 3m/4\rfloor .
$$
Choose $C$ sufficiently large with $u\ge2$ and padding possible
by the telescoping choice of [CentreReturns §4](CentreReturns.md).
Open a seed on the larger shore with its neighbours and remove
the labels. At output cap $C-1$ the joint construction loses
$u-B<M(C)-M(C-1)$. Every disjoint triangle-free addition to
the same exterior loses at least $u+B-M(a+9)$, above the
jump. The input is below Ramsey order for large $a$: the
component has order $2p+B+m=O(m)$ and $M(c_0)$ grows
superlinearly. The padding may again ensure ratio tending
to one.

The comparison is at the prescribed opening and depth.
Unrestricted rows, different projections and other depths
are not excluded. In a first failure the outstanding issue
is whether the common row and edge conditions of §§1–3 can
be achieved cheaply, particularly on dense ownership graphs.
[Checks](joint_choices.py) cover the local rule and the
control. The proofs are on paper.
