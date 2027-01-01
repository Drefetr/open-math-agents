# Packing near-maxima with their actual triangle witnesses

At a least failing cap, one can pack a growing number of
**vertex-disjoint induced subgraphs of intrinsic safe rank
$C-o(C)$**. Each subgraph includes the tips needed for its own
selection. We can prescribe roots, and the proof gives a
smaller-cap deletion if the packing stops early.

The distinction from packing disjoint safe sets is essential.
A selected edge may have been supported only by vertices assigned
to other sets. The argument first controls disjoint lists of
short support sets by random deletion. It then covers long support
sets at a different price.

We also give a version of the [contact law](LargeSelections.md)
on these selections. It charges an arbitrary simultaneous batch
of bare additions just once for the union of all its deleted tips.
This law is obtained on a common preliminary remainder. The
packing theorem itself uses no added edges.

## 1. Paying to remove all large selections

Let $R$ be four-clique-free of order at most $n$. A safe set
contains no triangle and no bare edge (edge with no tip).
Write $\mathcal S$ for its safe sets of size $l\ge1$.
For $S\in\mathcal S$ each edge $e=xy$ inside $S$ requires one
point from
$$
        W_e=N_R(x)\cap N_R(y)\subseteq V(R)-S .
$$
A set $B$ meeting every such $W_e$ makes $S$ intrinsically safe
in $R[S\cup B]$. We call $B$ a support for $S$ and can take it
disjoint from $S$. Use the empty support if there are no edges.

Delete vertices independently with probability $0<\delta<1$.
For each $S$ take any sublist $P_S$ of its edges whose $W_e$ are
pairwise disjoint. The expected cost of this deletion followed by
deleting a point of each surviving $l$-set is at most
$$
     \delta n+(1-\delta)^l
        \sum_{S\in\mathcal S}\prod_{e\in P_S}
                            (1-\delta^{|W_e|}).                    \tag{1}
$$
Indeed the vertices of $S$ must survive, and each listed edge
must keep a tip. These requirements are independent within this
one list. No independence between selections is needed. Further
deletions cannot create safe sets. Thus the floor of (1) suffices
to produce rank at most $l-1$.

This can also be used **inside** the paid contact test of
[LargeSelections, (6)](LargeSelections.md). Add the expected tip
bill from that test to (1), and multiply each summand by
$\exp(-\sum_{f\in A_S}b_f)$ in its notation, taking actual
$l$-sets as the demands. Draw the thinning independently of the
candidate edges. For a selection to survive, the contact test
must miss it and the original thinning requirements must hold.
The added edges are bare and cannot supply a new tip to any old
edge. This gives the product bound even though both procedures
can delete the same vertices. Only their union is physically lost.

## 2. A finite alternative for a small support

Fix a budget $r>0$, $r\le n$, and allow a remainder $R$ with
$$
                    |R|\ge M(l-1)+r/2,
$$
where $M(j)$ is maximum triangle-free order at independence
at most $j$ and $M(0)=0$. Assume $l\le n$. Use the parameters
$$
 \delta=\frac r{8n},\qquad
 u=\left\lceil\delta^{-h}\log\left(8\binom nl\right)\right\rceil,
 \qquad
 b=h(u-1)+\left\lfloor pn+\binom l2(1-p)^{h+1}\right\rfloor       \tag{2}
$$
for any integer $h\ge1$ and $0\le p\le1$.

**Either** an induced subgraph on more than $M(l-1)$ vertices
has rank at most $l-1$, **or** some $S\in\mathcal S$ has a
support of size at most $b$. For this alternative take $r$ a
positive integer. In the first case we can use fewer than $r/2$
deletions in $R$.

Indeed call an edge short if $|W_e|\le h$. At each $S$ greedily
pack disjoint $W_e$ of short edges. If every packing so obtained
has size at least $u$, the sum in (1) is at most
$\binom nl\exp(-u\delta^h)\le1/8$. The bill is at most
$r/8+1/8<r/2$. Otherwise the union of one maximal packing of
size below $u$ covers **every** short set at its selection,
costing at most $h(u-1)$. For all remaining edges sample exterior
points at rate $p$ and add one tip per missed edge. The expected
cost of this second support is at most
$pn+\binom l2(1-p)^{h+1}$. This proves (2). Points used to
establish the first branch probabilistically are never charged
in the second branch.

## 3. Disjoint induced subgraphs in the original graph

Suppose $C$ is the least cap at which a four-clique-free graph
$G$ of rank at most $C$ has order $n>M(C)$. Choose
$1\le l\le C$ and put $r=n-M(l-1)$. Every graph in the first
branch of §2 is impossible by smaller-cap comparison. In
particular **after any deletion of at most $r/2$ points** there
is an $l$-set with its support entirely in the remainder, at cost
at most $l+b$ points together. Recompute all tips after each
deletion. Removing the whole supported set and repeating gives
at least
$$
                 1+\left\lfloor\frac r{2(l+b)}\right\rfloor        \tag{3}
$$
disjoint induced subgraphs as claimed. Each has order at most
$l+b$ and intrinsic rank at least $l$. An initial forbidden
region of size $f\le r/2$ can be avoided throughout by replacing
$r/2$ in the numerator of the iteration count by $r/2-f$.

**Rooted version.** Reserve disjoint blocks $B_i$ with prescribed
$X_i\subseteq B_i$ intrinsically safe in $G[B_i]$. At stage $i$
exclude all reserved blocks, all previously taken additional
points and $N_G(X_i)$. As long as the union costs at most $r/2$,
the same step attaches a disjoint supported $l$-set to $B_i$.
Its selection is anticomplete to $X_i$, so the two together
witness rank at least $l+|X_i|$ inside this enlarged block.
The exclusion of $N_G(X_i)$ is temporary at that stage.
In particular one can prescribe a different vertex in every
block when the block count is small compared to $r$ and
$C=o(r)$, leaving room in the iteration by taking half the
guaranteed count. Degrees are at most $C$ since every open
neighbourhood is safe.

### Scale

Write $L=\log C$, $J=\log L$. Take $2\le g\le J$,
$D=\lceil C/g\rceil$ and $l=C-D+1$. Then
$$
 n=\Theta(C^2/L),\qquad r\ge M(D)=\Omega(n/g^2).
$$
Here we use [classical Ramsey growth](https://arxiv.org/abs/1302.6279),
disjoint union and the closed-neighbourhood comparison:
removing one vertex and its neighbours leaves rank at most
$C-1$, so $n\le M(C-1)+C+1$. This does not require maximum
order or minimum markedness.

Take $h=\lfloor L/(4\log(1/\delta))\rfloor$ and $p=2J/h$,
valid for large $C$. Then $\delta^{-h}\le C^{1/4}$,
$\log\binom nl=O(CL)$ and $h=\Omega(L/\log(2g))$.
The short bill is $O(C^{5/4}L^2)$ and the long bill is
$O(nJ\log(2g)/L+C^2/L^2)$. Thus we get
$$
 \boxed{\quad \Omega\left(\frac{L}{g^2 J\log(2g)}\right)
   \text{ disjoint blocks of order }
      O\left(\frac{nJ\log(2g)}{L}\right)
   \text{ and rank at least }C-\lceil C/g\rceil+1 .\quad}           \tag{4}
$$
For example $g=\log J$ gives $\log C/(\log\log C)^{1+o(1)}$
blocks of rank $C-o(C)$. At these scales half the deletion
allowance can also be spent before the packing, changing only
the constant in (4).

## 4. Simultaneous prices on one remainder

There is a second use of (2). Start from the same $G,l,r$.
Allow vertex deletions and additions of edges bare after the
addition, with no other changes. For a reachable graph $H$
let $F(H)$ count its safe $l$-sets having support of size at
most $b$ there. This family only shrinks. A new edge cannot
supply a tip, and a supported selection of the later graph
uses no added edge internally. Its same support works earlier.
For loss $k=n-|H|\le r/2$, §2 gives $F(H)\ge1$.

Put $\lambda=4\log(2\binom nl)/r$. Among these states minimize
$$
                         \log F(H)+\lambda k .
$$
The starting graph gives a value at most $\log\binom nl$.
Hence the chosen $H$ has $k<r/4$. Draw $S$ uniformly from
its counted family. For **every** further allowed change
costing $y\le r/4$ vertices the probability that $S$ is still
counted is at least
$$
                            \exp(-\lambda y).                     \tag{5}
$$
This is the ratio of the two counts by monotonicity, bounded
by minimality. In particular one may delete any $Y$ of size
$y$ and add any compatible batch of bare edges afterwards.
The probability that $S$ meets $Y$, contains a pair of the
batch, or loses all tips of an old internal edge is at most
$1-\exp(-\lambda y)$. This counts the **union** of physical
deletions, with no per-edge tip charge and no constraint on
the number of additions. The bound is simultaneous over
batches, each tested separately on the same uniform law.
If additions are disallowed throughout the minimization,
the same deletion-only conclusion holds on an induced
remainder with only original contacts.

### Single tips, including nonedges

Take $r\ge4$. For any $x\in H$ the probability that some pair
in $S$ has $x$ as its unique common neighbour is at most
$$
                       2c_x(1-e^{-\lambda}),                    \tag{6}
$$
where $c_x\ge1$ is a proper colour count of the link $H[N(x)]$.
For old edges alone the factor $2c_x$ can be dropped by deleting
$x$. For nonedges, after deleting $x$, pair the colour classes
uniformly, adding an empty class if needed. Within each class
independently cut its points into two random halves by fair bits.
With probability half use just the within-class cuts, otherwise
just the matched class pairs. Across the chosen cuts or pairs
insert all nonedges whose only common neighbour was $x$.
Each batch is a union of bipartite graphs on disjoint sets.
Two added edges with a common end have their other ends in one
independent class, so no triangle with one old edge is created.
The one-new-edge case is excluded by the deletion. For pairs
within a class inclusion has probability $1/4$, and between
different classes it is at least $1/(2c_x)$. When $c_x=1$
use only the within-class cuts. Every selection in the event
therefore fails with probability at least $1/(2c_x)$ over
the batch, by fixing just one offending pair. Apply (5).

At the scales of (4), $\lambda=O(g^2L^2/C)$. A triangle-free
link on at most $C$ vertices can be coloured with $O(\sqrt C)$
colours by stripping independent neighbourhoods of size at
least $\sqrt C$ and then greedily colouring. Thus in one counted
selection only $O(ng^2L^2/\sqrt C)=o(n)$ vertices can be unique
tips of **any** selected pair, by averaging. The same selection
can have just $O(ng^2L^2/C)$ unique tips of selected old edges
by averaging the two normalized counts together. Pairs in the
selection always have some tip: a nonedge with none could be
added for free, contradicting (5), and an edge needs a tip for
safety.

This last conclusion is in the optimized graph $H$. Its selected
sets and their supports are valid in $G$, but tips of nonedges
can depend on added contacts. No such transfer is required for
the original induced packing in §3.

## Boundary

Each block has a high intrinsic rank on its own. There may be
bare edges and triangles across blocks, so the union of their
selections need not be safe. We have no general way to convert
that packing into an excess selection or to force the first
branch of §2. The results are paper arguments.

[Checks](supported_blocks.py) test the finite support alternative,
the physical packing and the simultaneous batch bounds.
