# Simultaneous failure under every good terminal signing

The [small examples](Examples.md) admit other signings. We can make
the obstruction to the proposed tests invariant under **all** good
terminal signings. This construction is separate from the diameter-two
variant. It does not require completion of the host.

For every deletion count $d\ge1$ there is a connected K₄-free
noncolourable host, with exact safe cap $C$, such that every live
route to colourability takes $d$ steps. In **every** good signing
after **every** such route the following hold.

* The same $v$ is the unique vertex of degree at most three on each
  side, with degree exactly three, all six incident edges marked.
* Both sides have rank $C$ and both remainders after removing the
  side's closed neighbourhood of $v$ have rank $C-1$ and minimum
  degree at least four.
* On each side the three pair unions and three marked-spoke sets
  are six distinct transversals containing edges. Even the enlarged
  [star tests](Transversals.md) are infeasible at every spoke.

These are **repairable** examples. In fact $v$ lies in every maximum
of each whole side, so $\{v\}$ suffices for an extension. They show
why one must exploit failure of other repairs, for instance
[the full-side transversal](Repair.md). They do not satisfy the
hypothesis of simultaneous blockedness.

## 1. A K₄-free device forcing relative edge colours

We give the existence proof to keep the clique restriction explicit.
A negative signal sender here is a K₄-free graph admitting a
red/blue edge colouring without monochromatic triangles in which
two designated edges necessarily have different colours in **every**
such colouring. For a positive sender require equality. Colour
inversion realises both allowed choices.

Start with a vertex-minimal K₄-free graph $R_*$ admitting no such
colouring. The [partite construction of the seed](Examples.md#simultaneous-completion-and-liveness)
uses just the [Hales–Jewett theorem](https://arxiv.org/abs/0910.3926).
Fix $a\in V(R_*)$ and put $U=R_*-a$. This graph admits a good
colouring. For every good colouring $c$ of $U$, the constraints on
the spokes from $a$ to $N_{R_*}(a)$ are unsatisfiable. Hence some
vertex $z$ in this link supports two odd closed walks, alternating
in edge colour along their lengths, one starting and ending red
and the other starting and ending blue.

Indeed a link edge $ij$ of colour $s$ sends the literal $(i,s)$
to $(j,1-s)$ and conversely with $i,j$ interchanged. If no two
opposite literals are mutually reachable, order the strongly
connected components topologically and choose the later literal
at each vertex. An implication from a chosen literal to an unchosen
one is impossible by its reversed complementary implication.
This would solve the constraints. The two directed paths between
mutually reachable opposites therefore exist and give the walks.
Their lengths are at least five because the link is triangle-free.

**Partite amplification.** Build a finite graph $B$ mapping by a
graph homomorphism to $U$. Take a disjoint edge and a disjoint
triangle for each edge and triangle of $U$, respectively. Also
for each $c$ take a separate pair of cycles sharing just one vertex
over its $z$. Unroll the two walks into these cycles, making fresh
copies for all internal occurrences, even repeated ones. The
projection maps each cycle edge to the corresponding walk edge.
The union of the two cycles is induced.

We need a graph $B^*$ still mapping to $U$, with a finite collection
of induced copies of $B$ respecting the projection, such that
in every edge colouring, on at least one copy all edges projecting
to the same edge of $U$ have the same colour. For each edge of
$U$ in turn take the current bipartite graph on its two fibres.
Use the bipartite power and attach copies along **all** combinatorial
lines as in the seed proof. Specifically, an edge of the power is a
word in the current bipartite edge set. Each line gives an induced
copy by varying the original vertex in every variable coordinate
and using the specified edge endpoints in the fixed coordinates.
Glue a copy of the entire current graph along each such copy, giving
the other fibres fresh vertices every time. The old copies remain
induced and the projection persists. In any colouring choose a
monochromatic line and restrict to its attached copy. Applying this
backwards through the list gives the stated property, with earlier
homogeneity preserved by restriction. The graph $B^*$ is K₄-free
and colourable by pullback from $U$.

**Identification.** For each specified pair of cycles in each of
these copies attach two fresh independent centres, one adjacent
exactly to each cycle. All centres are mutually nonadjacent.
The result is colourable. On an odd cycle alternate the spoke
labels except at the closing edge, where the two equal labels
are opposite the edge colour. The centres may be treated independently.

Identify each such pair of centres, one pair at a time. Their
neighbourhoods meet just at their common $z$, and their union
induces only the two cycles. All intermediate graphs are K₄-free.
The fully identified graph has no good colouring. Otherwise
choose a homogeneous copy of $B$ in its base. The edge and triangle
copies induce a well-defined good colouring $c$ of $U$. On the
cycle pair for $c$ the two alternating walks force opposite
values on the same spoke to $z$, a contradiction.

Immediately before the first failed identification, the two
spokes to $z$ must always differ. If equal the colouring descends,
since no triangle at the identified centre uses vertices from
different cycles outside $z$. This gives a negative sender on
adjacent edges, with nonadjacent outer endpoints. Keep its component
containing the signals.

For separated signals glue copies of this sender on consecutive
pairs of edges of a path $p_0,\ldots,p_\ell$. All vertices off
the path are private to their copy. Consecutive copies are glued
along an edge, so K₄-freeness persists and alternating path colours
extend independently. The end edges agree for odd $\ell$ and differ
for even $\ell$. Their minimum endpoint distance is $\ell-2$.
Indeed label $p_i$ by $i$ and all internal vertices of the copy
centred at $p_i$ by $i$. Adjacent labels differ by at most one
because the two outer endpoints of each copy are nonadjacent.
Take $\ell\ge6$ with the required parity.

## 2. Fix all signs away from the root

Use the original [small part](Examples.md#a-small-signed-part)
with $r\ge4$, local cap $c_0=3r+4$, **without** its completion.
Add a fresh reference edge. For every marked edge of the small
part not incident to $v$, attach a separate distant sender between
that edge and the reference edge. Require equality for the prescribed
red edges and inequality for blue. The internal vertices are all
fresh. These attachments create no other triangles or K₄s. The
reference and original edge are far apart inside a sender and
there are no cross edges between the private interiors. Every
clique with a private vertex lies in one sender. In particular no
old bare edge changes its status, and $v$ has no new neighbour.
The prescribed pattern extends, and up to global inversion every
good signing must agree with it away from $v$ on the small part.
For this argument signs may be given to all edges. Any ambient
bare edges omitted by the signing can be coloured arbitrarily.

For the fixed $X,Y$ link, the only choices at $v$ are the displayed
one and the complete reversal. Indeed the blue matching
$x_i y_i$ and red off-diagonal edges give a strongly connected
orientation by [Rigidity §1](Rigidity.md). In particular no
recolouring can lower a side degree at $v$. A feasible star
solution at any spoke would do so by [the lift](Transversals.md#4-returning-a-completion-to-the-host),
since there are no edges inside either shore. Thus all these
star systems are infeasible.

For the reversed spokes the red residual has unique maximum
$X\cup\bigcup D_i$ and the blue residual $Y\cup\bigcup P_i$.
The same complete bipartite blocks as in the original calculation
occur, now with $x_i$ instead of $y_i$ in the red residual and
$y_i$ instead of $x_{i+1}$ in the blue. The reversed rows are
$$
 A_{y_i}^{\rm red}=P_i\cup(X\setminus\{x_i\}),\qquad
 A_{x_i}^{\rm blue}=D_{i-1}\cup\{y_i\}.
$$
Adding the full opposite shore gives the corresponding $Q$.
Every pair union and every $Q$ contains an edge, by the red
contacts of $P_i$ to $x_i$ and the blue contacts of $D_j$ to
$y_j$. The six projections are distinct within each sign.
In both orientations every maximum of a whole local side uses
$v$. Without it one can take at most $3r$ vertices from the bare
blocks and three from $X\cup Y$ by a matching in either colour.

## 3. Preserve the exact cap and make the deletion live

Add $d$ disjoint copies of the vertex-minimal seed of order $q$,
stripped of edges in no triangle. Take every vertex **outside
the original small part**, including the two reference vertices,
the sender interiors and all seed vertices, as the left member
of a private bare $K_{5,5}$ with nine fresh vertices. Write $s$
for the number of such blocks. Connect each seed copy by one
bare bridge between an extra left vertex of one of its private
blocks and an extra left vertex of a reference block. The graph
is connected, K₄-free and has exact safe cap and terminal order
$$
                    C=3r+4+5s,\qquad N=7+6r+10s-d.
$$
The bare blocks and the old cap give the upper bound. Taking all
right shores and an old safe maximum attains it. All noncolourability
is confined to the intact seeds, because the rest has an explicit
good signing and the new bare edges participate in no triangles.
Every live route therefore removes one seed vertex per copy.
All sender constraints persist.

For every resulting signing and each side extend its local maximum
by the right shores. Omitting $v$ from that set gives rank $C-1$
on the corresponding remainder, with equality forced by the cap.
All original local candidate projections persist. Every surviving
block has at least four vertices on each shore even after removing
the three side neighbours of $v$, which lie in the small part.
This proves the degree assertions. No changes to the old signs
can avoid the obstruction. Nevertheless every whole-side maximum
contains $v$ by the additive upper bound, and the deleted seed
vertices can all be restored at once by their private bare edges.

[forced.py](forced.py) checks the two orientations on the small
graphs and the single-cycle labelling facts through length nine.
The partite and sender arguments are mathematical existence proofs,
without a finite instance of the large construction in this replay.
