# A common obstruction to both supplement tests

The exact two-supplement test in
[DegreeThree/Repair §2](../DegreeThree/Repair.md) can fail simultaneously
on both sides of a genuine paid terminal signing, even with **all four**
opposite pairs attaining the near-maximum bound. This can be forced
for every terminal signing after every route. The obstruction concerns
the prescribed new neighbourhoods containing the bare neighbour
and the respective entire shore. It does not disprove unrestricted
two-vertex repair.

## A 14-vertex part at safe cap five

Use indices $0,1$. The root $v$ has a bare neighbour $p$ and four
marked neighbours $W=R\sqcup B$ where $R=\{r_0,r_1\}$ and
$B=\{s_0,s_1\}$. Put the complete bipartite link on $R,B$. The
matching $r_i s_i$ is blue, the other matching red. Colour the
spokes to $R$ red and those to $B$ blue, or reverse all four.
These are the only possible spoke assignments given the link
colours, by the directed cycle of [Rigidity](../DegreeThree/Rigidity.md).

Use the following eight exterior vertices in $P$.

* For each $w\in W$ make a guard $g_w$ adjacent to $p,w$.
  Write $U$ for the four guards.
* For each pair $i,j$ make a vertex $a_{ij}$ adjacent to
  $g_{r_i},g_{s_j}$ and to a third vertex
  $z_{ij}=r_{1-i}$ if $i=j$, or $z_{ij}=s_{1-j}$ otherwise.
  These four third vertices are distinct.
* Optionally join $a_{00}$ to $a_{11}$ and $a_{01}$ to $a_{10}$.
  Call these two edges the diagonals.

There are no other edges. Each added edge is bare. In particular
the optional pairs have disjoint original neighbourhoods, and
$z_{ij}$ is neither endpoint of $r_i s_j$. All triangles use $v$
and a link edge, so the host is K₄-free. With the diagonals present
the small part has diameter two, as checked by [example.py](example.py).

**Safety.** Let $D$ be the selected subset of the four $a$ vertices.
If $p$ is selected then $v$ and $U$ are absent and each member of
$D$ excludes a distinct $z_{ij}$. Thus the size is at most five.
Otherwise the four bare pairs $w,g_w$ contribute at most four.
Let $K$ be the union of the endpoints of the link edges indexed by
$D$, and $Z$ the corresponding set of $z_{ij}$. Every pair at a
vertex of $K\cap Z$ is empty. For $|D|\ge3$ one has $K=W$, and for
$|D|=2$ one has $|K|\ge3$, so at least $|D|-1$ pairs are empty.
This proves the bound without $v$.

If $v$ is selected, the selected vertices of $W$ all lie in one
shore. At least $|D|$ pairs are now empty. For one indexed edge,
at least one endpoint is missing and so is its guard. For two
indexed edges, this is immediate when $K=W$. Otherwise they share
one endpoint, and $Z$ meets both shores. If the omitted shore has
two members of $K$, both pairs are empty. Otherwise both vertices
of the other shore belong to $K$, and the one in $Z$ supplies the
second empty pair. This proves the bound in every case.
The set $\{v\}\cup U$ attains five on both signs.

## Maximum and near-maximum traces

For either side $H$ the exterior $J=H[P]$ has rank four. The common
maximum $U$ certifies the lower bound, and every independent set
of $J$ gains $v$. Each of the two proposed supplements must avoid
$N_H(p)$, so both miss $U$ even without any other restriction.
This defeats the exact test on the two signs at once.

For **every** $i,j$ the set
$$
       (U\setminus\{g_{r_i},g_{s_j}\})\cup\{a_{ij}\}
$$
is an exterior independent triple avoiding both endpoint
neighbourhoods. This is sharp. An independent four-set avoiding
the exterior neighbours of even one $w\in W$ could be enlarged
safely by $v,w$, since $vw$ is marked and $v$ has no exterior
neighbour. Thus all four near ranks equal three on both signs.
In particular $H-\{v,p\}$ has independence five, witnessed by either
opposite-colour pair together with its triple. The old star
remainder $H-N_H[v]$ also has independence four, by $U$ and the
possibility of adjoining $v$.

Without the diagonals there is a second common maximum, all four
$a$ vertices. This variant also has a whole-side independent five-set
through $p$ avoiding each prescribed shore. For example take $p$,
both vertices of $R$ and $a_{01},a_{10}$, or $p$, both vertices
of $B$ and $a_{00},a_{11}$. Thus simply dropping $p$ from the two
proposed neighbourhoods and joining the two new vertices can fail
on both signs too.

## Unrestricted neighbourhoods on the small part

The following counts hold on each side, including either orientation
of the spokes. Put $K=H-v$. A star means an independent subset of
$K$ meeting every independent five-set there. An unordered pair
of stars gives a legal adjacent two-vertex replacement precisely
when they are disjoint. The nonadjacent test instead requires their
union to meet every independent four-set of $K$, allowing repetition.
Both equivalences follow by splitting an independent set according
to its new vertices.

| Diagonals | Maxima in $J$ | Five-sets in $K$ | Four-sets in $K$ | Stars | Adjacent pairs | Nonadjacent pairs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Both | 1 | 6 | 53 | 38 | 324 | 125 |
| Neither | 2 | 13 | 68 | 29 | 32 | 4 |
| One, first side | 1 | 9 | 60 | 28 | 137 | 43 |
| One, other side | 1 | 9 | 60 | 42 | 123 | 19 |

For the single diagonal $a_{00}a_{11}$ the first side is red.
For $a_{01}a_{10}$ it is blue. With both diagonals the two shores
alone give adjacent stars. The following choices work for **every**
subset of diagonals.

* On red use $\{p,r_0,r_1\}$ and $\{s_1,a_{00},a_{01}\}$.
* On blue use $\{p,s_0,s_1\}$ and $\{r_0,a_{00},a_{10}\}$.

Indeed all these stars are independent even with both diagonals, so
it suffices to check hitting with neither. Every independent five-set
avoiding $p$ contains one opposite pair. To miss the second star on
red it must use $r_0,s_0$ and avoid $a_{00}$. This leaves only
$g_{r_1},g_{s_1},a_{10}$ for the required triple, with an edge
$g_{r_1}a_{10}$. On blue it must use $r_1,s_0$ and avoid $a_{10}$,
leaving only $g_{r_0},g_{s_1},a_{11}$ with an edge $g_{s_1}a_{11}$.
For a set through $p$ avoiding the second star, five vertices remain
available besides $p$. On red they contain two disjoint edges
$r_1s_0,r_0a_{11}$ and on blue they contain $r_1s_1,s_0a_{01}$,
so four cannot be chosen. Thus both signs allow adjacent replacement.

## A positive result in the bare exterior at rank four

Suppose the root, $p$ and the alternating link have the indicated form,
all edges except the four spokes into $W$ and the four link edges are
bare, the safe cap is five, and $U=N(p)\setminus\{v\}$ has size four.
Then **one of the two sides admits an adjacent two-vertex replacement**
leaving its old graph off $v$ unchanged. If all four opposite pairs
have exterior triples avoiding both rows then **both sides** do.
There is no premise on the number of exterior vertices.

Call the vertices in $U$ guards and the remaining exterior vertices
switches. Each vertex's label is its set of contacts in $W$. No label
meets both shores, since the contacts are bare. The guards are
independent. At least two guards meet each shore, by considering
$v$ together with that shore and the guards missing it. Thus there
are exactly two guards of each shore, all with nonempty labels.

Each switch needs a label by considering $p,W$ and the switch.
It also needs a guard contact in its labelled shore. Indeed take
$v$, the opposite shore, the two guards of the labelled shore and
the switch. Such a contact forces the switch label to be a singleton
and that guard to have the complementary singleton label. Two
switches with the same singleton would be nonadjacent by bareness,
giving a safe six-set with $p$ and the other three vertices of $W$.
Thus there is at most one switch $h_w$ with each label $w$.

If a switch label is missing, say $s_0$, then $B$ and $\{p\}\cup R$
are disjoint stars on either sign. Indeed independent five-sets off
$p,v$ use both shores. A five-set through $p$ avoiding $B$ is
impossible, since the guards are excluded and the only available
vertices besides $p$ lie in the two pairs $r_i,h_{r_i}$ and the
possible singleton $h_{s_1}$.

Now all four labels occur, so both guards in each shore have distinct
singleton labels. Each switch $h_w$ also contacts the opposite guard
shore. Otherwise its only guard contact is the guard $g_z$ with $z$
the other vertex of the labelled shore. Replacing $g_z$ by $z,h_w$
in $\{v\}\cup U$ would give a safe six-set.

If a triple avoiding the rows of $r_i,s_j$ is absent, take the side
in which $r_i,s_j$ are **nonadjacent**. Use the two stars
$$
   \{p\}\cup R,\qquad \{s_{1-j},h_{r_{1-i}},h_{s_j}\}.
$$
The two switches in the second star cannot be adjacent. Otherwise
their guard contacts are disjoint, forcing the first switch to have
precisely the contacts $g_{r_i},g_{s_j}$. It would then form the
missing triple with $g_{r_{1-i}},g_{s_{1-j}}$. The second star hits
all five-sets off $p,v$, since the only possible opposite pair there
is $r_{1-i},s_{1-j}$. A five-set through $p$ uses one of each
$w,h_w$. Missing the second star would force both $r_{1-i},s_j$,
an edge of this side.

Finally suppose all four triples exist. We show the 14-vertex
construction above is forced up to relabelling and optional diagonals.
In a triple for $r_i,s_j$ there is at least one switch, and one
switch must have precisely the guard contacts $g_{r_i},g_{s_j}$.
If the triple uses both available guards this follows at once. If
it uses just $g_{r_{1-i}}$, consider the switch labelled $s_{1-j}$.
It cannot meet that guard or $g_{s_{1-j}}$, so both contacts are
forced. The other case exchanges shores.

The four pairs therefore require four distinct switches. Assigning
their singleton labels is equivalent to choosing a different endpoint
of each link edge, then taking its opposite vertex within its shore.
Each vertex is chosen once, so this is a cyclic orientation with
two choices exchanged by relabelling one shore. The two switches
on incident link edges share a guard and cannot be adjacent.
Only the two optional diagonals remain.

## Why one sign can fail even for arbitrary new neighbourhoods

Here is a **different** 14-vertex graph, with the same root, link,
guards and four switches $h_w$ of singleton labels $w$. Change the
switch contacts as follows. Subscripts on the right name guards.

| Switch | Guard subscripts |
| --- | --- |
| $h_{r_0}$ | $r_1,s_1$ |
| $h_{r_1}$ | $r_0,s_0,s_1$ |
| $h_{s_0}$ | $r_0,r_1,s_1$ |
| $h_{s_1}$ | $r_0,s_0$ |

The only switch edge is $h_{r_0}h_{s_1}$. Again all edges apart
from the spokes into $W$ and the link are bare. Safety through $p$
is immediate from the four pairs $w,h_w$. Without $p$ use the
pairs $w,g_w$ as before. For a selected set of switches let $Z$
be its label set and $D$ the union of its guard subscripts. At
least $|D\cap Z|$ pairs are empty, increasing to at least
$|D\cap(Z\cup T)|$ with $v$ selected and shore $T$ omitted.
The table gives bounds $|Z|-1$ and $|Z|$ respectively. Indeed a
singleton contacts both shores. For two or more switches $D=W$
except for $Z=\{r_0,s_0\}$ or $\{r_1,s_1\}$, where $D$ misses
just one element of $Z$ and contains the other two labels outside
$Z$. This proves cap five, attained by $v,U$.

On red let $K=H-v$ as before. The graph $K-N_K[p]$ is the
disjoint union of a square and a four-vertex path, listed in order.
$$
  (r_0,s_1,h_{s_1},h_{r_0}),\qquad (h_{r_1},r_1,s_0,h_{s_0}).
$$
A star missing $p$ must hit every product of a maximum of the square
and a maximum of the path, since each gains $p$. No independent
set hits both maxima of the square, its two opposite pairs.
Consequently the star must hit all maxima of the path. The only
independent way to do so takes both ends, as the three maxima have
positions $13,14,24$. This excludes all guards and both path
interiors. Now consider these two independent five-sets of $K$.
$$
 \{r_1,s_1,g_{r_0},g_{s_0},h_{r_0}\},\qquad
 \{r_0,s_0,g_{r_1},g_{s_1},h_{s_1}\}.
$$
To hit them the star would need to meet both opposite pairs
of the square. This is impossible. Thus **every red star contains
$p$**. Two such stars cannot be disjoint, and both miss $U$, so
neither choice of the edge between two new vertices repairs red
with $K$ fixed.

On blue there is no independent five-set off $v,p$. The two
opposite pairs available to blue both have exterior avoidance
rank two. Indeed the two remaining guards and the two possible
switches admit a matching between them in each case, as seen in
the table. On red the analogous ranks are three, witnessed above.
The preceding positive result gives blue repair. The replay counts
12 red stars and zero pairs of either type, against 87 blue stars,
751 adjacent pairs and 110 nonadjacent pairs. The red obstruction
concerns one specified graph on the old vertices. It makes no claim
about another signing or changing old edges.

## Enforcing signs, live deletions and high exterior degrees

Choose the original four-$a_{ij}$ part with or without diagonals.
Force the four link edge colours up
to global inversion using the separated senders and one reference
edge of [Forced §§1–2](../DegreeThree/Forced.md). Attach no sender
at $v$ or $p$. The induced part and its bare edges are preserved,
the prescribed signing extends, and all good signings have the
required alternating link. In particular no signing lowers either
degree at $v$.

Add $d\ge1$ disjoint copies of a vertex-minimal K₄-free edge-Ramsey
seed as in [Forced §3](../DegreeThree/Forced.md). Give every vertex
outside the small part so far a separate private bare $K_{5,5}$,
using that vertex on the left and nine fresh vertices. In each
block join **all right vertices to $p$**. Add a further twelve
disjoint bare $K_{6,6}$, one for each old $u\ne p,v$. Again join
all right vertices to $p$, and join every left vertex of that
block to $u$ alone among the old vertices. These last contacts are
bare, since $u\ne p$, $p$ has no new left neighbour, and the
individual right shores have no old contact besides $p$. In
particular none of the new edges changes the link or the marked
status of an old edge. The graph is connected.

Optionally take any number of disjoint copies of the 13-vertex
circulant in [Credit §2](../Folding/Credit.md), and join $p$ to
the indicated independent four-set of each. These too are bare
edges. If $m$ counts the private $K_{5,5}$ and $t$ counts the
circulants, the exact safe cap and terminal order are
$$
        C=5+5m+72+4t,\qquad N=14+10m+144+13t-d.
$$
The disjoint bare blocks and circulants give the upper bound with
the small part. Take $v,U$, all right shores, and the chosen
circulant four-sets for equality. The parameter $t$ permits $N>3C$
if desired, but is unnecessary for the trace obstruction.

Every live choice hits a previously intact seed, so every route
has exactly $d$ deletions, one per seed. The senders and everything
besides the seeds are colourable independently, and their constraints
survive. In every good terminal signing each old side has $v$ as
its unique degree-three vertex, every other vertex has degree at
least four, and both common exteriors have minimum degree at least
four. Indeed each private block loses at most one left vertex,
every original exterior vertex has its own six new left neighbours,
and the circulants have degree four.

Set $b=C-1$. On either sign, extend $U$ and each of the four
displayed near triples by the right shores and the chosen circulant
sets. The resulting exterior ranks are exactly $b$ and $b-1$
respectively by the same safe-extension argument. Both whole
sides have rank $C$, even after removing $v,p$ together. The
common exterior maximum is **exactly the bare neighbourhood of
$p$ other than $v$**, so no allowed supplements can meet it.
This holds for every signing after every route.

The enlarged graphs are repairable. One may restore every deleted
vertex with just its original private bare block edges. The small
part, private blocks and circulants still bound the independence
number additively by $C$. The proof does not assert simultaneous
blockage of the old sides, diameter two of the enlarged graphs,
or extremality at a Ramsey threshold. The finite controls concern
the small parts, and the live conclusion uses the mathematical
sender and seed constructions.
