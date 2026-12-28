# All twelve named candidates can fail at the same vertex

There are connected K₄-free noncolourable hosts of exact safe cap
$C$ with the following properties. Every live deletion route has a
terminal signing for which they hold. In fact the signing on the
surviving Ramsey cores may be chosen arbitrarily.

* A single surviving vertex $v$ has degree three on both sides, and
  all six of its old spokes are marked. It is the unique vertex of
  degree at most three on each side.
* For $i=0,1$ the terminal side $H_i$ has independence number $C$,
  and $T_i=H_i-N_{H_i}[v]$ has independence number $C-1$ and
  minimum degree at least four.
* On **each** side all three unions $A_x\cup A_y$ and all three
  marked-spoke candidates $Q_x$ contain edges. The six sets are
  distinct within that side, and all hit the actual maximum sets of
  $T_i$. None is independent.

Thus the two sides, a genuine live walk, tight caps and minimum degree
alone do not force even one of these named candidates to work. The
examples are repairable. They do **not** give blocked sides, a
first failing host, or a counterexample to a test allowing
a search over arbitrary independent transversals.

## A small signed part

Use indices modulo three and $r\ge1$. Take a vertex $v$ complete to
$X=\{x_0,x_1,x_2\}$ and $Y=\{y_0,y_1,y_2\}$, with the complete
bipartite graph between $X$ and $Y$. For each $i$ add two independent
sets $P_i,D_i$ of $r$ vertices each. Use exactly the following edges.

| Edges | Colour |
| --- | --- |
| $vx_i$, $vy_i$ | red, blue respectively |
| $x_i y_j$ | blue for $i=j$, red otherwise |
| $P_i$ complete to $\{x_i,y_i\}$ | red |
| $D_i$ complete to $\{x_{i+1},y_i\}$ | blue |
| $P_i$ complete to $D_{i+1}$ | bare |

The last endpoints have disjoint neighbourhoods in $X\cup Y$.
The triangles are exactly $vx_i y_j$, the triangles through a member
of $P_i$ on $x_i y_i$, and those through a member of $D_i$ on
$x_{i+1}y_i$. They are split by the displayed signing and none lies
in a K₄. In particular the last row gives precisely the bare edges.

**Exact cap.** The order is $7+6r$ and the safe number is $c=3r+4$.
The three bare complete bipartite parts contribute at most $3r$.
With $v$ present, at most one of $X,Y$ can be used, and $v$, all of
$X$ and all $P_i$ attain the bound. Without $v$, four or fewer vertices
in $X\cup Y$ suffice for the upper bound. With all six, every $P_i,D_i$
is forbidden by a triangle. With five, at most two of the six groups
can be used, the two whose defining edges meet the missing vertex.
This gives $5+2r\le c$.

On the red side the remainder $T_0$ is a disjoint union of
$K_{r,r+1}$ with shores $P_i$ and $\{y_i\}\cup D_{i+1}$. On the
blue side $T_1$ has shores $D_i$ and $\{x_{i+1}\}\cup P_{i-1}$.
Consequently their unique maximum sets are respectively $Y\cup\bigcup D_i$
and $X\cup\bigcup P_i$. These have size $c-1$, and adjoining $v$
shows both original sides have independence $c$.
For $r\ge4$ all vertices except $v$ have degree at least four in each
side, and both remainders have minimum degree $r$.

**Candidates.** With $A_w=N_{H_i}(w)\cap V(T_i)$ and
$Q_w=A_w\cup(N_G(v)\cap N_G(w)\cap V(T_i))$, the actual sets are

$$
\begin{aligned}
 A_{x_i}&=P_i\cup (Y\setminus\{y_i\}),&
 Q_{x_i}&=P_i\cup Y \quad &&\text{in red},\\
 A_{y_i}&=D_i\cup\{x_i\},&
 Q_{y_i}&=D_i\cup X &&\text{in blue}.
\end{aligned}
$$

Each red pair union contains $P_i$ and $y_i$ for either chosen index,
and so does the corresponding $Q_{x_i}$. Each blue pair can be indexed
$i,i+1$, so contains $D_i$ and $x_{i+1}$. The same edge occurs in
$Q_{y_i}$. Each set meets the displayed maximum on its side. This
proves all the claimed failures. Even $r=1$ suffices for the candidate
failures, giving a 13-vertex colourable example with safe number seven.

## A completed variant

There is a diameter-two version of the small part with the same
failures. Add the bare complete bipartite graph between two new
triples $L=\{l_i\}$ and $R=\{r_i\}$. Join $l_i$ to $x_i$ and to
every $P_j$ for $j\ne i$. Join $r_i$ to $y_i$ and to every $D_j$
for $j\ne i$. All new edges are bare, as each indicated neighbourhood
in the old graph is independent and the opposite triples have
disjoint old neighbours. The bare bipartite part adds at most three
to the cap. Taking $L$ with the old red maximum and $R$ with the
old blue maximum attains this, both with and without $v$ at the
respective ranks. The earlier internal edges of the candidates
remain and all the earlier local traces still occur in every maximum.

To check completion, $v$ reaches all vertices in two steps. Each
$P_i,D_i$ sees a vertex in each of $X,Y$ and hence reaches all of
$X,Y$. Two different $P$ groups have a common $l$ and two different
$D$ groups a common $r$. The pair $P_i,D_j$ is adjacent for
$j=i+1$, shares $y_i$ for $j=i$ and shares $x_i$ otherwise. A vertex
$l_i$ reaches every $D_j$ via $R$, every $P_j$ directly or via $x_i$,
every $Y$ vertex via $x_i$, and every other $x_j$ via $P_j$.
The corresponding facts for $r_i$ follow using $L,y_i,D_j$.
This verifies all pairs. Thus no new bare edge can be added by the
no-common-neighbour rule. This completed example is colourable.

## Making every route genuine

Use the original small part without the optional completion.
Take $d\ge1$ disjoint copies of a vertex-minimal K₄-free edge-Ramsey
graph for $(3,3)$ of order $q$, deleting any edges in no triangle.
Such a seed exists by [Folkman's theorem](https://arxiv.org/abs/1207.3750).
For each core vertex $s$, put it in a private $K_{5,5}$ with nine
fresh vertices, with $s$ on the left. No two such blocks share a
vertex. The only additional edges between blocks within a core are
the original core edges. Add a single bridge from each core copy to
a vertex of $P_0$ using a fresh left-shore vertex of one of its
blocks. Here and below a fresh left-shore vertex means one of the
four left vertices different from the core vertex. All private
block edges and bridges are bare.

Optionally add $t$ disjoint copies of the triangle-free circulant on
13 vertices with differences $\pm1,\pm5$, of independence four as
proved in [Credit §2](../Folding/Credit.md). Give each a single
bridge to one of the fresh left-shore vertices. This optional parameter
only controls the ambient order. All graphs so obtained are connected
and K₄-free. Their safe number and terminal order are
$$
 C=c+5qd+4t,\qquad N=7+6r+10qd+13t-d .
$$
Indeed the extra bare blocks and circulants give the additive upper
bound. Choose every private right shore and any maximum in each
circulant, together with the earlier safe example, to attain it.
One can arrange $N>3C$ by taking $t>3r+5+5qd+d$.

Every minimal noncolourable witness lies inside an intact core.
The small signed part is colourable on all restrictions, and the
added bare edges never participate. A core is colourable once any
one of its vertices disappears, so **every** live sequence to a
colourable restriction has precisely $d$ deletions. This includes
the actual adaptive choices, independently of ties. In particular
one core gives a genuine last-step example at $d=1$.

Use the displayed signing on the small part and any good signing
on each remaining core. Every surviving private block has at least
four vertices per shore and no right-shore vertex was deleted. The
circulant has degree four. Thus for $r\ge4$ the minimum-degree
assertions follow. The same right-shore and circulant choices extend
each of the two local maxima, with or without $v$, proving the stated
independence numbers. Every maximum of $T_i$ must attain the local
maximum by the separate upper bounds. The added bridges do not touch
$v,X,Y$, so the twelve candidates and their internal edges are
unchanged, and they still hit every maximum.

## Limits and controls

On the red side, $\{y_0\}$ and $\{y_1\}$ are disjoint independent
transversals of the maxima in $T_0$. On the blue side use
$\{x_0\}$ and $\{x_1\}$. Even a fixed-side extension of $H_i$ by
one new vertex is available for $r\ge4$. Every maximum in the small
side contains $v$, since the retained $X,Y$ edges include a perfect
matching in either colour. Omitting $v$ allows at most $3r+3$ vertices.
Thus a new vertex adjacent just to $v$ suffices. Alternatively, for either side
one can simply restore every deleted core vertex using its original
private bare edges alone, keeping all old edges. The independent
contribution of each private block is still at most five. This last
construction restores all $d$ vertices even without a local
replacement at $v$.

Run the standard-library [examples.py](examples.py) for the local
checks. It uses the symmetry of each of the six groups, checks
the actual triangles, both cap and independence computations, and
all twelve candidates, including the diameter-two variant. Liveness in the enlarged family is proved
above, without substituting a small colourable example for the seed.

## Simultaneous completion and liveness

The two improvements can in fact be combined. This requires a
six-colourable Ramsey seed. Here are the existence argument and the
details needed to preserve the caps during completion.

**Seed.** Start with six independent parts and one disjoint triangle
for each triple of parts. Successively process the fifteen pairs.
In the current six-partite graph take the induced bipartite graph
$B$ on the current pair. Make the bipartite power of $B$ on words
of length $m$ in its two shores, putting an edge exactly when every
coordinate is an edge. Colouring its edges is colouring words on
the alphabet $E(B)$. By the
[Hales–Jewett theorem](https://arxiv.org/abs/0910.3926), for large
enough $m$ every two-colouring gives a monochromatic combinatorial
line. Each line gives an induced copy of $B$ with all its edges on
the line. Use constant endpoint coordinates where fixed, and each
original vertex at all variable coordinates.

For every possible line glue a copy of the current six-partite graph
to this bipartite power along that induced copy, with all vertices
in the other four parts fresh and separate. A K₄ would be inside
one attached copy, since the power is bipartite and different
attachments have no edges between their fresh vertices. Thus this
step preserves K₄-freeness. Given any final two-colouring, work
backwards, each time selecting an attached copy monochromatic across
the corresponding pair. At the end the initial triangles realise
all triples of a two-coloured complete graph on six parts, which
has a monochromatic triangle by the usual three-edges-at-a-vertex
argument. Minimise the resulting Ramsey graph by vertices and delete
bare edges to get the required seed. Its proper six-colouring survives.

**Construction.** Begin again with the completed small part at $r\ge4$.
Set $W=X\cup Y$ and $Z=\bigcup_i(P_i\cup D_i)\cup L\cup R$.
Use $d$ disjoint copies of the six-colourable seed, each of order $q$.
For each seed vertex $s$ take a private bare $K_{k,k}$ with $s$
on the left, where $k=|Z|+2$. The other left vertices are one
$h_{s,u}$ per $u\in Z$ and one extra vertex $e_s$. Call the right
shore $B_s$.

* Give $s$ a single contact in $W$ by its proper six-colouring.
  Give every member of $B_s$ the same two contacts $x_a,y_b$ in
  $W$, red at $x_a$ and blue at $y_b$, where $a,b\in\{0,1\}$.
  Choose them to avoid the contact of $s$. These two labels can
  depend on $s$.
* Join $h_{s,u}$ to $u$ and to a vertex of $W$ avoiding $x_a,y_b$
  and all neighbours of $u$ in $W$. This is possible since $u$ has
  at most two neighbours there. Give $e_s$ the single contact $x_2$
  in $W$. Choose one such extra vertex $e_*$ and make it adjacent
  to *all* the right shores.
* Optionally include $t$ copies of the same 13-vertex circulant.
  Fix one block $s_0$, choosing its labels $x_0,y_0$ by relabelling
  the seed colours first. In each circulant take the independent
  set $I=\{0,2,4,6\}$. Each vertex of $I$ sees $x_0,y_0$ in red
  and blue respectively, and is joined to $e_*$ and every
  $h_{s_0,u}$. Attach the vertices $1,3,5,7$ to $x_1$, the vertices
  $8,10,12$ to $x_2$, and $9,11$ to $y_1$. Each list is independent.

Besides the original triangles and those internal to the seeds, the
only triangles are on the displayed two contacts of each right-shore
or $I$ vertex. Indeed no two adjacent left or circulant vertices
share a contact. The contacts of each helper avoid those of its
old neighbour and its adjacent right-shore and $I$ vertices.
The only edges between different private blocks, apart from seed
edges, are those at $e_*$, whose $x_2$ is absent from the right
contacts. This also checks that all new triangles are split, no K₄
is created, and the private and circulant edges stay bare.

The cap and terminal order are now
$$
 C=c+3+kqd+4t,\qquad
 N=13+6r+2kqd+13t-d.
$$
For the cap upper bound use the old cap and the new bare blocks.
For equality extend each of the two old side maxima through $v$
by all right shores and the specified sets $I$. The new contacts
have been coloured so that these independent sets survive on their
respective sides when the seeds are restricted to a colourable
remainder. They are also safe in the whole host, since they omit
the seed vertices and every added triangle meets at most two of
their members. One gets $N>3C$ whenever $t>8+3r+kqd+d$.

Finally add bare edges between pairs without common neighbours
until every pair is at distance at most two. No edge at $v$ can be
added since every new vertex sees $W$. Neither of the two certified
maximum sets loses independence. Every pair inside each already
has distance at most two, for the following reasons.

* Old pairs have this property by the completed small construction.
* Right-shore and $I$ vertices share $e_*$. Each reaches $v,X,Y$
  through its two contacts and the complete bipartite link.
* For $u\in Z$ use $h_{s,u}$ to reach a right-shore vertex of
  block $s$, or $h_{s_0,u}$ for a vertex in $I$.

These distance statements concern the host before any deletion.
New bare edges preserve the marked graph. All minimal witnesses
remain confined to intact seeds since the other marked edges have
a good signing, regardless of seed signs. Thus every route again
loses one vertex per seed. The same maxima certify both exact
terminal caps, and omitting $v$ certifies the two remainder ranks.
Minimum degrees can only increase during completion. All old
witnesses to non-independence of the named candidates persist,
because $v$ gets no new neighbour and the candidate sets can only
grow. Their projections to the small part remain distinct, since
that part was already completed. This proves the claimed obstruction
even with completion and liveness imposed together. As before, all
deleted vertices can be restored by their private bare block edges
alone. There is no assertion of a first failure.

The Hales–Jewett construction is an existence proof. The finite
controls above concern the explicit small parts.
