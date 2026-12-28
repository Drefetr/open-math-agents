# A fixed-side repair at a common root, and the one-bare-edge remainder

There is a direct way around failed tests on $T$. It uses maxima of
the **whole** side. All incidences and bare edges here are ambient,
restricted to $F$. We use $C\ge4$ and $b=C-1$.

## 1. No bare spoke and a bipartite link

Suppose $v$ has no bare neighbour in $F$ and its host link in
$F$ is bipartite with shores $R,B$. Keep the good signing away
from $v$ and give the spokes to $R$ red, the others blue. Every
triangle at $v$ splits. Write $H$ for the red side. Then
$$
                          \{v\}\cup B
$$
is an independent transversal of the independent $C$-sets of $H$.
It is independent since $B$ is host-independent and its spokes
are blue. If a side-independent $C$-set avoids it, adjoining $v$
breaks no bare constraint and creates no triangle, since all used
neighbours of $v$ lie in $R$. This contradicts the ambient cap.

Add a new vertex with exactly this neighbourhood. This preserves
triangle-freeness and the cap. Exchange the colours for the blue
side. If the old signing already has these shores, **both sides
extend with all their old edges fixed**. The proof works at
arbitrary degree, without minimum degree, a criticality assumption,
or a bound on a Ramsey difference.

For a common degree-three root with no bare neighbour, either some
signing lowers a degree to at most two, or [Rigidity §1](Rigidity.md)
puts the **actual** signing into precisely this situation. Thus
**the all-marked common-root case is repaired when no signing
lowers the degree**. The proof tolerates simultaneous failure of
every proposed candidate at the smaller rank. In particular it
works on [the forced-sign examples](Forced.md).

## 2. Exactly one bare neighbour

If neither degree can be reduced and $W$ is nonempty, the only
remaining case has a single bare neighbour $p$ and a four-cycle
link on $R=\{r_1,r_2\}$ and $B=\{s_1,s_2\}$, with alternating
edge colours. Index it so $r_i s_i$ are blue. The red edges are
$r_1s_2,r_2s_1$. There are no contacts of $p$ with $R\cup B$.
All four vertices have at least eight remaining marked neighbours
by [Rigidity](Rigidity.md). Put
$$
 P=F\setminus(\{p,v\}\cup R\cup B),\qquad J=H[P].
$$
The letter $H$ again denotes the red side. All results below apply
also to the blue side with the indexing changed.

A more general rule works whenever the two shores are host-independent,
$v$ has only one old bare neighbour, and all spokes into each shore
have its named colour. Write $N_H(S)$ for the union of the open
neighbourhoods of members of $S$. Choose independent subsets
$L_R,L_B$ of $J$ such that
$$
 L_R\cap N_H(\{p\}\cup R)=\varnothing,\qquad
 L_B\cap N_H(\{p\}\cup B)=\varnothing .
$$
Overlap of the two sets is allowed. Remove $v$ and add two **nonadjacent**
vertices with neighbourhoods
$$
                    \{p\}\cup R\cup L_R,\qquad
                    \{p\}\cup B\cup L_B .
$$
Both neighbourhoods are independent. An independent set using just
one new vertex can use $v$ instead in the corresponding signing
of the old root. The signs off $v$ are fixed. An independent set
using both new vertices has its old part in $P\setminus(L_R\cup L_B)$.
Hence the construction repairs **if and only if**
$$
                   \alpha(J-(L_R\cup L_B))\le b-1.             \tag{1}
$$
Taking both sets empty already handles $\alpha(J)<b$. Also
$\alpha(J)\le b$ by adding $v$. In particular failure forces
$\alpha(J)=b$ simultaneously on both signs. This is a common set
of $N-6$ vertices, smaller than the two order-$N-4$ remainders.

Each $w\in R\cup B$ gives an independent transversal
$D'_w=N_H(w)\cap P$ of the $b$-sets of $J$. Indeed an avoiding set
would gain both $v,w$ safely. There is no common neighbour in $P$,
and the independent set plus $w$ is side-independent. Consequently
in a failure **each** $D'_w$ contains a member of
$$
 P\cap\bigl(N_H(p)\cup(N_H(R)\cap N_H(B))\bigr).             \tag{2}
$$
Otherwise partition $D'_w$ between the two allowed sets and apply
(1). In fact there must be a maximum of $J$ hitting $D'_w$ only
inside (2), by partitioning its usable part. This holds for every
independent transversal of $J$ in place of $D'_w$.

There are further constraints from the next trace. In the alternating
four-cycle case $H-\{v,p\}$ must have independence $C$ in an
unrestricted failure. Otherwise this graph of order $N-2$ at cap
$b$ gains three vertices by the [edge merge](../Traces/Live.md).
Every such $C$-set must meet both shores, since missing either
allows $v$ safely. The red matching then leaves precisely one
blue pair $r_i,s_i$, together with an independent $(b-1)$-set of
$J$ avoiding $D'_{r_i}\cup D'_{s_i}$. Thus for at least one $i$,
$$
          \alpha(J-(D'_{r_i}\cup D'_{s_i}))=b-1 .
$$
Each single row already gives the upper bound.

Finally neither marked spoke can pass the star test, by the lift
in [Transversals §4](Transversals.md) and the hypothesis on
recolouring. The pair union for the two marked neighbours in $H$
also fails independence. It contains both of their $Q$ sets,
since the red matching covers the opposite shore. This is one
reason to carry (1) and the lower traces independently of the
tests on $T$.

## 3. Scope

With a common degree-three vertex, the choice of a better signing
may reduce the problem to degree two. It does not thereby pay
the debt. If no such reduction is possible, the preceding proofs
leave the one-bare alternating four-cycle subject to (1)–(2), or
three old bare spokes. They do not exclude either case. They also
do not cover a root of degree three on only one side, a situation
in which the two single-side tests remain valid. For an initial
debt greater than one this repair gains one vertex. Reapplication
requires fresh hypotheses.

## 4. Removing the no-recolouring condition in the all-marked case

In fact there is just **one signed link pattern** left by the
following two repairs when $v$ has six old neighbours, all marked.
Here the signing off $v$ is fixed throughout. Interchange the two
colours as necessary. A failure requires a link consisting of
$$
 \text{red } xa,\ by,\ cd,\qquad
 \text{blue } xb,\ xc,\ ya,\ yd
$$
up to relabelling. Equivalently, the red matching connects the
opposite leaves to the two blue star centres and pairs the two
remaining leaves across the stars. This case is reduced to degree
two, with new red spokes to $x,y$. It is **not** asserted impossible.

**First repair.** The condition in §1 can be weakened. Let $E$ be
the set of endpoints of the blue edges of the link $L=G[W]$.
It suffices that **the whole induced host graph $L[E]$ is
bipartite**. Take its two shores, discard $v$ and add two adjacent
vertices, each joined to one shore. Their neighbourhoods are
independent in the old red side and disjoint. Any independent
$C$-set in the red side off $v$ must contain a blue link edge,
since otherwise it gains $v$ safely. Thus it meets both shores.
This gives a triangle-free graph of order $N+1$ and cap $C$.
This argument also works with any number of old neighbours when
there are no old bare spokes.

**Second repair.** Two size-two covers of the blue link edges
differing by one vertex each give red restrictions of order $N-3$
at cap $b$. Remove $v$ and the cover. Every surviving red-independent
set extends safely by $v$. If the exchanged vertices have different
red contacts on the common retained part, the
[four-cycle construction](../Folding/Critical.md) repairs.

**Classification.** Failure of the first repair for both colours
requires both endpoint sets to induce an odd cycle, hence to have
size at least five. The link contains a pentagon, necessarily
induced. The sixth vertex sees at most two nonconsecutive cycle
vertices by triangle-freeness. Hence there are at most seven edges.
Each colour has at least three.

If a colour, say blue, has three edges covering exactly five
vertices, its graph there consists of a two-edge path and a
disjoint edge. These five vertices induce a pentagon in the
host link. Cover blue by the centre of the path and either end of
the disjoint edge. The two ends have different red contacts to
the two path endpoints, which are retained. This is the second
repair. If a colour covers exactly five vertices with four edges,
the other has at most three. It cannot cover six since its three
edges would be a perfect matching and at least two would have
to lie inside those five, where only one edge remains. This
again gives the preceding exchange. Larger counts are impossible.

Both colours must now cover all six. With three edges each, two
perfect matchings give a bipartite union. Thus the link has seven
edges, a perfect matching in one colour and four edges in the
other. It consists of an $x,y$ path of length three and two of
length two with disjoint interiors. In a perfect matching the
two single internal vertices of the short paths must match
different hubs. This forces the middle edge of the long path,
giving exactly the displayed pattern.

The pattern does permit a three-three signing at $v$. For instance
use red spokes to $x,y,c$ and blue to $a,b,d$. Here $x,y,c$
contains no red edge and $a,b,d$ contains no blue edge.
Using only $x,y$ for red instead covers every blue edge, and the
red residual at cap $b$ has order $N-3$. Hence a failure in this
configuration forces $M_3(C)-M_3(C-1)=3$ by the edge merge.

[classify.py](classify.py) checks all 75,243 triangle-free links
with fixed labelled three-three spokes compatible with a good
signing. The first repair applies in 74,667 cases and the exchange
in another 504. All remaining 72 have the displayed pattern. These
are combinatorial counts of link patterns, without any assumption
on which extend to extremal hosts.

## 5. Uniform consequence and the remaining traces

The proof of §4 uses no assumption on the starting spoke degrees
or colours, except that $v$ has six old neighbours and no old
bare one. Thus in an unrestricted one-step failure **every old
vertex without old bare contacts has at least six old marked
neighbours**. Indeed with fewer than six the only nonbipartite
possibility is a pentagon, where both colours cannot cover every
vertex since each would need at least three edges. At exactly six
the unique exceptional pattern of §4 is necessary for **every**
good signing off the vertex that extends. In particular a first
failure admitting such a vertex would require the ordinary gap
three, without assuming any estimate for that gap.

Even the exceptional pattern has restrictions involving both sets
of maxima. In the first repair it suffices to use any subset of
the blue edges such that each red-independent $C$-set off $v$
contains at least one of the chosen edges. Hence for either long-path
edge $xc$ or $yd$ there must be a red-independent $C$-set off $v$
containing that edge and **no other** blue link edge. Dropping
either one leaves bipartite endpoint support. Likewise, for every
one of $xa,by,cd$ there must be a blue-independent $C$-set off
$v$ containing it and no other red link edge. Dropping one edge
of the matching leaves at most four endpoints.

More precisely every partition of $W$ into two red-independent
sets must have a red-independent $C$-set off $v$ whose trace
is contained in one part. Otherwise the two parts themselves
provide the two adjacent new vertices. For the partitions
$xyc\mid abd$ and $xyd\mid abc$ this requires traces $xc$ or
$xyc$, and $yd$ or $xyd$, respectively. Here a string denotes
the set of its displayed vertices. There are symmetric tests for
blue-independent partitions. The endpoint supports alone cannot
tell whether all these demands can hold on one common exterior.
