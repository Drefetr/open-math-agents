# Odd cycles on three common safe sets, with disjoint sources

[CriticalCycles](CriticalCycles.md) counts pairs of requests, but
different requests can use the same path. Here we get disjointness
even for the full cliques supplying the edges. We change the witnesses
to **three** disjoint original safe sets fixed once after the common
deletion. There is no requirement that these are erasure witnesses.

At a least failing cap $C$, after any prescribed deletion of up to
$c_0 C^{4/3}/\log C$ points for a sufficiently small absolute $c_0>0$,
one can fix three such sets $A,B,X$ so that every projection specified
below contains
$$
                  \Omega(C^{1/3}/\log C)
$$
odd cycles with pairwise vertex-disjoint supports. Each uses at most
five vertices of $X$, **including the sources**. All cycles have
length $O(C^{1/3}\log C)$. The assertion holds for large $C$.
The finite theorem has a tradeoff in place of five.

## 1. Finite test and the role of the third set

Freeze the original bare edges and triangles in a graph of safe
rank at most $C$. Fix disjoint safe sets $A,B,X$. Put
$$
                 D=2C-|A|-|B|,\qquad m=|X|.
$$
For every conflict in their union pick one of its edges as follows.

* Inside $A\cup B$ pick a crossing edge.
* With one vertex of $X$ pick any edge to it.
* With two vertices of $X$ pick their pair.

The rules are possible by safety. Keep a source conflict for every
picked edge, also when suppressing parallel edges. A support is the
union of the source conflicts of the cycle edges. Every exterior
point of a support lies on the cycle itself. Any two-colourable
induced subgraph of the projection splits its vertices into two
original safe sets, so has at most $2C$ vertices. Here and below
a projection may keep an edge even if its source is no longer
wholly present in the induced subgraph.

**Theorem.** For an integer $r\ge1$, if
$$
                           m>D^{1+1/r},                             \tag{1}
$$
every projection contains an odd cycle with at most $2r+1$ vertices
of $X$. In particular every set of $u$ base and $v$ exterior
vertices hitting the supports of all such cycles satisfies
$$
                       m-v\le (D+u)^{1+1/r}.                       \tag{2}
$$
This follows by discarding the hit vertices and their incident
source conflicts and using the same choices for the others. The
bound holds even if a transversal hits only third vertices of
triangles. It holds for a transversal of the cycles as well.

**Proof.** The base projection on $A\cup B$ is bipartite. In each
connected component its two colours may be reversed independently.
For each pair of contacts from $X$ into the same component, impose
the parity on the two exterior colours that permits both contacts
to be bichromatic. Equal base shores require equal exterior
colours, different shores require different colours. Include loops
and parallel requirements. A projected edge within $X$ requires
different colours. Call this signed multigraph $J$.

For $Y\subseteq X$, consistency of $J[Y]$ is equivalent to
two-colourability of the projection on $A\cup B\cup Y$. Indeed
every contacted component then receives a consistent reversal
from any one contact. Consequently every consistent subset has
size at most $D$. An inconsistent cycle (sum of parities odd)
of length $s$ lifts to an odd closed walk using at most $s$
exterior points. For a requirement through a component take the
two contacts and a path between their base ends. The walk contains
a simple odd cycle by splitting at repeated vertices. A loop and
a pair of contradictory parallel requirements count as cycles of
length one and two.

Suppose no inconsistent cycle of length at most $2r+1$ exists.
In every induced remainder, every radius-$r$ ball is consistent.
Propagate colours along a shortest-path tree. A violated edge,
including a loop, closes an inconsistent walk of length at most
$2r+1$ through the root, which splits to an inconsistent cycle
within the same bound. Thus each ball has order at most $D$.
If $D=0$ this already forces $m=0$. Otherwise from any root there
is some $0\le j<r$ with
$$
                    |B_{j+1}|\le D^{1/r}|B_j|
$$
by multiplication. Keep $B_j$ and remove $B_{j+1}$, continuing
on the remainder. No edge joins two kept balls, so they give a
consistent set of size at least $m/D^{1/r}$. This proves (1).

The argument also applies if the base is merely bipartite in a
given projection. In particular we can retain extra base edges
from sources whose third point has been temporarily set aside.

## 2. Short paths and disjoint whole sources

Take a positive integer $h$ such that
$$
                         m-h>(D+2h)^{1+1/r}.                        \tag{3}
$$
Write $b=|A|+|B|>0$ and choose a positive integer $s$ with
$(1+h/b)^s>b$. Then one can greedily pack at least
$$
           \left\lceil\frac{h}{2(2r+1)(2s+2)}\right\rceil          \tag{4}
$$
cycles of length at most $(2r+1)(2s+2)$ as in §1 with disjoint
supports. One may even change all projection choices between
rounds. For a common projection keep the original choice per
source and ignore sources already touched.

At the start of each round permanently discard all previously
used supports. Continue while fewer than $h$ vertices have been
discarded. Form a projection afresh from the remaining sources.
In its base graph temporarily set aside at most $h$ further
vertices to make every remaining component have diameter at most
$2s$. To do this, in each current remainder take balls about any
point until $|B_{j+1}|\le(1+h/b)|B_j|$ with $j<s$. Keep $B_j$
as a component, set its outer layer aside and process the rest.
The kept balls have internal radius at most $s$, with no edges
between them. The total number set aside is at most $h$ by
charging the disjoint kept balls.

Take the induced projection on the retained vertices. **Keep the
projected edges whose ends survive, even if a third point was set
aside.** This preserves the short paths. Two independent colour
classes are still safe. The new allowance is at most $D+2h$ and
at least $m-h$ exterior vertices remain. By (3) the signed graph
has an inconsistent cycle of length at most $2r+1$. Lifting costs
at most $2s+2$ edges per step. Each edge of the simple odd cycle
requires at most one further point to restore its source, possibly
from the temporary outer layers. These points are available since
the projection was built after **permanent** deletions. Charge
them all before the next round. The charge per round is at most
twice the length bound, proving (4).

## 3. Choosing all three sets by Ramsey order

Suppose $C$ is the least failure of comparison with triangle-free
Ramsey order $M(C)$, in a four-clique-free graph of order greater
than $M(C)$ and rank $C$. Delete $k$ prescribed vertices and
take three successive intrinsic maxima, removing each before
choosing the next. Intrinsic safety implies original safety.
For each positive deficit $d$ smaller-cap comparison gives
$$
            M(d)\le M(C)-M(C-d)<k+2C .
$$
The first inequality uses disjoint union. Put
$u=\max\{j\ge0:M(j)<k+2C\}$. Thus $D\le2u$ and $m\ge C-u$.
If
$$
                  C-u-h>(2u+2h)^{1+1/r},                           \tag{5}
$$
(4) applies to this one triple. Conversely if no such supported
packing exists on **any** triple in the remainder, (5) is a
smaller-cap contradiction, with no need to compare conditional
maximizers from different graphs.

For fixed $r>1$, take $h=\lfloor\delta C^{r/(r+1)}\rfloor$
with $\delta>0$ sufficiently small. By
[Ramsey growth as in RankLoss](RankLoss.md),
$k\le c_r C^{2r/(r+1)}/\log C$ ensures $u\le h$ for small
enough $c_r>0$ and large $C$, since $M(h)$ exceeds $k+2C$.
Then (5) holds. One may take $s=O_r(C^{1/(r+1)}\log C)$.
Thus the packing size is
$\Omega_r(C^{(r-1)/(r+1)}/\log C)$. The introduction uses $r=2$.
For $k=O(C)$, (2) alone gives a transversal cost
$\Omega(C^{2/3})$ for the five-exterior cycles, since then
$D=O(\sqrt{C\log C})$.

## 4. Scope of the obstruction

For each fixed projection all these certificates occur together.
They can be required in the original graph after deleting, for
example, both near-maxima used to identify tip classes, with all
sources avoiding the deletion. The base sets are then newly chosen.
The theorem does not require the same cycles for different projections.

The restriction on the number of exterior points is substantive.
Subdivide every edge of a five-cycle twice, retaining the
five old vertices as $X$. The ten subdivision vertices split into
the two base shores along their five disjoint edges. The resulting
15-cycle has rank seven, $D=4$, and its only odd cycle uses all
five exterior vertices. This example does not attain (1) at $r=2$.
It shows why a one-exterior obstruction need not be available merely
from $m>D$.

Finally even an odd cycle with disjointly recorded sources need
not forbid a different colouring of the actual cliques. A projected
triangle edge imposes a stronger condition than the triangle itself.
For instance take a triangle on $a,b,x$ and add a bare path
of length four from $a$ to $x$, with three fresh interior
vertices. Put $x$ alone in $X$ and split the other path points by
alternation, putting $b$ opposite $a$. This satisfies the actual conflicts. Projecting
the triangle onto $ax$ closes a five-cycle. This is the remaining
quantifier issue for turning the packing into a profitable repair.

## 5. A complementary result keeping the erasure witnesses

For the actual erasure comparison of
[CriticalCycles, §4](CriticalCycles.md), the alternating path
itself does **not** need closest witnesses. Choose one witness
$S_{xy}$ once for each original edge, using the same set at both
ends. All the path comparisons there hold for this fixed bank.
The strict Hall conclusion still used the closest-pair assumption.

Indeed take any two witnesses $S,T$ at $xy,xz$ with $yz$ absent.
As before let $B=S\cap T,L=S-T,R=T-S$. Every conflict inside
$S$ contains $xy$, every one inside $T$ contains $xz$, so these
lists are disjoint. Choose one root per listed conflict in its
own difference, giving $P_L,P_R$. Project each remaining conflict
in the union to any mixed pair. There is a perfect matching since
an independent set of size $|L|+1$ in the projection together
with $B-\{x\}$ would violate the cap. From $P_L$ follow matching
edges to the right and nonmatching edges to the left. The reached
sets $U,V$ on the respective sides correspond by the matching.
If $V$ misses $P_R$, the set
$$
                          B\cup(L-U)\cup V
$$
is originally safe. All left exceptions lost a root, all right
exceptions miss a root, and no projected edge goes from $V$ to
$L-U$. Its size is $C+1$, impossible. Thus for every matching
there is a root-to-root alternating path.

In particular after prescribing $Z$ and taking $x$ outside it,
group its $d$ neighbours outside $Z$ by the trace $S_{xy}\cap Z$.
If $p$ traces occur, at least
$$
                      d^2/(4p)-d/2
$$
unordered pairs have a path avoiding $Z$ when $d>0$. In each
group of size $a$ the link is triangle-free, giving at least
$\binom a2-a^2/4$ nonedges. Sum and use Cauchy. Equal traces
put all of $Z$ occurring in the comparison into the common part,
so the path avoids it. This gives avoidance of path vertices,
**not** of all sources. The common three-set argument above
protects the sources too, at the cost of changing the witnesses.

[Checks](three_sets.py) exercise the signed bound, finite packing
and support accounting, plus arbitrary erasure pairs.
