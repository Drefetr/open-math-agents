# Forcing both shores on one side of a veto

The deleted pentagon supplies two different ways of forcing the
**same** shore. This lets the opening include the shore itself.
In particular neither shore can be a singleton, or even connected
by joint relay tests. The proof constructs a smaller-cap graph if
the condition fails. It uses the actual remainder throughout.

## 1. Setup and the two-site test

Use the five-point case of [RelayRecovery §4](RelayRecovery.md).
In a four-clique-free graph $G$ of safe cap $C=c+1$ let the deleted
induced cycle be $F=(i,z,j,e,d)$ in cyclic order. All edges at $i,j$
are bare, meaning in no triangle. Safety excludes bare edges and
triangles. On $R=G-F$ assume

* order $M(c)$ and **ambient** safe rank $c$, with comparison at $c$,
* $X=N_G(i)-F$ and $Y=N_G(j)-F$ nonempty, disjoint and completely
  joined by bare edges.

These are exactly the relevant consequences of that deletion.
Use ambient safety in $G$ everywhere until checking the output.
Every size-$c$ safe $T$ in $R$ hits exactly one shore, since missing
both would permit $i,j$ together. Write $v$ available if $T+v$
is safe in $G$. Exactly one of $i,j$ is available. Availability of
$d$ forces $i$, since $d,j$ could otherwise return together.
Likewise $e$ forces $j$. At most one of $d,e,z$ is available,
since $z$ is nonadjacent to $d,e$ and the other two force opposite
choices. This works even if $de$ has a tip.

Open **any** nonempty independent $P$ in $R$, leaving $W=R-P$.
Allow neighbours of the deleted terminals in $P$. Require a tree
on $P$ with one safe row in $W$ per edge testing both endpoints
as in [ShoreAlternatives §1](ShoreAlternatives.md), now using
ambient blockers wholly in $W$. Thus each bare neighbour is pinned
as an induced row isolate, and each opposite triangle pair is
included or has a pinned endpoint. A singleton needs no tests.

Put $D_v=N_G(v)\cap W$ for $v\in F$. Choose disjoint independent
sets $A,B$ in $W$, each disjoint from and anticomplete to
$\bigcup_v D_v$. Edges between $A$ and $B$ are allowed.
For $Q=A,B$ let $K_Q$ consist of the terminals available on
**some** size-$c$ safe $T\subseteq W-Q$. Different terminals can
use different maxima.

For every ordered pair of distinct terminals $u,v$ with disjoint
$D_u,D_v$ we have
$$
                      u\in K_A\quad\text{or}\quad v\in K_B.       \tag{1}
$$
Indeed keep $G[W]$, install the tree sites and add two sites on
$D_u\cup A,D_v\cup B$ joined by a bare edge. All other site pairs
are nonadjacent. Neighbourhoods are ambient safe by four-clique
exclusion and their common tip. Thus the rows are safe, the graph
has no four-clique, and no originally bare exterior edge gains a
tip. An output safe selection has ambient safe exterior part.
Selecting $r>0$ tree sites permits at least $r+1$ simultaneous
relay returns by the forest count. At most one joined site can
occur, so this pays the whole selection at cap $c$.
Otherwise an excess needs exactly one joined site and $c$ exterior
points. Its veto points are pinned. Every original bare contact
of its terminal into $W$ stays isolated in the row and every
opposite triangle pair is tested. Hence the corresponding terminal
is available. No relay needs to return with that terminal.
Failure of (1) therefore gives order $M(c)+1$ at cap $c$.

## 2. One allocation with two maxima

The disjoint pairs include
$$
                  ij,\quad iz,\quad jz,\quad id,\quad je.
$$
The first uses disjoint shores, the others bare edges. Add $de$
whenever $D_d\cap D_e=\varnothing$, in particular if $de$ is bare.

**Theorem.** At least one of $K_A,K_B$ contains both $i,j$.
More precisely, if $j\notin K_A$, then
$$
                   \{i,j,z,e\}\subseteq K_B.
$$
Indeed $e\notin K_A$ as well. Apply (1) from $j$ to $i,z,e$
and from $e$ to $j$. If $D_d,D_e$ are disjoint, apply it also
from $e$ to $d$, giving all five. Exchange $i,j$ and $d,e$ for
the other orientation. If neither $i$ nor $j$ occurs on the
first side, the second gets all five even without the extra edge.

Thus one common veto permits maxima hitting opposite shores.
In the all-five conclusion at least **three distinct** maxima
avoid the same veto and $P$, witnessing $d,e,z$ separately.
In particular this holds against every proper two-colouring of
any bipartite set in the permitted region whenever one colour
precludes both shores individually. The weaker two-maximum
conclusion always holds.

For an independent veto pool $Z$ in the permitted region one
can state this without choosing a colouring. Take the unions
$$
                 (T_i\cup T_j)\cap Z
$$
over all pairs of maxima in $W$ permitting $i,j$ respectively.
Every two-colouring has one of these unions contained in one
colour. If the minimum union size is $r\ge1$, there must be at
least $2^{r-1}$ distinct unions by random colouring. This counts
combined traces rather than separately counting the two lists.

## 3. A physical separation on each shore

With empty vetoes every admissible $P$ can be avoided by a
maximum hitting $X$ and by another hitting $Y$. Thus no such
$P$ contains even one whole shore. More generally take any
independent extension of a shore in $R$ and draw edges whenever
a safe ambient row outside the extension tests both endpoints
with all blockers in $R$ outside the extension. No component
contains the whole shore. Otherwise open just that component.
The tests remain valid since there are no edges to the restored
labels. This also rules out paths through arbitrary additional
independent relays connecting all the shore points.

In particular partition $X$ into components using just $X$ as
the extension. There are at least two. For every two points
$x,x'$ in different components there is a path
$$
                    x-a-b-x'
$$
with $a,b$ outside **both** shores in $R$. Otherwise the union
of their two neighbourhoods in $R$ is a joint row. Indeed
each neighbourhood is safe, all its bare contacts are isolated,
and without a cross edge their union preserves these properties.
Any cross edge involving $Y$ is impossible since its endpoint
there belongs to both neighbourhoods as a bare contact.
The same holds on $Y$. Thus both complete-join shores must
sustain external paths across every pair of different components,
even though their common bare neighbours provide none of them.

For example in the private-pair control of
[RemotePentagons §3](RemotePentagons.md) the shores are singletons.
The resulting one-vertex gain works directly on its remainder
regardless of how many guards are attached. It is below the
comparison order. [Checks](pentagon_vetoes.py) test the installation
and the availability implications, including the missing $de$ test.

This excludes connected shores at the tight deletion. The argument
does not show that a whole shore can always be connected, or force
a veto eliminating opposite choices on its two sides.
