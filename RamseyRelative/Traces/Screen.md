# Charging only the missing colour in an anchor split

This links the two terminal graphs to the paid walk. It strengthens
the anchor test on a common remainder in [Gluing §3](../Gluing.md).
It works at every cap without smaller-cap induction.

Let $n=|F|+d$, $d=k+1$, $D=V\setminus F$ and $M=M_3$. Take any
ambient-safe set $X$ of size $1\le j\le C$. It may use both old and
deleted vertices. Set $u=|X\cap F|$. From $F\setminus X$ discard
the $b$ vertices that cannot extend $X$ singly, leaving $P$. Put
a conflict $yz$ on $P$ for every host edge with a common neighbour
in $X$. Write $L$ for this conflict graph. Every such edge is marked,
so the two actual sides partition its edges.

Start with either $H_i[P]$. Add edges of $L$ as desired while preserving
triangle-freeness, to obtain $K_i$. For example scan the missing
conflicts in any order, adding an edge whenever its ends have no
current common neighbour. The other sign may make its own choices.
Define

$$
 \tau_i=\text{minimum vertex-cover size of }L\setminus E(K_i),
 \qquad \tau=\min(\tau_0,\tau_1).
$$

Only edges absent from the chosen graph are charged. For sufficiency
one can use any explicit cover. One can further replace $\tau_i$ by
the least size of a subset of $P$ meeting every independent
$(C-j+1)$-set in $K_i$. This trace parameter is no larger, as follows
from the proof below.

## Rank drop and gluing

Removing the cover from $K_i$ leaves independence at most $C-j$.
An independent set there is independent in the original side and
therefore ambient-safe. It contains no conflict. Single-vertex
compatibility excludes bare edges into $X$ and triangles meeting $X$
twice. The conflict check excludes triangles meeting $X$ once.
Consequently it can be united with $X$ inside the host. The variant
hitting all independent $(C-j+1)$-sets gives the rank bound directly.

Thus $M(C-j)\ge |F|-u-b-\tau$. Use the matching construction in
[Live.md](Live.md) at budgets $C-j$ and $j$, padding with edges when
needed. This proves **full restoration** whenever

$$
            d+u+b+\tau\le M(j)+\min(j,C-j).                   \tag{1}
$$

An explicit lower construction may replace $M(j)$. The empty block
at $j=C$ gives only a tautological test. For $X=D$ safe and
$d\le C/2$, (1) reduces to $b+\tau\le M(d)$. In particular
$b+\tau\le 3d-1$ suffices by repeated two-block gluing at budget one.
This condition charges actual conflicts across the whole batch,
without a disjointness assumption on the different links.

At a hypothetical counterexample of order $M(C)+1$, every choice of
$X$ and every admissible completion must satisfy

$$
      u+b+\tau\ \ge\ M(C)+1-d-M(C-j).                         \tag{2}
$$

Using the full conflict cover on the entire host, as in
[Contact.md](../Contact.md), gives a different test with smaller-cap
induction. Here the deletion loss is on the left of (1), but opposite
colours may have very few missing conflicts and no induction is needed.

## Single root and a stronger width debit

For $x\in D$ take $X=\{x\}$. Let $U,W$ be its bare and marked
neighbours in $F$, with sizes $b_x,m_x$. Then $L$ is the link on
$W$ with isolated vertices added. Since $G$ is K₄-free, $G[W]$ is
triangle-free. On side $i$ simultaneously add **every** link edge
whose ends have no common neighbour in $H_i[F\setminus U]$. A
triangle with two or more added edges would be in $G[W]$. A triangle
with just one is excluded by the test. Therefore the residual opposite
edges $R_{xi}$ are exactly the missing link edges with a common
side-$i$ neighbour outside $W\cup U$. Neither $W$ nor $U$ can
contain such a witness. This is the unique largest allowed completion
using just link edges.

Let $a_{xi}=\alpha((W,R_{xi}))$, counting isolated vertices.
Covering all residual edges costs $m_x-a_{xi}$. Put
$\rho=(|F|-M(C-1))_+$. The rank drop gives, for both signs,

$$
             b_x+m_x-a_{xi}\ge \rho.
$$

With the notation of [Gluing (6)](../Gluing.md), the same paid route
therefore satisfies

$$
 \frac{p+2\gamma}{2}
   = w_D+\sum_{x\in D}(2b_x+m_x)
   \ \ge\ w_D+d\rho+\sum_{x\in D}(b_x+\max_i a_{xi}).         \tag{3}
$$

Here $p$ is payment, $\gamma$ marked credit, and $w_D$ counts marked
edges within $D$ once and bare ones twice. The maximum in (3) is
taken **per root**. We used separate necessary inequalities and make
no assertion that the corresponding completions coexist. The earlier
term $\alpha(G[W])$ can only be smaller. In the cone on a nonempty
triangle-free graph with no other vertices, the remainder is the link
itself and both residual edge sets are empty. This exhibits a strict
increase of the term, on a colourable example.

## An actual extension from the cleaned link

Restore $U$ in the completed old graph, with its original side
incidences. No vertex in $U$ sees $W$, so the completion stays
triangle-free. For any independent $C$-set avoiding $U$, its
intersection with $W$ must contain an edge of $R_{xi}$, since otherwise
$x$ extends this ambient-safe set. Hence **any independent vertex
cover of $R_{xi}$ in the completed side on $W$** gives an extension
by $x$, taking that cover together with $U$ as its neighbourhood.
More precisely one needs only to hit the indicated traces.

There is an important limitation. An independent cover of **all**
residual edges also gives a good signing after restoring $x$.
Transfer each newly added link edge to colour $i$ and give the
spokes to the cover colour $i$, the other marked spokes the
opposite colour. Triangle-freeness of the completed side and the
cover condition verify the signing. Thus the full-cover shortcut
cannot apply at a genuine final noncolourable step. The smaller
family of top traces, the rank estimate (1), and extensions using
other neighbours do not have this limitation.

For example if the residual edges form a star, its centre suffices.
In a one-deletion failure on both sides at least two disjoint residual
edges are necessary on each side. A triangle-free family of pairwise
intersecting edges is a star. Furthermore for every vertex $v$ in
the completed side, its neighbourhood in $W$ is independent, so
there must be a residual edge avoiding that neighbourhood. In particular
no single vertex can witness all residual edges by common adjacency.
These are restrictions on a failed **one-step** repair. Apply the
batch rule of [Joint.md](Joint.md) before making several such edits
to overlapping links.

[screen.py](screen.py) checks the simultaneous link completion, rank
drop and top-trace condition on all 958 labelled K₄-free five-vertex
hosts at a designated root, with 4,176 good signed directions in total.
