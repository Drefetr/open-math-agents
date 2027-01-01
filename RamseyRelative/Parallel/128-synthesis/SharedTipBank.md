# One bank of tips for many disjoint selections

Disjointness of the **selected points** and disjointness of
their **supporting tips** have different prices. By sharing
one small bank of tips we obtain more than any fixed power
of $\log C$ disjoint selections of size $C-o(C)$. Each is
intrinsically safe with just the bank present. No selection
needs a point of another selection as a tip.

The order of construction gives extra freedom on crossing
triangles. Every triangle in the selected union extends to an
induced diamond with its other tip in the bank. For triangles
spanning three layers we can prescribe separate lists of
$C^{1-o(1)}$ alternative tips **per triangle**, disjoint across
all those triangles. Sections 4–5 turn the crossing obstruction
into simultaneous exchanges over all safe mixtures of retained points.

## 1. Statement

Let $G$ be a four-clique-free graph of safe rank $C$ and order
$n>M(C)$ at the least cap of failure. A safe set contains no
triangle or bare edge (edge without a tip). Write $M(j)$ for
the maximum triangle-free order at independence at most $j$,
$M(0)=0$. Work throughout in this original graph.

For $8\le g\le\log\log C$ and $C$ sufficiently large there are
disjoint sets $S_1,\ldots,S_q$ and a bank $B$ outside their union
$U$ with
$$
 \begin{split}
  \log q&=\Theta\left(\frac{\log C}{g\log(2g)}\right),&
   |B|&=O(n/g),\\
  |S_i|&\ge (1-2/g)C,&
   s(G[S_i\cup B])&\ge |S_i| .
 \end{split}                                                       \tag{1}
$$
In fact $S_i$ itself is safe there. The maximum degree on $U$
counting only edges between layers is $O(qg^3\log C)$.

For each triangle on three layers take as its spine the edge
between the earliest two layers. It has a list in $B$ of at least
$$
                 \Omega\left(\frac C{q^3g^9(\log C)^3}\right)        \tag{2}
$$
common neighbours, with all lists disjoint. For a triangle on
two layers use the spine within one layer. It has a tip in $B$
without a disjointness guarantee. In either case the third point
of the triangle is nonadjacent to any bank tip on its spine,
by four-clique exclusion.

Thus $g=\log\log C$ works for the opening claims. Fixed $g$
gives polynomially many layers at a fixed relative loss.
The construction tolerates avoiding any prescribed set of at
most $r/8$ vertices throughout, where $r$ is defined below.
Unlike [SupportedBlocks](SupportedBlocks.md), the induced
graphs $G[S_i\cup B]$ may overlap.

## 2. Reserving witnesses while choosing layers

Use the following parameters, writing $L=\log C$:
$$
 \begin{gathered}
 l=C-\lceil C/g\rceil+1,\qquad r=n-M(l-1),\qquad
 \delta=r/(8n),\qquad h=\lfloor L/(4\log(1/\delta))\rfloor,\\
 u=\left\lceil\delta^{-h}\log\left(8\binom nl\right)\right\rceil,
 \quad p=1/(16g),\quad m=\lfloor e^{ph/4}\rfloor,\\
 a=\lceil16mC^2/r\rceil,\qquad t=\lfloor r/(16g mCa)\rfloor .
 \end{gathered}                                                    \tag{3}
$$
By [SupportedBlocks §3](SupportedBlocks.md) we have
$n=\Theta(C^2/L)$, $r=\Omega(n/g^2)$, $h=\Theta(L/\log(2g))$.
In particular $m$ dominates every fixed power of $L$ uniformly
and $m\le C^{1/1000}$ for large $C$. Also
$a=O(mg^2L)$ and $t=\Omega(C/(m^2g^5L^2))$.
Maximum degree is at most $C$ since neighbourhoods are safe.

Choose raw layers $T_1,\ldots,T_m$ of size $l$ in succession.
At stage $j$ exclude all earlier layers, the prescribed veto
and all permanently reserved points. Also make two temporary
exclusions.

1. Exclude vertices having more than $a$ neighbours in the
   earlier layers together. This costs at most $mC^2/a\le r/16$.
2. For every long internal edge of a previous layer we will
   have recorded one designated tip. Give each point weight
   equal to its number of designations, **with multiplicity**.
   Exclude weights greater than $16mC^2/r$. Again at most
   $r/16$ points are excluded since total weight is at most $mC^2$.

Use the induced graph on the available vertices. As long as the
exclusions cost at most $r/2$, [SupportedBlocks §2](SupportedBlocks.md)
supplies a safe $l$-set $T_j$ for which all internal edges with
at most $h$ tips there have a common support of size at most
$h(u-1)$. Indeed otherwise the random thinning and final deletions
in that proof give a graph of rank at most $l-1$ and order
greater than $M(l-1)$. Permanently reserve that short support.
For every other internal edge record a list of $h$ of its
available tips and designate the first. The list avoids the
current layer by triangle exclusion and all earlier layers by
construction. Do **not** reserve the long lists.

Now for each edge from $T_j$ to an earlier layer, in any order,
permanently reserve up to $t$ distinct common neighbours, taking
as many as possible. Exclude the prescribed veto, all layers
through $j$ and all points already permanently reserved. The
temporary exclusions need not apply to these reservations.
If the edge ever has a tip in a later layer, this reservation
must have reached $t$: that very future tip would otherwise
have been available and taken. This argument concerns the
actual ordered choices, with no assumption on future layers.

The total number of crossing edges processed is at most $mCa$,
so all these reservations cost at most $r/(16g)$. Also
$mC+mh u=o(r/g)$ since $\delta^{-h}\le C^{1/4}$ and
$\log\binom nl=O(CL)$. Together with the two temporary charges
and veto this is below $r/2$ at every step, as required.

## 3. Cleaning the long lists simultaneously

Call a long list trapped if all its points occur in the raw
union $V=\bigcup_j T_j$. Its designated point then occurs in a
later layer. Summing the weight bound at selection time gives
$$
                  \#\{\text{trapped lists}\}\le 16m^2C^3/r .      \tag{4}
$$
The bound counts lists even when many share a first point.
Simply treating every list as trapped would lose the estimate.

Sample each vertex outside the prescribed veto independently
with probability $p$, adding the sample to the bank along with
all permanent reservations. Remove sampled points from the layers.
For a missed list with a point outside $V$, add one such point
to the bank. For a missed trapped list, drop one endpoint of
its internal edge from its layer. All instructions can use the
original raw lists, even when another instruction makes one
redundant.

The expected extra bank size beyond reservations, divided by
$n$, is at most
$$
              p + mC^2 e^{-ph}/n = p+o(p).
$$
The expected layer loss divided by $mC$ is at most
$$
              p + 16m C^2 e^{-ph}/r = p+o(p).
$$
Here $e^{-ph}\le m^{-4}$. Minimize the **sum** of these two
normalized bills, so one outcome costs at most $3p$ in total.
This choice can also be made by conditional expectation using
the counts of missed lists before identifying repeated charges.

Finally discard points having more than $a/p$ neighbours across
layers in the raw union. There are at most $2pmC$ by the crossing
edge bound. Total layer losses are at most $5pmC$, so at least
half the layers lose at most $10pC$ points each. Keep
$q=\lfloor m/2\rfloor$ of them in order. This proves (1):
every surviving internal edge still has its bank tip, and all
costs for the bank are $O(n/g)$. No new edge has been installed.

Each earliest spine has at most $a/p$ possible later tips in
the retained union, by the degree bound at either end. Partition
its reserved list equally up to rounding among the triangles
using that spine. Different spines already have disjoint lists.
Since $tp/a=\Omega(C/(m^3g^8L^3))$, this even gives (2) with
$g^8$ in place of $g^9$.

## 4. The remaining crossing obstruction

In every $W\subseteq U$ of size at least $\eta q C$, for fixed
$\eta>0$, there are
$$
       \Omega_\eta\left(q^2 C\,\frac{\log q}{\log\log q}\right)      \tag{5}
$$
**edge-disjoint original forbidden cliques**, each crossing
layers. Each is either bare or a triangle with the additional
bank witness above. Here disjointness is for edges of the
forbidden cliques. The extra spokes to the bank are not counted
in (5). The assertion holds for every maximal packing.

To see this apply the proof of [MixedConflicts §§1–3](MixedConflicts.md)
to $N=|W|$, $d=N/C$. Use the edges of all cliques of a maximal
packing as forbidden pairs. This covers every original conflict
on $W$ by maximality, so a set avoiding these pairs is safe
in $G$ and has size at most $C$. The host is $G[W]$.
The displayed polynomial-size hypothesis in that note is not
needed here: keep $\log d$ in its entropy stop. Explicitly,
if $R=1+|E|/(Nd)=o(\log d/\log\log d)$ along a sequence,
the stopped cost proof there has $K=O(R)$, expected entropy
$O(NK\log(4K))=o(N\log d)$ and normalized mass variance
$O(K^4/C)=o(1)$ since $d\le q\le C$. The expected cost bound
and the $8C$ steps are unchanged. This would select more than
$C$ points in expectation, a contradiction. As $d=\Theta_\eta(q)$
and each packed clique contributes at most three edges, (5)
follows. All internal forbidden cliques are absent by safety.

One can also separate the case of triangles on three layers.
Write $P$ for the number of bare edges plus the number of
**distinct internal spines** of two-layer triangles in $W$,
and $T$ for the number of three-layer triangles there. Then
$$
               P+T/q\ \ge\
         \Omega_\eta\left(q^2 C\,\frac{\log q}{\log\log q}\right).   \tag{6}
$$
Forbid just those $P$ pairs and the uncovered triples, using the
same proof with $R=1+P/(Nd)+T/(Nd^2)$ as an upper bound for
the initial normalized cost plus one. In the large $T$ branch
all those triangles have mutually disjoint lists (2). Conversely
the total number of three-layer triangles is at most $mCa^2$
by counting their latest vertices, so the near-linear list size
does not by itself contradict the order bound.

## 5. Independent choices over every safe mixture

Inside any such $W$ take $b=\lfloor C/q^{18}\rfloor$ disjoint
records of one of these forms, all of the same type:

* a bare edge in $W$, choosing either end;
* a two-layer triangle in $W$, choosing any two points;
* a three-layer triangle in $W$ plus a bank tip on its earliest
  spine, choosing both tips and either spine endpoint.

There is a common $U'\subseteq U$ disjoint from the records with
$|U-U'|=O(C/q^{11})$. **Every originally safe subset of $U'$**
can take one choice from every record independently in $G$.
In particular the same choices extend each residual layer separately,
even with safety tested in $G[U\cup B]$. For growing $g$ this gives
at least $2^{C^{1-o(1)}}$ distinct selections of size $C-o(C)$.
If the three-layer term supplies the bound in (6), we can
specifically take the third type.

**Proof.** Start with the most frequent type of (5), or in
the last assertion take all three-layer triangles. Either way
we have $\Omega_\eta(q^2 C)$ initial records. The crossing
degree is at most $q^2$ for large $C$ by §1. Each point of $U$
occurs at most $q^4$ times: in the packing every occurrence
uses a distinct crossing edge there, while for all three-layer
triangles there are at most $q^4$ pairs of crossing neighbours.

For the third type discard tips with more than $q^7$ neighbours
in $U$. There are at most $qC^2/q^7$ such points by the degree
bound in $G$. Each list (2) has at least $C/q^4$ points for
large $C$, so by disjointness at most $2C/q^2$ records lose more
than half a list. Drop those records. Sample one retained tip
independently per remaining record. Given one sampled tip, its
expected number of adjacent sampled tips is at most $2q^4$,
by degree at most $C$ and disjointness of the other lists.
Fix choices with at most $2q^4$ times the record count such
adjacencies.

Join records if they share a layer point, have a crossing edge
between layer points or a chosen bank tip sees any point of the
other record. The first two conditions cost at most
$3(1+q^2)q^4$ neighbours per record. From a bank tip to layer
points the cost is at most $q^7q^4$ per source. With the tip-tip
estimate this gives average degree $O(q^{11})$. Taking local
minima of a random order and using convexity gives an independent
family of size $\Omega_\eta(C/q^9)$, enough since $q$ grows
and $q^{18}=o(C)$.

Keep $b$ records. Remove their layer points from $U$ together
with all crossing neighbours of those points and all neighbours
in $U$ of the bank tips used. This costs $O(bq^7)$ and leaves
$U'$. Each choice is safe. In the diamond the tips are
nonadjacent, and each chosen spoke keeps its witness in the
record even when the other spine endpoint is not selected.
An edge from a choice to a different record or to the residual
selection can only be within a layer, hence cannot be bare.
A triangle spanning these parts would likewise have to be
within one layer, impossible. This proves the claim.

The frozen rank on $U'$ is therefore at most $C-jb$ for choices
of size $j$. If $|U'|>M(C-jb)$ this would pay by smaller-cap
comparison. Here $|U|=O(qC)$ is far too small. The missing step
is to keep this return against enough points **outside** $U$.
Low crossing degree on the layers does not bound that bill.

[Checks](shared_tip_bank.py) test the selection-time accounting,
the trimming bounds and the diamond assignments. These are
finite checks, not a verification of the asymptotic comparison.
