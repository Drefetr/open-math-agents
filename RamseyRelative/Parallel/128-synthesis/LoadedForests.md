# Packing paths with disjoint blockers and bounded load

Let $G$ be four-clique-free of safe rank $C$ at the least failing
cap, of order $n=M(C)+e$, $e>0$. Safety excludes triangles and
edges lying in no triangle. $M(a)$ is the largest triangle-free
order at independence number at most $a$. Every induced subgraph
of intrinsic safe rank at most $a<C$ has order at most $M(a)$.
No extremal tie-break is used.

**Theorem.** Fix $0<\epsilon<1$. There are positive constants
$\delta,c,K$ depending only on $\epsilon$ such that for large $C$
the following holds. Take any safe $T$ of size $C-d$, $d\le\delta C$,
and forbid any $H\subset T$, $Z\subset O=V(G)-T$ of sizes at most
$\delta C,\delta n$ respectively. Put $b=\lfloor c C/\log C\rfloor$.
A bounded number of disjoint parts of $T-H$, each of size
$\Omega_\epsilon(C)$, cover at least $(1-\epsilon)C$ labels and
each carry $b$ spanning trees with the following simultaneous properties.

* Each tree edge is a path $i,x,j$ of $G$ with $x\in O$.
  It comes with **two disjoint sets of labels** containing $i,j$
  respectively. Each set is the exact label intersection of an
  original forbidden clique through $x$.
* Whenever such a clique needs a second outsider $y$, the edge
  $xy$ has a reserved supporting tip in $O$. All exterior vertices
  used, including those tips, avoid $Z$ and are disjoint between
  paths across the entire system.
* Every label, including any additional triangle partner, is
  used on at most $Kb$ paths. None belongs to $H$.

Thus a common deletion of $o(C)$ labels and $o(n)$ outsiders
destroys only $o(n)$ of these certificates, even counting every
support. The trees need not remain connected. This extends
[RecordForests §5](RecordForests.md) by controlling the full
cost of each path. Section 4 distinguishes supported paths from
simultaneous payments.

## 1. Offers and the stopping partition

At $x\in O$ record events with label set, trigger and reservation
as follows. Retain every choice of tip.

| Original conflict | Labels | Trigger | Exterior reservation |
| --- | --- | --- | --- |
| bare $tx$ | $t$ | $x$ | $x$ |
| triangle $xij$, $i,j\in T$ | $i,j$ | $x$ | $x$ |
| triangle $txy$, $t\in T$, $x,y\in O$, triangle $xyz$ in $O$ | $t$ | $x,y$ | $x,y,z$ |

Use the last rule at both $x$ and $y$. A safe selection containing
the trigger must omit a label of the event. Two events at the
same $x$ with disjoint label sets offer **every** edge between
their label sets. Charge their union of at most four labels and
reserve their union of at most five outsiders.

For integers $b,L\ge1$, take an inclusion-maximal collection
avoiding $H,Z$ with disjoint exterior reservations, label loads
at most $L$ and edge multigraph $F$ decomposable into $b$ forests
on $T$. Allow reassignment of edges to forests. Put
$$
 D=H\cup\{\text{labels at load }L\},\qquad
 Y=Z\cup\{\text{reserved outsiders}\}.
$$
Since $|F|\le b(|T|-1)$,
$$
 |D|\le |H|+4bC/L,\qquad |Y|\le |Z|+5bC.                 \tag{1}
$$

Take the coarsest partition $\pi$ maximizing
$b(|\pi|-1)-e_F(\pi)$ with crossing edges counted with multiplicity.
It exists. For two partitions the numbers of blocks of their
common refinement and join sum to at least the sum for the originals
(count edges and components in the bipartite incidence graph of
blocks). The two crossing counts sum to at most the original sum,
edge by edge. Thus maximizers are closed under taking joins.

By [the forest formula](RecordForests.md#2-one-partition-for-all-layers)
with a separate colour for each edge copy, the maximum equals
$b(|T|-1)-|F|$. Each part already contains $b$ spanning trees,
since equality requires every forest to be connected on each part.
An edge crossing $\pi$ crosses every maximizing partition.
Adding it lowers the maximum by one by integrality, so the enlarged
graph still decomposes into $b$ forests. Consequently **no offer
avoiding $D,Y$ crosses $\pi$**. Saturated labels remain available
in the trees already packed.

## 2. One assignment prices every union

At each $x\in O-Y$ retain only events avoiding $D,Y$. There is
a part meeting every remaining label set at $x$. Indeed, if two
sets are disjoint, all their labels lie in one part by the
all-choices rule. Every other set intersects the first or offers
edges to it. Otherwise the family is pairwise intersecting and has
a common point. The only exception for sets of sizes one and two
would be the three pairs of a triangle in $N(x)$, impossible.
Assign $x$ to such a part, arbitrarily for an empty family.

Take any union of parts, let $A$ be its labels outside $D$ and
$X$ its assigned outsiders. **Every intrinsically safe selection
in $G[X]$ can take all of $T-(A\cup D)$ in $G$.** Original bare
edges and triangles with one outsider are handled by the first
two rules. For a triangle $txy$ with both outsiders selected,
$xy$ cannot be bare in $G[X]$. Some $z\in X$ supplies the last
rule, so $t$ must be in $D\cup A$. This is why an exterior tip
can be required even though the selection need not contain it.

With $h=d+|D|$, this proves
$$
           |X|\le M(h+|A|)\quad\text{if } h+|A|<C.         \tag{2}
$$
A violation gives an actual smaller-cap instance on $X$.
The assignment is fixed for all unions. In particular we can
group small parts before paying for the excluded labels.

## 3. Finite test and scale

For $t\ge1$, $h+2t<C$, call a part small if at most $t$ of its
labels lie outside $D$. Write $s$ for their total outside $D$.
If $s>0$, accumulate small parts until reaching mass at least $t$
and start again. At most $s/t+1$ groups suffice, each of mass at
most $2t$. Include zero-mass parts too. The complement has budget
$C-s$. By (2) and disjoint union of Ramsey graphs,
$$
 M(s)+e\le n-M(C-s)
 \le |T|+|Y|+(s/t+1)M(h+2t).                             \tag{3}
$$

Use the [standard Ramsey growth estimate](RankLoss.md#1-the-price-through-a-vertex)
$M(a)=\Theta(a^2/\log(2+a))$. Also $n\le M(C-1)+C+1$ by
removing a closed neighbourhood and returning its centre
(every neighbourhood is safe). Thus $n=\Theta(C^2/\log C)$.
Set $t=\lfloor\eta C\rfloor$, $L=\lceil10b/\eta\rceil$.
For sufficiently small fixed $\eta$ and $\delta\ll\eta$ we have
$h\le t$. For large $C$ the right side of (3) is at most
$O(C)+O(\delta+c+\eta)n$ with absolute constants, whereas
$s\ge\epsilon C/2$ costs $\Omega(\epsilon^2 n)$.
Choose $\eta$ sufficiently small compared with $\epsilon^2$
and then $\delta,c$ sufficiently small compared with $\eta$.
The large parts cover at least $C-h-s\ge(1-\epsilon)C$ labels.
They avoid $H$ since its isolated vertices are singleton parts.
This proves the theorem.

## 4. What the paths actually pay

There are $\Omega_\epsilon(bC)$ tree edges. Greedy colouring
by shared labels uses at most $4(L-1)+1$ colours. Thus
$\Omega_\epsilon(b)$ batches each have $\Omega_\epsilon(C)$ paths
with **completely disjoint** certificates, since no batch has
more than $C/2$ paths. Within any batch a safe selection activating
both events on $q$ paths misses at least $2q$ labels of $T$.

A path with at most one use of the last rule has a safe combined
trigger, as does one with two uses on the same spine. With two
distinct spines $xy,xw$, the combined trigger is safe exactly
when $yw$ is absent. Indeed both spine edges are supported and
$yw$ would complete a triangle. This exception is real locally.
Take triangles $xyw,txy,sxw$ and no other edges. With labels
$t,s$, each spine has an exterior tip, yet the two triggers
cannot coexist. Even individually safe triggers of different
paths may clash.

Hence either a positive fraction of the paths have individually
safe double triggers or a positive fraction have this specific
triangle obstruction, with the same load bounds.

## 5. A common selection across batches

There is still a simultaneous consequence. Take *any* subfamily of
$m$ paths. Form a graph on it by joining paths sharing a label
or with an original edge between their triggers. Its maximum degree
is at most $4(L-1)+3C$ by exterior disjointness and the neighbourhood
bound. Greedy selection therefore retains at least
$$
             q=\left\lceil\frac{m}{1+4(L-1)+3C}\right\rceil
$$
paths. Their labels are disjoint and different triggers on different
paths are anticomplete. For $m=\Omega_\epsilon(n)$ this gives
$\Omega_\epsilon(C/\log C)$ paths, using all batches together.

For a safe exterior set $U$ let $p_T(U)$ be the fewest labels
removed from $T$ to accommodate $U$. For the chosen paths with
safe combined triggers take their union $U$. If $q_i$ counts
those with combined trigger size $i$, then
$$
     p_T(U)\ge 2(q_1+q_2+q_3),\qquad
     p_T(U)-|U|\ge q_1-q_3.
$$
In particular a positive density of paths using only the first
two rules gives **one** positive net comparative payment of order
at least $C/\log C$. This conclusion also holds after any common
deletion of $o(C)$ labels and $o(n)$ outsiders, measuring conflicts
with original witnesses frozen and using the remaining labels.
For the incompatible paths, take the first spine of each in one
selection and the second in another. Each selection is safe and
forces at least one omission per path. Their union is unsafe
whenever this family is nonempty.

The unresolved case for the net bound includes a system dominated
by two-point triggers, even with no incompatible paths. And a large
$p_T(U)-|U|$ by itself gives no bound on selections avoiding $U$,
so it is not an order gain. See [finite checks](loaded_forests.py).
