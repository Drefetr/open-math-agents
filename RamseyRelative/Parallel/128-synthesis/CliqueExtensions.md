# Repeated extension of label cliques on one selection

Many triangles in a union of contacts need not survive repeated
removals. Here a smaller-cap test allows the removal of a ticket
with too few remaining contacts **or** a label clique with too
few extensions. Either removal can trigger the other.

At linear opening cost and $o(C)$ labels, almost every ticket
without a live private pair must survive on a single selection
of the induced exterior. Every surviving ticket sees at least
$C^{1/2-\eta}$ different labels. Every surviving pair of labels
can be extended, one label at a time, to a clique of growing
size with at least that many choices **at every step**.
The parameter $\eta>0$ can be arbitrarily small and fixed.
The result uses [Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5),
a preprint input. No computational search over caps is involved.

## 1. A test directly on tickets

Use [GroupedCentres §1](GroupedCentres.md). In the opening $H$
the independent labels have $B$ tickets in total, $L$ labels,
and the weighted cap is $c=C-d$ with $d\ge1$. Every intrinsically
safe set (avoiding bare edges and triangles) has at most $c$
points when each selected label counts as its ticket total.
Use the induced exterior after all preliminary deletions, of
order $n-k$. Singleton blockers have been removed. Each target
has one owner ticket per tipping label and each ticket's live
pairs have a common end on every intrinsic selection. Keep
these assignments fixed. A private target has one owner.

Take any set $A$ of tickets with no supported private targets
on the remaining exterior. On $A$ put an edge between tickets
for every supported target with exactly those two owners. A
supported pair has a tip in the remaining exterior. Multiple
witnesses for a ticket edge may be merged. Tickets are grouped
by label. Join two labels if they have any ticket edge between
them. Start with all cliques of this label graph of orders
two through $q$, with $q\ge4$. Call these sets faces.

For an integer $T\ge1$ repeat the following operations.

* Remove a ticket incident to edges to fewer than $T$ distinct
  labels. Drop its incident edges. When the last edge of a
  label pair disappears remove that pair and every face
  containing it.
* Remove any face $F$ of order $2\le j<q$ with fewer than $T$
  labels $i$ for which $F\cup\{i\}$ is a remaining face.
  Remove its supersets too. Removing a pair also removes all
  its ticket edges.

Discarding a larger face does not discard its subfaces. In
particular the remaining faces need not be all the cliques of
the remaining graph. Stop when neither operation applies.
Any stable subsystem survives: at a first loss all its required
contacts and extensions would still be present. Thus the
terminal system is unique and monotone under enlargement of
the input. This is a combinatorial test. Removing tickets or
faces in it costs **no** physical vertices. The candidate
output remains the induced exterior.

Write
$$
 b=\lfloor\min(\log C,\epsilon C/(8L))\rfloor,\qquad
 J=1+\lfloor\log_2 b\rfloor .
$$
Fix $\epsilon>0$, $0<\eta<1/2$, and suppose $L=o(C)$,
$B=\Theta(C)$. Use $T=\lceil C^{1/2-\eta}\rceil$ and any
integer $4\le q=o(\sqrt J)$. For sufficiently small fixed
$\delta=\delta(\epsilon,\eta)>0$ let
$$
                    h=\left\lfloor
      \delta\sqrt{C\log C\,J}/q\right\rfloor .                  \tag{1}
$$

**Reduction.** Assume labels with more than $\log^3 C$ tickets
carry $o(C)$ tickets together. If the test removes at least
$2\epsilon C$ tickets from $A$, the exterior has safe rank at
most $c-h$. Hence a first failure is impossible when
$$
             k<n-M(c-h),\qquad n>M(C),                         \tag{2}
$$
where $M$ is the triangle-free Ramsey order and $C$ the least
failing cap. At such a failure both the heavy-label condition
and (2) follow when $k=o(CJ/q^2)$, in particular for $k=O(C)$.
Indeed [GroupedCentres §3](GroupedCentres.md) bounds the Ramsey
order of the heavy ticket total by $k+cB/\log^3 C$, and
$n-M(c-h)\ge M(h)=\Omega(CJ/q^2)$ by disjoint union and
[Ramsey growth](RankLoss.md).

## 2. Passing to actual centres

Here is the stronger assertion used in the proof. Take **any**
intrinsic selection $S$ of size $c-a$ with $a<h$. Now allow
any $A$ with no private target live in $S$. Choose one centre
per nonempty live ticket as in [CentreSavings](CentreSavings.md).
Let $X$ consist of the points chosen just once by a ticket in
$A$ (uniqueness among all tickets). Let $D$ be the live target
graph there. Then
$$
 |X|\ge |A|-2a,\qquad \alpha(D)\le a,\qquad
                |N_D(G_i)|\le a,                               \tag{3}
$$
where $G_i$ is the group of centres with label $i$. Indeed
repeated or empty choices cost correction savings, and an
independent set of unique centres can be kept when returning
the labels. Each edge of $D$ has exactly its two endpoint
tickets as owners. Each group and its external neighbourhood
are independent: an edge between two outside neighbours would
also have an owner at the group label.

Run §1 on these actual centres with ticket edges exactly $D$.
We claim fewer than $\epsilon C$ centres are removed.
Every edge has an actual exterior tip outside $S$. Thus when
$A$ satisfies the static hypothesis, this terminal system is
also a stable subsystem of the static test. Since $2a=o(C)$,
this proves the reduction. Under (2) one and the same selection
of deficit below $h$ works for all such choices of $A$ and
centres, even with the live version of the hypothesis.

## 3. Counting losses in an interleaved run

Let $W$ be the removed centres. On the original label graph
record a set $E_0$ of exceptional pairs. When a centre is
removed, record every label pair on its currently incident
edges. Thus
$$
                         |E_0|\le CT                            \tag{4}
$$
since $|X|\le C$. Ignore these label pairs on $D[W]$.
Every other label pair represented there must have been
removed by a face operation. Indeed take a witnessing edge and
consider the earlier removal of its two ends. If the edge
were then present the pair would be recorded.

The original label graph has maximum degree at most $a$ by
(3). The number of $q$-cliques of labels represented on $W$
after ignoring $E_0$ is at most
$$
                          q C T h^{q-2}.                       \tag{5}
$$
Charge each to the first loss of one of its faces, including
the full face. This cannot be caused by a ticket removal, since
all its pairs avoid $E_0$. For a triggering face of size $j$,
every further clique label must still give a surviving one-step
extension immediately before that operation. There are fewer
than $T$ choices for the first further label and at most $h$
choices for each of the other $q-j-1$ labels. There were at
most $C h^{j-1}$ initial faces of size $j$. Sum over $j$.
This counting uses the original graph for all degree bounds
and the changing complex only for the first loss.

## 4. Lifting an independent family

Suppose $|W|\ge\epsilon C$. Discard centres at heavy labels,
partition into parts of size $b$ inside labels, discarding
remainders. Keep at least $\epsilon C/2$ points. By
[the dyadic sum](GroupedCentres.md#2-a-sum-over-scales), at
some power of two $t\le b$ there is a graph on $N$ disjoint
chunks of $t$ retained points, with
$$
          tN\ge\epsilon C/4,\qquad 2e/N\le8h/J .
$$
Join chunks on **any** physical edge of $D$ between them,
including exceptional pairs. Indeed a pair of parts with $m$
edges contributes at most $4b\sqrt m$ to the sum of $t e_t$.
Twice $\sqrt m$ is at most the sum of the counts of used points
in those two parts. Summing uses (3).

At most $CT\log^6 C$ chunk edges project to exceptional label
pairs. Off these edges the chunk graph has at most
$qCT h^{q-2}\log^{3q} C$ copies of $K_q$ by (5). Each uses
distinct labels as chunks of the same label are nonadjacent.

Independently sample chunks with probability
$p=C^{-1/2+\eta/(4q)}$. From the sample remove one end per
sampled exceptional edge, one vertex per sampled nonexceptional
$q$-clique, and all vertices of original sampled degree above
$D_0=\lceil32ph/J\rceil$. The expected losses divided by
$pN$ are at most
$$
 \frac{pCT\log^6 C}{N}=o(1),\qquad
 \frac{p^{q-1}q C T h^{q-2}\log^{3q} C}{N}=o(1),\qquad
 \frac{2pe}{ND_0}\le1/4 .
$$
In the middle expression the power of $C$ after substituting
$h$ is at most $-\eta+(q-1)\eta/(4q)$, apart from factors
$\exp(O(q\log\log C))=C^{o(1)}$. Thus some induced graph on
at least $pN/2$ chunks is $K_q$-free with maximum degree at
most $D_0$. There is no deletion of edges between retained
chunks, essential for lifting.

By [Davies, Dhawan, Methuku, Nguyen and Seo, Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5),
the independence number of this graph is at least
$\kappa(pN/2)\log(D_0+2)/(q(D_0+1))$ for an absolute
$\kappa>0$. Since $ph/J$ diverges and
$\log(D_0+2)\ge\eta\log C/(8q)$ eventually, lifting all
points of the chosen chunks gives
$$
             a\ge c_1\epsilon\eta C J\log C/(q^2 h)
$$
for some absolute $c_1>0$. This contradicts $a<h$ for small
enough $\delta$. The sampling is only a proof about $S$,
so no cost from that sample enters (2).

## 5. What the extensions require

In a surviving system any face can be grown to order $q$
while avoiding any prescribed set of fewer than $T$ additional
labels. Every label pair on that clique can be witnessed by
a surviving physical edge. For a fixed pair one can greedily
obtain at least $\lceil T/(q-2)\rceil$ completions disjoint
in the additional labels. Tips need not be distinct.

There is a physical cost even inside one such clique. Pick
one edge per pair, and suppose each label uses at most $u$
distinct centres on those edges. Then
$$
           q\le f(u),\qquad f(0)=1,\quad f(u)=1+u f(u-1).
$$
Indeed fix a label and partition the others by which of its
centres they use. Within a part all labels have a centre
adjacent to the same point $x$ of the fixed label. None of
those chosen neighbours can be reused on an edge inside the
part: that neighbour and $x$ would be adjacent external
neighbours of the other endpoint's label. Thus induction
applies with $u-1$. This works on every subclique. Taking
the half of the labels with smallest usage and using
$f(u)\le e\,u!$ shows that one clique uses
$\Omega(q\log q/\log\log q)$ distinct centres as $q$ grows.

The complete-label construction of [GroupedCentres §4](GroupedCentres.md)
illustrates the difference from a clique count. In its binary
example the last bit gives each such ticket just one neighbour,
so those tickets disappear as soon as $T>1$. More generally
at bit $i$ (numbered from one) each ticket sees $2^{j-i}$
labels. Keeping the first $l$ bits gives a complete multipartite
label graph on $2^l$ prefix classes. If $2^{j-l}\ge T$ and
$(2^l-q+1)2^{j-l}\ge T$ with $2^l\ge q$, this prefix is stable.
Thus even long extensions and high ticket degree can coexist
in a subsystem. The construction has independence half the
physical order, far above the required small deficit.

The remaining obstruction requires the extension property on
almost all actual centres at small deficit. Neither the
existence of an affordable private-pair deletion nor the
impossibility of such a system has been proved.
[Checks](clique_extensions.py) test the removal rules, the
first-loss counts and the physical witness bound. The general
argument is on paper.
