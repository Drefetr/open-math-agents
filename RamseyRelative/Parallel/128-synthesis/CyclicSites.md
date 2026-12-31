# Adding sites along a bipartite graph without four-cycles

**Result.** On one opening with $d$ doubled labels, fix two rows per label. Suppose different labels use disjoint sets of exterior points. Join two labels if some row of one has independent union with some row of the other. For **every bipartite subgraph $F$ without four-cycles** of this compatibility graph we can recover
$$
                              2d+e(F)
$$
sites. Each incidence may choose its own one of the two rows. In particular a dense bipartite compatibility graph gives a gain of order $d^{3/2}$ even if no three labels can form a [group](GroupedRequests.md). Section 4 gives a common deletion formula for overlapping rows.

## 1. One step preserves all the bounds at once

Use the [site model](ReturnSlots.md). A triangle-free graph $Q$ has independent rows $J_x$ in the fixed exterior $H$, disjoint across site edges. For any $T\subseteq V(H)$ put
$$
       Q_T=Q[\{x:J_x\cap T=\varnothing\}].
$$
Choose two sites $x,y$ at distance at least four (infinity allowed). Add $xy$ and a fresh vertex $z$ adjacent to the **old** $N_Q(x)\cup N_Q(y)$. Give it row $J_x\cup J_y$. Require this union independent, the two endpoint rows disjoint and the union disjoint from each old neighbour row at either end.

The graph stays triangle-free. The endpoints have no common neighbour, the union of the old neighbourhoods is independent and neither endpoint belongs to it. The row conditions preserve bareness of every new edge, including contacts to $H$. For the enlarged graph $Q'$,
$$
                    \alpha(Q'_T)\le\alpha(Q_T) \quad\text{for every }T.       \tag{1}
$$
Only a selection using $z$ needs checking. Then both endpoints are available. Removing $z$ leaves an old independent selection avoiding both old neighbourhoods and missing at least one endpoint because of $xy$. Insert a missing endpoint. This proof works inside one connected component, and reversing the steps decodes any final selection with no loss in size or change in $T$.

## 2. An order that allows cycles

Start with arbitrary disjoint site graphs indexed by labels, with no edges between graphs. Assume each label's entire set of row points is disjoint from those of the other labels. Take a simple bipartite graph $F$ on the labels with no four-cycle. For each edge choose an original site at each end with independent row union. Order the left shore arbitrarily and process **all** edges of each left label together, in any order within that block. Apply section 1 at the chosen sites, even if either was used earlier.

Here is the distance proof. Give an original site its singleton label and a fresh site the two labels of its creating edge. Every site adjacency admits a step between its label sets, either staying at one label or traversing a processed edge. For a new adjacency to a fresh site, inherit the step from the old neighbour to the chosen endpoint. In particular that step already existed **before** the fresh site was made.

Just before processing $ij$ with $i$ on the left, a site path of length $r$ between the chosen original sites gives a walk from $i$ to $j$ in the processed graph of length at most $2r-1$. Use one step per adjacency and at most one creating edge inside each intermediate site. A walk of length at most four is impossible since the missing edge would close a cycle of length at most five. Thus if $r\le3$, equality is forced with a simple path
$$
                         i,a,b,c,f,j.
$$
Both intermediate sites are fresh, created on $ab$ and $cf$. The first adjacency requires $ia$ already present before $ab$ was processed. But $b$ is a different left label whose block has already run, and $ia$ belongs to the current block. This is impossible. Processing arbitrary edges without this order can fail on a six-cycle.

For row disjointness, no current neighbour of the chosen site at $i$ can carry label $j$, since this would give a processed walk of length at most two. Thus its row misses the opposite endpoint row, and already misses the local endpoint row. The same holds in reverse. This completes the induction. In particular the inputs can themselves be full Ramsey groups, provided the stated disjointness holds across inputs.

## 3. The first-failure bound

Use [one minimum-marked first failure](StructuralGuide.md) of rank $C$ and order $M(C)+1$. Take an independent pool of size $p$, opening disjoint subsets $A,D$ and extra vertices $X$. Write $a=|A|$, $d=|D|$, $H=G-(A\cup D\cup X)$. Fix $1\le h\le C-p+1$. In every intrinsically safe $T$ of $H$ of size at least $h$, require all labels of $A$ individually returnable in $G$. At each label of $D$ fix two disjoint independent rows each meeting every such $T$ to which the label cannot return in $G$.

Start with one site edge per doubled label, using its two rows. By (1) a final selection accompanying $T$ decodes to distinct labels that all return together with $A$, by independence of the pool. Below threshold at most $d$ sites can be used by (1) at the empty set. Thus the output cap is at most $C-a$. With $\Delta_a(C)=M(C)-M(C-a)$ put
$$
               s=|X|-d-\Delta_a(C)+a-1.
$$
Whenever $a>0$ or the opening touches a mark, smaller-cap comparison or strict mark descent gives
$$
                 \boxed{e(F)\le s.}                                      \tag{2}
$$
Indeed the output order is $M(C)+1-a+d-|X|+e(F)$. Surplus order can be trimmed by induced deletion.

Let $m$ be the number of compatible pairs on the fixed disjoint row bundles. On **every** bipartition with larger shore of size $t>0$, the number of compatible crossing pairs is at most $qs$, where $q$ is the least power of two at least $\max(2,\sqrt t)$. Inject one shore uniformly into points of the affine plane over the field of order $q$ and the other independently into lines $y=mx+b$. Incidence has no four-cycle and keeps each pair with probability $1/q$. Apply (2) in expectation. A balanced random split keeps at least half the edges, so for $d\ge2$
$$
                 m\le 2qs,\qquad t=\lceil d/2\rceil.                      \tag{3}
$$
Each incompatible pair consumes at least four distinct exterior edges, one between each combination of rows. Disjoint bundles make these charges distinct across pairs. In particular, if $U$ is the union of the rows, then
$$
          e(H[U])\ \ge\ 4\left(\binom d2-2qs\right).
$$
This conclusion uses the actual fixed rows even when other choices exist.

## 4. Exact cost for fixed rows and a schedule

Drop disjointness between labels. For a proposed schedule as in section 2, choose the original endpoints freely and compute the final sites and their rows by unions, ignoring row conflicts for now. List

* every point shared by rows of adjacent final sites as a singleton,
* every exterior edge inside a final site row as a pair.

Let $c$ be the minimum number of exterior points hitting this list, including the compulsory singletons. After taking these points the remaining bill is an ordinary minimum vertex cover on the uncovered pairs. This is **exactly** the least additional deletion for the fixed construction to have independent rows disjoint across edges. Restriction commutes with row union. Every surviving test was already a test before deletion, since deleting vertices can only turn surviving marked edges bare. Hence
$$
                    \max_{\text{ schedules }}(e(F)-c)\le s.                \tag{4}
$$
The maximum includes the empty schedule. The price counts a physical point once even when many fresh sites use it. In particular deleting all points shared across labels first allows (3) on the restricted bundles with $s$ increased by the number deleted. Equation (4) can be cheaper because many shared points do no harm.

## 5. Separating the construction from partitions

Here is a family at threshold one on a designated pool. Take $d=2q^2$ labels in two equal shores for primes $q\ge2$. They are independent. At each label install $r=\lfloor q/2\rfloor+1$ private five-cycles, each with the label and a fresh private vertex as two nonadjacent universal tips. For every pair of labels on the **same** shore make $M(d)+1$ disjoint copies of the following construction, sharing only the labels.

* Give each label its own four-cycle with that label and a private vertex as the two nonadjacent universal tips.
* Join the cycles by a matching of four edges realizing all four combinations of cycle shores. Give each joining edge its own private triangle tip.

All edges are marked. The only triangles use base edges and their tips or joining edges and their tips, so there is no four-clique. Use the actual safe rank of this graph as $C$, which is at least $d$.

Open all labels and delete the $rd$ private five-cycle tips. The five-cycle edges become bare. The remaining blocking demands are exactly to cover each four-cycle edge at its label. The two rows per label can take the two cycle shores in each copy, with disjoint bundles across labels. Every opposite-shore pair is compatible. No same-shore pair can belong to one feasible group even after **any** extra deletion of at most $M(d)$ nonlabels from the original graph. One intact copy forces opposite row assignments on both cycles, and every orientation has a joining edge between the two primary rows.

Thus for the same opening every feasible partition supplies at most $2d+d/2$ sites, since $M(2)=5$. Even varying the doubled subpool and the extra deletions at threshold one cannot give equal-order recovery by partitions alone. For $j>0$ doubled labels at least $rj$ nonlabels must be deleted, one per private odd cycle to permit an independent cover. Up to $M(d)$ deletions the partition returns at most $5j/2<(r+1)j$ sites, and above that budget even $M(d)$ sites are insufficient. This comparison excludes unconditional return bonuses and other thresholds.

In contrast the affine incidence graph gives $q^3$ added sites. Together with the initial pairs this supplies $(2+q/2)d\ge(r+1)d$ sites, paying the entire opening and strictly reducing marks. The advantage over partitions is at least $(q-1)d/2$.

These are controls for the designated pool, with no first-failure order claim. The universal step still needs an opening where (4) fails or a different reduction. [Checks](cyclic_sites.py) exercise the schedule, decoding and actual contacts. This is a paper proof.
