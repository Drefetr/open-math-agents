# Matching every site of a Ramsey template

[MatchedContacts](MatchedContacts.md) matches at most $b$ independent sites of a triangle-free template of independence number $b$. We can match **all** $m$ sites. There is an exact extra cost on each old selection, and a sufficient test using only the edges induced by its active labels. At a least failure the lists in [BankLoads](BankLoads.md) supply the contacts simultaneously on a growing number of bases. The unresolved condition concerns the selections escaping those bases.

## Exact formula

Use a four-clique-free host $H$. Safety forbids its triangles and bare edges (edges without a common neighbour). Let $Q$ be triangle-free on $m$ sites, with $\alpha(Q)=b$. Inject an independent family of owners $x_i$ in $H$ into **arbitrary** distinct sites $y_i$ of $Q$. Write $p$ for their number and $X$ for the owners. Each site $v$ has an independent row $R_v$ in $H-N_H[X]$, possibly empty. Adjacent sites have disjoint rows.

Keep both graphs, join each site to its row, add $x_i y_i$, and insert mutually independent points $z_i$ with neighbourhoods $N_H(x_i)\cup N_Q(y_i)$. The order is $|H|+m+p$. The exact safe rank is
$$
 \boxed{\max_{T,J}\ \bigl(|T|+|J|+|P_T-N_Q[J]|\bigr)},\qquad
 P_T=\{y_i:x_i\in T\}.                                      \tag{1}
$$
Here $T$ is intrinsically safe in $H$, $J$ independent in $Q$, and $T$ avoids all rows of $J$. Brackets denote closed neighbourhoods.

Indeed the full rows including the matched contacts are independent and disjoint across edges. In the neighbourhood of $z_i$ there are no edges except inside $N_H(x_i)$, by independence of $X$, avoidance of $N_H[X]$ and triangle-freeness of $Q$. Thus no four-clique arises. Old bare edges stay bare and the only new triangles replace an owner by its copy in an old triangle. In particular all contacts at template sites are bare.

Project a safe selection onto the old graph by replacing selected copies with their owners and suppressing repetitions. This gives a safe $T$ since each copied bare edge stays bare and each copied triangle is present. The selected sites $J$ avoid the rows as required. An owner present twice has its own site excluded by the original and every neighbouring site excluded by the copy. Conversely start with $T,J$. For each active owner with $y_i\in J$ use its copy **instead** of the original. This is legal since $J$ is independent. Keep the other originals and duplicate every active owner outside $N_Q[J]$. All copied constraints hold by safety of $T$ and independence of the owners. This proves (1), including the case of adjacent active sites.

## What must be paid

For target $C\ge s(H)$ write $d=C-|T|$. Let $g(T)$ be the maximum of the last two terms in (1) with $T$ fixed. Then
$$
 |P_T|\le g(T)\le \min\{m,b+\operatorname{vc}(Q[P_T])\}.       \tag{2}
$$
Take $J$ empty for the lower bound. Removing a vertex cover from the repeated sites makes them independent together with $J$. Thus a violating $T$ with $d\ge b$ contains owners of both ends of at least $\lceil(d-b+1)/2\rceil$ disjoint template edges, by taking a maximal matching. These owners must coexist in **one** selection. No $d\ge m$ can violate.

For empty rows, suppose the matched sites induce $t$ disjoint edges and $b-t$ isolates. Then **exactly**
$$
 g(T)=b+\sum_{ij:\ y_i y_j\in E(Q)}{\bf1}_{x_i,x_j\in T}.
$$
For the lower bound take one site per component except on fully active edges, where we take neither site and count both repeats. An isolate can always contribute one. Equation (2) gives equality. This is a quadratic charge even if every individual owner belongs to a maximum.

A base $B$ can rule out a violation without any cover estimate. Give each owner a disjoint blocker in $B$ (one bare neighbour or two points completing a triangle), and each site a distinct point of its row in $B$. Write $D_B$ for these at most $m+2p$ points. Blockers are separate from row points. Each active owner forces a distinct omission and every selected site forces another. Consequently
$$
                 g(T)\le |D_B-T|.                             \tag{3}
$$
This holds simultaneously for every equipped base. For example, it suffices that each safe $T$ with $d<m$ either misses at most $d$ points of one $D_B$ or has $\operatorname{vc}(Q[P_T])\le d-b$. After opening $k<m+p$ vertices of a maximum-order graph at cap $C$, this would contradict maximality. One can instead test (1) directly.

## Supplying the contacts after an arbitrary opening

At maximum order $n$ at a least failing cap $C$, fix any opening of $k=O(C)$ vertices and take the induced remainder $H$. For fixed $\epsilon$ as in BankLoads and all sufficiently large $C$, the following choices are possible.

* For any fixed positive integer $r$, take $r$ surviving bank bases, and $m=p=\lfloor c_r C/\log C\rfloor$ for a sufficiently small constant $c_r>0$.
* Alternatively take $r=\lfloor c\log C\rfloor$ and $m=p=\lfloor C^{9/10}\rfloor$ for sufficiently small absolute $c>0$ with $\epsilon$ fixed.

Each base is an originally safe bank member minus the opening, of size at least $(1-\epsilon)C$. All $m$ sites have rows and owners as in (3) on **every one** of the $r$ bases, for any template and any bijection of sites to owners. In particular one can use $b=O(\sqrt{m\log m})$ by [Ramsey growth](RankLoss.md). This supply argument does not use the weighted independence preprint.

**Proof.** Use the linear lists in Section 2 of BankLoads, before choosing representatives. There are $q=\Theta(n/C)=\Theta(C/\log C)$ disjoint members. Ignore the bounded number losing more than $\epsilon C/100$ points to the opening. On all but $o(q^2)$ pairs a linear disjoint list survives, since each removed point kills at most one entry per pair. Orient each entry from its singleton owner towards its blocker in the opposite member, choosing either direction for bare edges. These original blockers persist in $H$. The resulting incidence relation between vertices and target members has $\Omega(q^2 C)=\Omega(nq)$ entries, with at most one per vertex and target. In each target each point occurs in at most $q$ assigned blockers, by disjointness within a list.

Discard incidences where the vertex has more than $K\log C$ neighbours in the target. At most $nC/(K\log C)$ are lost since $\Delta(G)\le C$ and the targets are disjoint. For large fixed $K$, at least $\rho n$ vertices still have at least $\rho q$ targets for some fixed $\rho>0$.

Sample $r$ distinct targets uniformly from the remaining members. The expected number of common candidates is at least $\rho n(\rho/2)^r$. The expected total number of edges between sampled bases is $O(r^2 C\log C)$ by the same degree sum. With probability $O(r^2\log C/C^{1/2})$ that total exceeds $C^{3/2}$. Choose $c$ so $(\rho/2)^r\ge C^{-1/20}$ for large $C$. Even discarding all bad samples leaves a choice with $\Omega(n(\rho/2)^r)$ common candidates and at most $C^{3/2}$ crossing edges.

Each greedy owner choice excludes at most $C+1+2rq$ candidates by adjacency, equality and blocker overlap. This supplies $m$ independent owners with disjoint blockers in every base. Each base loses at most $mK\log C$ points to their neighbourhoods, leaving at least $C/2$ by the choice of constants. Owners are outside all sampled bases. In each base independently draw an ordered list of $m$ distinct remaining points uniformly, one per site. The expected number of within-row edges is at most $4m C^{3/2}/C^2$, which need not be small. Instead draw **$2m$** positions and discard positions containing any edge. The expected loss is $O(m/\sqrt C)<m$, leaving the desired $m$ rows in one draw. Rows are globally disjoint. This proves the assertion.

In particular for $k<2m$ there must be one intrinsic $T$ of deficit below $m$ missing more than $d$ charged points in **each** chosen base, with the matching requirement above if $d\ge b$. The supply is unconditional at the stated order. The escape is a real limitation, since a selection far from every base can miss all the row points at once.

## Forcing many partners at an opening that drops the rank

For this section use only **inclusion-maximal** intrinsic selections for the pair graph and trace count. With empty rows, extending any violating selection preserves the violation by (1).

Here is a way to choose the assignment itself. Assume $G$ has maximum order $n$ at cap $C$, $H$ is obtained by deleting $k<2m$ points, and $s(H)\le C-b$. Use empty rows. Fix **any** pool $U\subseteq V(H)$ of size $u$ with
$$
 L=u-(m-1)(C+1)>0.
$$
Write $D$ for the degeneracy of $Q$, so the sites can be ordered with at most $D$ earlier neighbours each. Assume $D>0$. For any integer $a\ge0$, join two vertices of $U$ in a graph $A$ if they occur together in an intrinsic safe $T$ with $b\le d(T)\le b+a$. Then at least one of the following holds.

* $A$ has at least $L^2/(16D)$ distinct edges.
* There are at least
$$
 \frac{\binom{L'}{h}}{\binom{m}{h}\binom{C}{h}},
 \qquad L'=\lceil L/4\rceil,\quad h=a+2,
                                                               \tag{4}
$$
distinct traces $T\cap U$ from intrinsic selections with $b+a<d(T)<m$, where the trace alternative requires $h\le\min(m,C)$ and the numerator is zero for $h>L'$. If $h>m$ or $b+a\ge m-1$ the first alternative is compulsory.

Indeed if the edge bound fails, fewer than $L/4$ vertices have $A$-degree at least $L/(2D)$. Discard those vertices. At each site exclude the closed old neighbourhoods of earlier owners and the $A$-neighbours of owners of earlier adjacent sites. At least $L'$ choices remain at each step. Draw uniformly among these choices. The owners are independent and no template edge is activated at the first range of deficits. By (2) every draw must therefore violate on the second range. Such a violation needs at least $h$ owners on one trace, because a nonempty active set has cover number at most its order minus one.

For a fixed trace of size at most $C$, the probability that any prescribed $h$ sites fall in it is at most $(C)_h/(L')^h$, using falling factorials and conditioning successively. A union bound over site subsets and traces proves (4). If the second range is empty the same greedy construction already gives a contradiction.

In particular take $a=m$ and $m\le n/(8(C+1))$. In any pool of size at least $n/2$ there are $\Omega(n^2/b)$ co-occurring pairs at deficits in $[b,m)$ since $D\le b$. Thus at least a constant fraction of all vertices have $\Omega(n/b)$ distinct partners, each vertex requiring $\Omega(n/(bC))$ different witnessing selections through it. This follows by testing a pool of low-degree vertices and using $|T|\le C$. The short range can be much more informative. For $m\le n/(8(C+1))$, $u\ge n/2$ and $h\le\min(m,C,L'/2)$, (4) is at least $(h/(16e))^h$ by $\binom{L'}h/\binom Ch\ge(L'/(2C))^h$, $L'\ge 3n/32$ and $\binom mh\le(em/h)^h$. Thus even with $a$ growing only logarithmically, sparse early pairs require superpolynomially many distinct maximal traces. The statements concern openings meeting the rank hypothesis. They do not guarantee such an opening.

## Full-template control

For any triangle-free $Q$, even of order $M(b)$, take independent owners indexed by all sites, each with a private leaf. Add a common neighbour of all owners with its own private leaf. For each template edge $ij$ add an internally disjoint path $x_i-u_{ij}-v_{ij}-x_j$ with fresh interior. This host is triangle-free. The leaf pairs and interior pairs partition it into $a=m+1+|E(Q)|$ edges. Taking all leaves and one interior per edge gives rank $a$. With a prescribed active set $P$ the exact rank is $a-e(Q[P])$, since each fully active edge loses its interior pair and every other pair can contribute one. Every owner occurs in a maximum and every two owners have a common neighbour.

Use empty rows. By (2) the output has cap at most $a+b$, attained with no owners active. It adds $2m$ points where the independent-site version with this template adds at most $m+b$. Removing the interior pair of just one edge $ij$ when $Q$ is edge-critical for independence makes the test fail at the adjusted cap. Activate precisely $i,j$ at the new host maximum and use as $J$ the other $b-1$ points of an independent $(b+1)$-set of $Q-ij$. Both repeats count. This tests simultaneous compatibility, not just the individual frequencies.

The control is below first-failure order and compares the same template only. No universal coverage or new Ramsey bound follows. [Checks](repeat_merge.py) compare the formula to actual output conflicts. These are paper arguments.
