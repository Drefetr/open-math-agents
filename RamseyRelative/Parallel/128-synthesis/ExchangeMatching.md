# Changing the exterior by a matching with two copies per return

The [simultaneous split](ErasureTerminals.md) can use an exchange
even when every alternative at every requested clique is blocked.
We give a rank formula, a family where this buys order through
arbitrarily long exchanges, and a consequence at maximum order.

In a least failure, one selection and **any one prescribed exact
switch** force $\Omega(C/\log^2 C)$ disjoint alternating paths
from distinct disabled contacts to distinct contacts in the switch.
This holds for every maximum matching of the projected base and all
the allowed projections, with both ends using actual blockers at the requested anchors.
The paths pair up the requests by a partial permutation. They need
not come back to their own labels.

## 1. An exact formula

Freeze the bare edges and triangles in one four-clique-free graph.
Let $S,T$ be disjoint safe sets, and $X$ any candidate set outside
them. For each originally safe $P\subseteq X$ build a bipartite graph on
$$
                     S\sqcup P_L,\quad T\sqcup P_R ,
$$
where the two copies of $P$ are separate. Use one edge per original
forbidden clique contained in $S\cup T\cup P$.

* Whenever the clique meets both $S,T$, take any crossing pair,
  **even for a triangle with third point in $P$**.
* If it has just one label $p$ and meets just one shore, the base
  points constitute a blocker.
  Choose any point of the blocker and join it to the copy of $p$
  on the opposite shore.
* In the remaining case of two labels and one base point in a
  triangle, join that point to either label's opposite copy.
  Thus even two vertices of a marked clique may return together.

There are no copy-to-copy edges. Denote the matching number by
$\mu(P,\pi)$, with $\pi$ recording all choices. Write $s$ for
rank with the original conflicts. Then
$$
 s(S\cup T\cup X)= |S|+|T|+
          \max_{P\subseteq X\ {\rm safe},\pi}\bigl(|P|-\mu(P,\pi)\bigr).       \tag{1}
$$

Indeed remove a minimum vertex cover from the two shores, dropping
a label if **either** of its copies is covered. This loses at most
$\mu$ actual vertices by bipartite matching duality. Every original
conflict was hit. Conversely, for a maximum safe $E$ take
$P=E\cap X$. For every source choose a projected edge touching
a base point outside $E$. This is possible even for a mixed
triangle through a label, since that label is in $E$. The missing
base points alone cover the projection, giving equality.

For the split test let $S$ be the selected old points and $j$ the
number of selected sites. A sufficient return condition is
$$
                      \mu(P,\pi)\le |T|+|P|-j.                     \tag{2}
$$
Here $T$ is any other originally safe reserve outside $S$ and
the opened cliques. The choices can depend on the selection.
It suffices to provide just **one** matching upper bound per test,
for example by exhibiting a cover. By (1) this test with free
choices is exact for exchanges using that reserve and any safe
subset of the opened cliques as labels.
One may check only the selections passing the installed rows.
If all pass (2), the output has cap at most the original cap.
The matching calculation for fixed data is polynomial. Formula
(1) makes no such assertion about optimizing all the choices.

## 2. What a failure routes

Suppose the original cap is $C$. Put $D=2C-|S|-|T|$ and
$l=|P|$. Fix any projection. Let $H$ be the part on $S,T$,
**including** the chosen crossing pairs from mixed label triangles.
Fix any maximum matching $M$ of $H$, of size $a$.
Then there are at least
$$
                          l+a-C\ \ge\ l-D                           \tag{3}
$$
vertex-disjoint $M$-augmenting paths between the two copy sets.
Disjointness here counts copies separately.

Indeed $a\ge |S|+|T|-C$ by covering $H$ and using the remaining
base. By (1) the extended matching has size at least
$|S|+|T|+l-C$. Its symmetric difference with $M$ gives at least
$|S|+|T|+l-C-a$ disjoint augmentations. At most $|S|+|T|-2a$
use any unmatched base endpoint. This proves (3).

**One common base for all sublists.** Keep $H,M$ fixed. For
any $Q\subseteq P$, discard both copies of each label outside
$Q$, retaining the entire base. All conflicts on the smaller
union are still projected. Redundant edges in the base do not
hurt the cover lower bound. The same proof gives
$|Q|+a-C$ paths with both end labels in $Q$. More strongly,
deleting any $z$ of the matched base pairs leaves at least
$|Q|+a-C-z$ such paths alternating on the surviving matching.
Indeed that matching is maximum on the remainder, since any
improvement could be combined with the removed matching edges.
The routing itself can depend on the sublist and deletion.

Each remaining path goes from a label through its chosen
$S$ blocker point, follows alternating edges in the base, and
ends via a chosen $T$ blocker point at a label. No copy can
occur internally. In particular the terminal labels on each side
are distinct. After identifying copies, the pairing is a union
of directed chains and cycles, allowing loops. Each loop gives an
odd cycle in the original graph. A greedy subfamily of at least
one third of the paths has no label repeated **between paths**.
Unprojected tips can still recur. A positive lower bound that
held only for one convenient projection would not suffice here.

## 3. A split that needs long exchanges

For each of $m$ disjoint blocks take a path
$$
                p,a_1,t_1,a_2,t_2,\ldots,a_k,t_k,\qquad k\ge2 ,
$$
and add edges $pq,qb,pz,za_k$ with three new vertices $q,b,z$.
This is triangle-free. The rank per block is $k+2$ by the
perfect matching $pz,qb,a_i t_i$ and the independent set of
$z,b$ and all $t_i$.

Open all pairs $p,q$. Take a triangle-free Ramsey graph of
order $M(m)$ with an independent set of $m$ labels. Such a set
exists by maximal order. Install its nonlabels as sites, joining
each to the $z$ points of its neighbouring labels. Adjacent
sites have disjoint rows, so the output is triangle-free. Any
$j$ independent sites request at least $j$ blocks, by adjoining
the unseen labels. The exterior selection misses $z$ there.

For every requested block choose $p$ and add to the reserve the
missing members of $\{t_1,\ldots,t_k,b\}$. Inside this block the
union contains those $k+1$ vertices and $p$, an independent
set of size $k+2$. The old selection has size at most $k+1$
by $a_i t_i$ and $b$. Explicitly all selected $a_i$ form a
cover of the projected edges there, so (2) gives at least one
extra per request. Leave the other blocks alone. The gain is
$M(m)-3m$, positive and superlinear for large $m$.

In particular the selection of all $a_i,b$ in every block is
maximal even in the original graph. Both alternatives are
blocked. Inside a requested block, with $z$ still excluded,
a gain forces $p$ by the bound $k+1$ without it (use $qb$).
Then $q,a_1$ are lost and every $t_i$ is forced successively
by the matching bound. This changes $k$ old choices per gain.
The control lies below first-failure order. Its purpose is to
check actual simultaneous decoding beyond direct availability.

## 4. Many paths on the very same failed split

Use [ErasureTerminals §§1–2](ErasureTerminals.md) at the least
failing cap with the maximum-order tie-breaks there. Take
$m=\Theta(C/\log C)$ mutually anticomplete bank cliques, fix
anchors and spend their exterior row conflicts as there.
Prescribe **one** edge of one bank clique and its erasure witness
$W_e$. The set $T=W_e-U$, with $U$ the whole opening, is safe,
has size at least $C-2$, and is common to both exact maxima.
Exclude $T$ and every physical record touching it from the old
exterior, at cost at most $3C$. The opening costs at most $3m$.

We need a template with many requests already at a **single**
site and with room to pay for this exclusion. Use natural logs.
Put $r=\lceil K\log C\log\log C\rceil$, $N=M(r)$, with $K$
a sufficiently large fixed constant. In a triangle-free extremizer
of order $N$, drop the vertices of original degree below $\eta r$
from consideration as sites, losing at most $N/4$ by the
low-degree bound in [ActivationDepth §1](ActivationDepth.md).
Also peel closed neighbourhoods of independent $b$-sets with
fewer than $bN/(4r)$ open neighbours, in the full graph before
the degree filter. This loses at most $r+N/4$ by independence of
the successive chosen sets together. More than $N/3$ sites remain.

Label the $m$ indices independently uniformly in the original
graph, requesting indices labelled by original neighbours.
Every independent $b$-set of remaining sites has expected request
union size at least
$$
                 \max\{\eta mr/N,\ bm/(4r)\}.
$$
Simultaneously retain half these bounds by the binomial tail
estimate summed against $N^b$, since $m/r\gg\log N$.
Adjacent sites request disjoint index sets.

Now blow up every remaining site to $t=\lceil 15C/N\rceil$
independent copies carrying its request. This pays for all
deletions with a strict surplus. Any independent $j$-set projects
to at least $j/t$ sites and requests
$$
                l\ge\max\{\eta mr/(2N),\ jm/(8rt)\}.
$$
By [Ramsey growth](RankLoss.md), $N/r=\Theta(K\log C)$
for fixed $K$ and sufficiently large $C$, with absolute comparison
constants. Choose $K$ so the second term is at least $4j$.
The first is $\Omega(C/\log^2 C)$.

Install the sites on the surviving anchor rows. By maximum
order there is an excess with one old selection $S$ disjoint
from $T$, $C-|S|<j$. Thus $D\le j+1$. Use the requested anchors
as $P$, omitting the prescribed clique if necessary. At every
$S$ blocker choose its first spent point, which exists by the
site test. Mixed triangles project to the base as in §1.
Equation (3) gives at least $l-1-D=\Omega(C/\log^2 C)$ paths
for **every** such projection and base matching. Their $S$
ends use distinct spent points, each recorded at its own anchor.
The $T$ ends use blockers present in both exact maxima. At most
two selected points occur per physical record, so one can keep
distinct records at a further factor of two. At least half the
paths have length $O(\log^2 C)$ by disjointness in the base.

The remaining issue is a joint one. An economical cover in (2)
exchanges the selection, but even a permutation of many short
paths can prevent that cover. We have no proof that some choice
of opening and rows breaks this routing for all excesses.
[Finite checks](exchange_matching.py) test the formula, the path
count and the control. No new cap threshold or Lean result is used.
