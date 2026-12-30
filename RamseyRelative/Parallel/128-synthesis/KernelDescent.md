# Binary kernel supports and global mark descent

**Result.** Bipartite pairing supports are exactly the nonzero ternary-valued vectors in the real incidence kernel, so [simultaneous ownership, section 2](SimultaneousOwnership.md#2-an-overlapping-repair-by-signed-weights) already excludes them in a minimum-marked first failure. There is a stronger test on the same binary supports. It uses actual excess sets and allows a touched triangle to lose both selected edges when its third edge becomes bare. It forces two contradictory implication paths for **every** choice of one triangle per surviving excess set. For cuts, the intrinsic separator gap controls the traces used by these paths. At gap one the smaller side below cap must be triangle-free, and equal ranks are impossible across a mark.

Use one $K_4$-free minimum-marked first failure $G$ of order $M(C)+1$, where $M(a)=R(3,a+1)-1$. Intrinsic safety excludes triangles and bare edges of the graph being tested. Ambient safety always uses $G$. We use the [inherited smaller-cap comparison and merge bounds](CrossingErasures.md#6-rigidity-at-partition-gap-one).

## 1. What the binary test detects

Let $A$ have rows the triangles and columns the marked edges. Take any nonzero $x\in K=\ker_{\mathbb F_2} A$, put $S=\operatorname{supp}(x)$, and pair the two selected edges in every touched triangle. Write $P$ for this graph on $S$. Each connected component separately gives a kernel support, because no triangle pairs edges from different components. This includes supports outside the cut space.

Bipartiteness of $P$ gives a vector in $\ker_{\mathbb R} A$ by putting opposite unit signs on its shores and zero elsewhere. Conversely a real kernel vector with entries in $\{0,\pm1\}$ has just this form. Thus the proposed descent is valid, and every component must contain an odd cycle under minimum markedness. Full real column rank alone makes this necessary even for noncuts. It does not imply full binary column rank.

There is a projection back to the original graph. Take the third edges along a pairing cycle, with multiplicity. They have even degree at every original vertex, since summing the triangle boundaries cancels each paired edge twice. An odd pairing cycle therefore gives an odd cycle among unselected marked edges, after reducing multiplicities modulo two. The third edges need not appear in walk order.

## 2. An exact stronger test on one support

Put $F_0=G-S$. Its triangles are precisely the untouched ones. For any independent set $I$ of $P$ restore the edges of $I$ to $F_0$, obtaining $F_I$. No touched triangle returns, so the restored edges are bare and the status of every edge of $F_0$ is unchanged. All these graphs have strictly fewer marks. Conversely independence is necessary to keep all touched triangles broken when restoring only from $S$.

For every intrinsically safe $(C+1)$-set $U$ of $F_0$ form the trace
$$
 Q_U=S\cap E(G[U]).
$$
Then **descent in this class is equivalent to an independent set of $P$ hitting every trace**. Indeed $U$ survives exactly when $I\cap Q_U=\varnothing$. Each such $U$ contains an original triangle, necessarily touched, and every unselected edge in $U$ has an actual untouched supporting triangle with tip outside $U$. Original bare edges cannot occur in $U$.

### Discard traces without simultaneous outside witnesses

Keep only traces $Q$ for which there is an independent $J\subseteq V(P)-Q$ with $Q\subseteq N_P(J)$. This filtering preserves existence of an independent transversal. Indeed extend any independent transversal of the kept traces greedily to a maximal independent set of $P$. Each missed trace would be dominated by that very set and therefore kept, impossible. In testing the filter one needs at most one neighbour per point of $Q$.

For each retained $U$, every selected edge in it therefore has a tip outside $U$ forming a triangle with a selected edge of $J$. The tip is outside because an edge of $J$ cannot be internal to $U$. The choices are compatible simultaneously in $P$. Together with the untouched tips for unselected edges, **every internal edge has an outside witness**. The test may use a different $J$ for different traces. At any fixed maximal restoration, all missed traces have a common such $J$.

### Contradictory paths after filtering

Choose *any* one original triangle in each remaining $U$ and let $D\subseteq P$ consist of its selected pairs over all $U$. With $z_e=1$ meaning restored, impose
$$
 \neg z_e\lor\neg z_f\quad(ef\in P),\qquad
 z_e\lor z_f\quad(ef\in D).                                         \tag{1}
$$
A solution suffices by the trace test. Equivalently one can take for $D$ **all** pairs whose third edge still lies in an untouched triangle. This larger choice gives an exact test for preserving every original conflict on every vertex subset within this restoration class. If the third edge has become bare, it already protects the lost triangle. Otherwise one of its selected edges must be restored, as seen by testing the triangle itself. Arbitrary one-per-trace choices give sufficient tests for the cap and can be smaller than this local test.

**Simultaneous obstruction.** In a first failure every choice in (1) has some $e$ with two odd closed walks in $P$ based at $e$.

* One alternates $D,P,D,\ldots,D$.
* The other alternates $P,D,P,\ldots,P$.

Here a $P$ step may also belong to $D$. These are precisely implication paths from false to true and back at $e$. Indeed a false literal forces a true neighbour along $D$, and a true literal forces a false neighbour along $P$. The converse follows by the 2-SAT criterion, or by assigning strongly connected components in reverse topological order when no opposite literals coincide. Simple directed paths use fewer than $4|S|$ steps together. Every $D$ step in the trace version has both a chosen excess set and an actual untouched tip outside it. The sets need not coincide. In particular some odd cycle has all alternate steps in $D$ except possibly at the join, by taking a shortest odd closed subwalk of either walk.

There is a further consequence without projecting traces to pairs. Take an inclusion-minimal family of traces with no independent transversal. For **each** member $Q$ there is an independent $I$ missing $Q$ and meeting all the others. Every edge of $Q$ has a neighbour in $I$, since otherwise it could be added. Thus the entire chosen trace must be blocked simultaneously. This can be applied to distinct minimal traces, retaining an actual representative $U$ for each.

## 3. Separator and order restrictions

Let $Z$ be any separator of $F_0$ with remaining groups $W_i$ having no mutual edges in $F_0$. Write $a_i$ for their intrinsic ranks in $F_0[W_i]$. Beware that restricting $U$ may lose witnesses. For trace accounting use instead $t_i$ measured with witnesses frozen in $F_0$. For every trace representative,
$$
 \sum_i(t_i-|U\cap W_i|)=\sum_i t_i-C-1+|U\cap Z|.                  \tag{2}
$$
Also $a_i\le t_i$. If all $a_i<C$, then
$$
 |Z|\ge M(C)+1-\sum_i M(a_i).
$$
This is the smaller-cap comparison on the actual pieces. A nonempty trace family is guaranteed by minimality even for $I=\varnothing$.

For an ordinary cut $L,R$ take $S$ to be all crossing marks, assumed nonempty. Only original bare crossings survive in $F_0$. No triangle crosses, so here $U$ restricts to intrinsically safe sets on both sides **without** deleting a separator. Put $a,b$ equal to the two intrinsic ranks in $G[L],G[R]$. Then
$$
 (a-|U\cap L|)+(b-|U\cap R|)=a+b-C-1\ge0.                            \tag{3}
$$
All demanded steps of (1) therefore use traces with this same deficit. More explicitly, list pairs of intrinsic safe sets of total size $C+1$ avoiding the original bare crossings. This is the exact trace list, including all compatibility restrictions. At equality in (3) only simultaneous maxima occur.

**Order refinement.** Suppose $2\le a\le b<C$ and $a+b=C+1$. As in the [gap-one proof](CrossingErasures.md#6-rigidity-at-partition-gap-one),
$$
 M(C)\ge M(a-1)+M(b)+a\ge M(a)+M(b)-1 .
$$
Order forces both sides full and $M(a)-M(a-1)=a+1$. The smaller graph $H=G[L]$ is triangle-free. Indeed each vertex $v$ has degree at most $a$ since its neighbourhood is intrinsically safe in $H$. If $v$ has a marked neighbour $w$ in $H$, delete $v$ and all its neighbours except $w$. Every safe set of the remainder can take $v$ back in $H$, since $vw$ is supported and no other neighbour remains. The remaining order is at least $M(a)-a>M(a-1)$, impossible. Deleting a closed neighbourhood in the triangle-free graph now forces every degree to be $a$.

Thus every demanded step has its third edge in $R$, and its two selected edges share their endpoint in $L$. At equal ranks the same proof works on both sides, so $D$ is empty, impossible. More generally in the unequal case the false-to-true walk must contain two consecutive demanded steps cyclically at the join, both based at the same vertex in $L$. The intervening unrestricted steps can still change that vertex.

If the **ambient** ranks also sum to $C+1$, they agree with the intrinsic ranks. In this case every edge of $H$ is bare even in $G$. Otherwise for an edge $vw$ supported externally delete $v$ and its other neighbours in $H$. The same return works with ambient safety, giving the identical order contradiction. Now no pairing step can change the endpoint in $L$, so the two contradictory walks must occur in a single star. This distinction matters when the two rank sums differ.

## 4. Two limitations and a regression

For the odd wheel with hub $r$ and rim of any odd length at least five, choose all spokes. The pairing graph is an odd cycle. All rim edges become bare after erasing the spokes, so (1) succeeds with no restorations. This illustrates the difference on a fixed support. The wheel has other supports and is not claimed to resist every binary test.

For a family defeating the local signing test on **every** support, start with the edge-minimal $K_4$-free edge Folkman graph $H$ used in [simultaneous ownership, section 5](SimultaneousOwnership.md#5-simultaneous-obstruction-really-can-occur-locally). First form a ring $J$ of four copies of $H$. Choose an ordered edge in each copy and identify each head with the next tail cyclically, making no other identifications. All triangles stay in individual copies since the four junctions induce just a square. Replace each vertex of $J$ by an independent class of size $m$ and each edge by a complete bipartite graph. Every nonempty partial signing splitting all touched triangles restricts to such a signing on a transversal copy of $H$ through a signed edge, impossible by minimality of $H$. This excludes both bipartite supports and the local version of (1), since a conflict-preserving erasure gives a signing by labelling erased edges positive and newly bare edges negative. Every edge is marked. There really are noncut vectors here. Take a star at one junction restricted to just one incident copy of $H$ in $J$, then lift its edges to all corresponding bipartite blocks. This meets each triangle evenly but a transversal junction square oddly.

Even deleting fewer than $m$ vertices leaves every class represented, so the obstruction persists and the graph stays connected (minimality makes $H$ connected). Writing $h=|V(J)|$, the ambient rank $c$ is at least $2m$ by taking the two classes of one edge while the order is $hm$. For sufficiently large $m$ this fails the first-failure order requirement by superlinear Ramsey growth. Here is a self-contained order check.

For fixed $h$ we need a triangle-free graph of order more than $h$ times its independence number. To see existence, sample edges independently with probability $n^{-3/4}$. The expected number of triangles is $O(n^{3/4})$, and the expected number of independent sets of size $\lceil n/(2h)\rceil$ is at most $2^n\exp(-\Omega_h(n^{5/4}))$. Hence for large $n$ delete one point per triangle from a sample with fewer than $n/2$ triangles and no such independent set. Relabel the remaining order as $n'$ and write its independence number as $q$, so $n'>hq$. Disjoint copies give $M(2m)\ge\lfloor 2m/q\rfloor n'>hm$ for all sufficiently large $m$.

Thus high connectivity and failure of all the local kernel tests can coexist. The family does not settle the joint separator and Ramsey bounds. The remaining obstruction requires the trace walks for every nonzero support, including every choice of representative triangles, and the independent blocking of each critical trace, with (2)-(3) at actual first-failure order. No universal contradiction or example satisfying all those hypotheses is proved here.

[Regression checks](kernel_descent.py) exercise 3,630 nonzero supports across all labelled five-vertex $K_4$-free graphs, a separate noncut on a ring of triangles, odd wheels and a rim with additional supporting tips. The general results are paper proofs.
