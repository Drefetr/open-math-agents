# One excess unit across a separator

**The balanced five-constraint case is proved.** Let $a,b$ be the two ambient block ranks outside $s$ deleted vertices, $2\le a,b<C$, $a+b=C+1$, and put $m=\min(a,b)$. Assume comparison at every smaller cap. If $s\le m-2$, a list of **five** crossing constraints witnessing every pair of block maxima suffices for comparison, even with no forced point or signing on either block. Six suffice if $a\ne b$. The list may mix bare pairs and triangles.

[Balanced](Balanced.md) proves the two remaining equal-rank cases $(2,4),(3,3)$ directly. It gives a stronger triangle-free merge, independently of the safe-set problem. Write $M=M_3$. For all integers $1\le p\le q$, $q\ge3$ and $j\ge0$,
$$
                    M(p+q+j)\ \ge\ M(p)+M(q)+p+1+4j .            \tag{B+}
$$
This includes a proof of $M(q+1)\ge M(q)+4$ for $q\ge3$ by taking $p=1$ and $j=0$. Neither the merge nor the separator proof assumes a consecutive Ramsey gap.

For an arbitrary interface, failure forces
$$
 \boxed{\quad |U|-M(a-1)+|V|-M(b-1)\ \ge\ m+5-s\quad}             \tag{1}
$$
and the left side is at most the sum of the two cheapest vertex deletion costs to drop rank. A list of $k$ conflicts bounds that sum by $k+1$. In particular **$s+k\le m+3$ suffices**.

[Interface](Interface.md) gives further results for small vertex covers, transfers, and near-maxima. For example, covers of size two pay unconditionally at the target. A three-vertex cover on the $U$ side pays if $\min(a-1,b)\le7$, or under a link condition with no rank bound. This allows arbitrarily many crossing triangles. [Cubes](Cubes.md) gives a noncolourable family with equal block ranks, **unbounded minimum hitting cost on both sides**, no forced point, and a near-maximum on each side missing every matching endpoint. The family has a direct comparison even at $s=m-2$.

## 1. Scope and basic constructions

Let $G$ be any finite simple $K_4$-free graph with $S(G)\le C$, partitioned as $U\sqcup V\sqcup D$, $|D|=s$, $u=|U|$, $v=|V|$. Throughout the positive results assume that at **every** $0\le r<C$ every $K_4$-free host of safe rank at most $r$ has order at most $M(r)$. A comparison means a triangle-free graph on $u+v+s$ vertices of independence at most $C$. All failure conditions hold whenever this comparison fails, in particular at order $M(C)+1$ at the first failing cap.

The ambient rank $\rho(X)$ uses the original bare pairs (edges in no triangle of $G$) and triangles as forbidden sets in $X$. Write $a=\rho(U), b=\rho(V)$. A maximum or top in a block attains this rank and a near has size one less. In $G[X]$ or any newly constructed host we **recompute** markings for the smaller-cap hypothesis. Intrinsically safe sets of $G[X]$ are ambient-safe, since their selected edges still have triangle witnesses in $G$. We use this implication only in this direction. A walk with frozen markings would still use the original forbidden sets. No walk is required here.

Set $M(0)=0$. An extremal triangle-free graph at budget $r$ has independence exactly $r$, since otherwise an isolate could be added. If using an actual triangle-free graph of smaller independence $r-h$, first pad by $h$ disjoint edges to reach $r$. When only order matters, replace the whole input by an extremal graph at its budget. At the end restrict to the desired order and relabel.

### The matching merge and a surplus unit

For triangle-free inputs $P,Q$ with exact positive ranks $p\le q$, choose maximum independent sets $x_1,\ldots,x_p$ and $y_1,\ldots,y_q$. Add the matching $x_i y_i$ for $1\le i\le p$ and independent new points $z_i$ with rows $N_P(x_i)\cup N_Q(y_i)$. This is the Xu–Xie–Radziszowski construction in [Live §1](../../Traces/Live.md). It is triangle-free since each row is independent and avoids every matching endpoint. Replace each selected $z_i$ in an independent set by an unused endpoint of its pair. These replacements are jointly independent in the original disjoint union. Thus the new rank is at most $p+q$, attained by all $z_i$ and all $y_j$.

**Extra unit.** If $q\ge2$, the closed neighbourhoods of $x_1$ and $y_2$ in this merge are disjoint. Each consists of its centre, its original neighbours and its mate if matched. No original neighbour here is an anchor. Add a four-cycle. Give one opposite pair the two rows $\{x_1\},N(x_1)$ and the other opposite pair $\{y_2\},N(y_2)$ in the merge. The rows are independent and adjacent rows are disjoint, so the graph is triangle-free. An independent set taking two cycle vertices misses a whole closed neighbourhood, hence its old part can be enlarged by the centre. One or zero cycle vertices need no saving. This proves
$$
 M(p+q+1)\ \ge\ M(p)+M(q)+p+4,\qquad 1\le p\le q,\quad q\ge2.       \tag{2}
$$
The same argument works with the actual input orders. It constructs both neighbourhoods after induction. Nothing about the original boundary is transported. The four-cycle principle also appears in [Private/Pivot §1](../../Private/Pivot.md).

**Iteration.** In the enlarged graph each of these same two centres gains one neighbour, and the two new neighbours are distinct. Their closed neighbourhoods remain disjoint. Repeat with the updated rows. This gives, for all integers $j\ge0$,
$$
 M(p+q+j)\ \ge\ M(p)+M(q)+p+4j,\qquad 1\le p\le q,\quad q\ge2.     \tag{2a}
$$
The $4j$ is relative to this particular merge, whose intermediate graphs may be smaller than extremal. See [Switch](../../Traces/Switch.md) for a related simultaneous construction.

For later use the ordinary merge with an edge gives $M(r)\ge M(r-1)+3$ for $r\ge2$. Applying (2) with $p=1$ gives $M(q+2)\ge M(q)+7$ for $q\ge2$.

### Benchmark

If $a,b>0$ and $a+b\le C$, induction and the ordinary merge give order at least $u+v+m$. With $h=C-a-b$, allocating $j$ surplus units to the first block and $h-j$ to the second before merging gives at least
$$
 u+v+2h+\max_{0\le j\le h}\min(a+j,b+h-j).
$$
If $\max(a,b)\ge2$, (2a) also gives $u+v+m+4h$. For $\max(a,b)\ge3$, (B+) improves this to $u+v+m+1+4h$. In particular the benchmark applies when no bare pair or triangle in $U\cup V$ crosses, since the two maxima then unite. A marked crossing edge alone forbids nothing. See also [Gluing §2](../../Gluing.md).

## 2. The joint inequality

Assume from here on that $2\le a,b<C$ and $a+b=C+1$. Write $t_U,t_V$ for the minimum numbers of vertices meeting every respective ambient top. Deleting such a set leaves ambient rank at most $a-1$ or $b-1$. Put
$$
 c_U=u-M(a-1),\quad c_V=v-M(b-1),\qquad
 e_U=M(a)-u,\quad e_V=M(b)-v .
$$
The $c$ values can be negative. By induction $c_U\le t_U$, $c_V\le t_V$ and both $e$ values are nonnegative. A cheaper intrinsic deletion or a larger constructed comparison at a lower budget improves the same bounds.

The following strengthened tests are independently sufficient when $\max(a,b)\ge4$.
$$
\begin{aligned}
 s+c_U &\le \min(a-1,b)+1+e_V,\\
 s+c_V &\le \min(a,b-1)+1+e_U,\\
 s+c_U+c_V &\le m+4.
\end{aligned}                                                       \tag{3}
$$
Use (B+) with the smaller budget first. For the first two tests take $(a-1,b)$ or $(a,b-1)$ with $j=0$. For the last take $(a-1,b-1)$ with $j=1$, giving a gain of $(m-1)+1+4=m+4$. All inputs are extremal triangle-free graphs chosen anew. This proves (1) by integrality. When $\max(a,b)\le3$, $C\le5$ and the full host has a good signing by [Interface §2](Interface.md), so there is no exception at failure.

In particular $s+t_U\le\min(a-1,b)+1$ suffices, and likewise on the other side. If a single crossing constraint witnesses every top pair, **all** its points on each side occur in every top there, so both costs are one. If either block already drops rank on recomputing markings, its $c$ is at most zero. At the target $s\le m-2$ one can therefore assume both intrinsic ranks are full. For a first failure one can rerun the conflict count below using just the two families of intrinsic full tops, or any larger subfamilies of ambient tops containing these. To justify this variant, after hitting all intrinsic tops take the induced subgraph of the block with the hit removed. A safe set there stays safe in the original induced block.

### Counting conflicts rather than endpoints

Let $E_1,\ldots,E_k$ be any list of crossing ambient bare pairs and triangles in $U\cup V$ such that for every pair of tops $A,B$ some $E_i\subseteq A\cup B$. Such a list exists since $|A\cup B|=C+1$. We can discard redundant conflicts. For a top on one side its trace is the set of indices for which it contains **all** points of the constraint on that side. Write $\mathcal F_U,\mathcal F_V$ for the trace families. They are cross-intersecting, and for a bare matching these are just matched endpoint traces.

Let $h_U,h_V$ be minimum hitting sizes on indices. One point per selected index on the relevant side hits all its tops. Every $U$ trace contains at least $h_V$ indices. Avoid any $h_U-1$ indices with a $U$ trace, which is possible by minimality. Hence
$$
 t_U+t_V\le h_U+h_V\le k+1.                                      \tag{4}
$$
In a matching the unrestricted costs also obey $t_U\le b$, $t_V\le a$ by taking mates of a single opposite top. More generally (4) applies to any certified list of products of subfamilies covering the top pairs, provided each factor has a point common to its members. For example conflicts may be grouped when both factors can be enlarged to the families containing one respective representative and the enlarged products still witness violations.

Equations (3)–(4) prove the stated $s+k$ bound. At $s\le m-2$ it suffices that $t_U+t_V\le6$, independent of the number of crossings. In particular both $(2,4)$ and $(3,3)$ work for equal ranks. [Balanced §4](Balanced.md#4-balanced-separators) also proves them using the single-drop merge, including a one-vertex improvement on an actual block at costs $(3,3)$.

## 3. Tight lists and six constraints

Suppose $s=m-2$, $k=6$ and comparison fails. Smaller $s$ was covered above. All inequalities in
$$
 7\le c_U+c_V\le t_U+t_V\le h_U+h_V\le7
$$
are tight, with equality termwise on the two sides. The next observations apply for any $k$ with $t_U+t_V=h_U+h_V=k+1$.

* Every set of $h_U$ indices hits the $U$ tops. Every set of $h_V$ indices occurs as an **exact** $U$ trace by avoiding its complement. The reversed statements hold too.
* If both costs are at least two, the constraints are vertex-disjoint. Two sharing a $U$ point could be included in an $h_U$-set, saving a point in its realization as a transversal. The same holds on $V$.
* When both costs are at least two, choose one representative on each side of each constraint. Every $U$ maximum contains at least $h_V$ of its representatives, and every $h_V$-set of representatives is simultaneously safe. The analogous facts hold on $V$. These assertions concern actual host incidences, even when a constraint is a triangle.

Order $a\le b$. At failure each cost is at least three by the first two tests in (3). If $a<b$, then $t_V\ge4$ by the second test, giving $(t_U,t_V)=(3,4)$. For $a=b$ put the cost-three block first by symmetry.

Every $U$ top uses at least four of the six representatives, and every four of them are simultaneously safe. Hence these six points induce a triangle-free graph. They contain an independent triple. Indeed either some vertex has three neighbours or a vertex has at least three non-neighbours other than itself, two of which must be nonadjacent. In the first case take three neighbours, and in the second take the vertex and the nonadjacent pair. Add a point to $G[U]$ adjacent just to this independent triple. No new triangle is created, the three bare contacts meet every $U$ top and the recomputed cap is at most $a$. Thus $e_U\ge1$. When $a<b$ the second test now pays, since $s+t_V=a+2$ and $\min(a,b-1)+1+e_U\ge a+2$.

At $a=b$ these arguments reach at least the desired order minus one. A failure would have $p=a-1$ and
$$
 \begin{gathered}
 u=M(p)+3,\qquad v=M(p)+4,\\
 M(2p+1)=2M(p)+p+5,\qquad M(p+1)-M(p)=4 .
 \end{gathered}                                                     \tag{5}
$$
Indeed (B+) at $(p,p,1)$ attains the putative failing order minus one. Applying it at $(p,p+1,0)$ bounds the gap by four, while $v$ forces at least four. Small caps were already signed above. In particular $e_U=1$ and $e_V=0$. The six representatives on $V$ cannot have an independent four-set, since it would hit each $V$ top and allow the same bare attachment. On $U$ they cannot split into two independent triples, since two adjacent new vertices with those disjoint rows would give $e_U\ge2$.

## 4. What to pass to synthesis

Use [the six-site merge](Balanced.md) on any two smaller **extremal** triangle-free blocks in its range. In applications with only lower orders certified, replace by extremal inputs before choosing the edges and anchors. The matching uses $p-1$ anchors on each side. To bound independence, each chosen site is exchanged for an original vertex. In a three-site selection the prescribed choice of mate is important.

At a first failure, every split in the excess-one regime has
$$
 k\ge m+4-s,\qquad c_U+c_V\ge m+5-s .
$$
At $s\le m-2$, failure requires at least six witnessing conflicts, and at least seven if the ranks differ. For tight lists use the exact traces in §3. The small-cover, near-maximum and repeated-split tests in [Interface](Interface.md) can be run on each surviving partition, including after moving the interface.

**First open implication for this method.** Can one recover one more point for the six disjoint conflicts in (5), with equal ranks and costs $(3,4)$? The general unrestricted matching and separator targets remain open. The [family with expensive transversals](Cubes.md) refutes a bounded deletion-cost shortcut and admits the comparison.

## 5. Provenance and status

The refreshed fork branch `research/rr-36-synthesis` and the supplied reference both gave `382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b`, with no intervening changes. Work started in a separate sparse checkout on the previously absent `research/rr-39-separator`. The only report directory is `RamseyRelative/Parallel/39-separator/`. The inputs are the [Round 3 synthesis](../36-synthesis/README.md), [Gluing](../../Gluing.md), [Live](../../Traces/Live.md), [Switch](../../Traces/Switch.md), [Credit](../../Folding/Credit.md) and [Contact](../../Contact.md). No historical overlay is needed.

The follow-up starts at `96c9ad92a9d26d087a6e17598c7395b05354abeb`, with both remote branches rechecked and unchanged. All theorems are paper arguments. [Balanced §5](Balanced.md#5-scope-and-verification) records positive finite checks, inputs, resource limits and output. No negative search result or solver assumption is used. There is no new kernel-checked result. For a repository check from the root with this branch checked out run

```bash
base=382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b
git diff --check "$base" HEAD
git diff --name-status "$base" HEAD
git log --format='%H %P' "$base"..HEAD
```
