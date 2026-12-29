# One excess unit across a separator

**Paper theorem.** At a first failure, let the two nonempty blocks outside $s$ deleted vertices have ambient safe ranks $2\le a,b<C$ with $a+b=C+1$. Put $m=\min(a,b)$. If $s\le m-2$, there must be **at least five crossing constraints**. A list of five still guarantees comparison if $a\ne b$. In fact count only a minimum list witnessing conflicts of all pairs of maxima. Bare pairs and triangles can be mixed in this list. No point common to all maxima is needed.

For an arbitrary interface the more useful bound is
$$
 \boxed{\quad |U|-M(a-1)+|V|-M(b-1)\ \ge\ m+4-s\quad}             \tag{1}
$$
at failure, where $M=M_3$. The left side is at most the sum of the two cheapest vertex deletion costs to drop rank. With a list of $k$ conflicts that sum is at most $k+1$. In particular **$s+k\le m+2$ suffices**. These conclusions use the two drops together. A four-cycle attached *after* merging pays the unit left over. There is no assumption on consecutive Ramsey gaps beyond what is constructed here.

[Interface](Interface.md) gives further results for small vertex covers, transfers, and near-maxima. For example, a two-vertex cover on the $U$ side pays the target if $\min(a-1,b)\le7$, or under a link condition with no rank bound. This allows arbitrarily many crossing triangles. [Cubes](Cubes.md) gives a noncolourable family with equal block ranks, **unbounded minimum hitting cost on both sides**, no forced point, and a near-maximum on each side missing every matching endpoint. The family has a direct comparison even at $s=m-2$.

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
If $\max(a,b)\ge2$, (2a) also gives $u+v+m+4h$. In particular the benchmark applies when no bare pair or triangle in $U\cup V$ crosses, since the two maxima then unite. A marked crossing edge alone forbids nothing. See also [Gluing §2](../../Gluing.md).

## 2. The joint inequality

Assume from here on that $2\le a,b<C$ and $a+b=C+1$. Write $t_U,t_V$ for the minimum numbers of vertices meeting every respective ambient top. Deleting such a set leaves ambient rank at most $a-1$ or $b-1$. Put
$$
 c_U=u-M(a-1),\quad c_V=v-M(b-1),\qquad
 e_U=M(a)-u,\quad e_V=M(b)-v .
$$
The $c$ values can be negative. By induction $c_U\le t_U$, $c_V\le t_V$ and both $e$ values are nonnegative. A cheaper intrinsic deletion or a larger constructed comparison at a lower budget improves the same bounds.

The following are independent sufficient tests, with the first two coming from one drop and the last from two.
$$
\begin{aligned}
 s+c_U &\le \min(a-1,b)+e_V,\\
 s+c_V &\le \min(a,b-1)+e_U,\\
 s+c_U+c_V &\le m+3 \qquad(\max(a,b)\ge3).
\end{aligned}                                                       \tag{3}
$$
Indeed use the ordinary merge at $(a-1,b)$ or $(a,b-1)$, or (2) at $(a-1,b-1)$ with the smaller budget first. This proves (1) by integrality. When $a=b=2$, $C=3$, the whole host has a good signing by the elementary link argument in [Interface §2](Interface.md), so there is no exception to (1) at failure.

In particular $s+t_U\le\min(a-1,b)$ suffices, and likewise on the other side. If a single crossing constraint witnesses every top pair, **all** its points on each side occur in every top there, so both costs are one. If either block already drops rank on recomputing markings, its $c$ is at most zero. At the target $s\le m-2$ one can therefore assume both intrinsic ranks are full. For a first failure one can rerun the conflict count below using just the two families of intrinsic full tops, or any larger subfamilies of ambient tops containing these. To justify this variant, after hitting all intrinsic tops take the induced subgraph of the block with the hit removed. A safe set there stays safe in the original induced block.

### Counting conflicts rather than endpoints

Let $E_1,\ldots,E_k$ be any list of crossing ambient bare pairs and triangles in $U\cup V$ such that for every pair of tops $A,B$ some $E_i\subseteq A\cup B$. Such a list exists since $|A\cup B|=C+1$. We can discard redundant conflicts. For a top on one side its trace is the set of indices for which it contains **all** points of the constraint on that side. Write $\mathcal F_U,\mathcal F_V$ for the trace families. They are cross-intersecting, and for a bare matching these are just matched endpoint traces.

Let $h_U,h_V$ be minimum hitting sizes on indices. One point per selected index on the relevant side hits all its tops. Every $U$ trace contains at least $h_V$ indices. Avoid any $h_U-1$ indices with a $U$ trace, which is possible by minimality. Hence
$$
 t_U+t_V\le h_U+h_V\le k+1.                                      \tag{4}
$$
In a matching the unrestricted costs also obey $t_U\le b$, $t_V\le a$ by taking mates of a single opposite top. More generally (4) applies to any certified list of products of subfamilies covering the top pairs, provided each factor has a point common to its members. For example conflicts may be grouped when both factors can be enlarged to the families containing one respective representative and the enlarged products still witness violations.

Equations (3)–(4) prove the stated $s+k$ bound. They also give a condition with no count of crossings. At $s\le m-2$ it suffices that $t_U+t_V\le5$. In particular two costs of two, or two and three, work even in a balanced split with neither block having a forced point. For unequal ranks the cost on the larger block alone may be two.

## 3. Tight lists and five constraints

Suppose $s=m-2$, $k=5$ and comparison fails. Smaller $s$ was covered above. All inequalities in
$$
 6\le c_U+c_V\le t_U+t_V\le h_U+h_V\le6
$$
are tight, with equality termwise on the two sides. The next observations apply for any $k$ with $t_U+t_V=h_U+h_V=k+1$.

* Every set of $h_U$ indices hits the $U$ tops. Every set of $h_V$ indices occurs as an **exact** $U$ trace by avoiding its complement. The reversed statements hold too.
* If both costs are at least two, the constraints are vertex-disjoint. Two sharing a $U$ point could be included in an $h_U$-set, saving a point in its realization as a transversal. The same holds on $V$.
* When both costs are at least two, choose one representative on each side of each constraint. Every $U$ maximum contains at least $h_V$ of its representatives, and every $h_V$-set of representatives is simultaneously safe. The analogous facts hold on $V$. These assertions concern actual host incidences, even when a constraint is a triangle.

Order $a\le b$. At failure each cost is at least two, and for $a<b$ the larger block has $t_V\ge3$ by (3). Thus $(t_U,t_V)$ is $(3,3)$ or $(2,4)$ for unequal ranks. We prove $e_U\ge t_V-2$ in both cases, precisely enough to drop $V$ in (3).

**Three and three.** The five $U$ representatives induce a triangle-free graph with all edges ambient-marked. If some three are independent, attach a new point to those three only in $G[U]$. Its contacts are bare and hit every top. Otherwise the graph is a five-cycle. Indeed each neighbourhood has size at most two, and the non-neighbours other than the vertex form a clique of size at most two. Attach a new point to the whole cycle. This is $K_4$-free and every old ambient top contains an edge of the cycle, making a triangle with the new point. In either construction no old ambient bare edge becomes marked. Every safe set in the new host has at most $a$ points. Induction gives $e_U\ge1$.

**Two and four.** The same five-point graph is triangle-free. It has two disjoint nonadjacent pairs. Otherwise every pair of edges in its complement intersects, so all complement edges lie in a star or a triangle, leaving a triangle in the original graph. Add two adjacent points with these disjoint independent pairs as their respective rows. No new triangle occurs. Each row hits all tops since they use at least four representatives. At most one new point is usable, giving $e_U\ge2$ by induction.

These proofs apply with the roles reversed whenever the corresponding costs occur. This finishes the unequal-rank assertion. At equal ranks the tests are short by **at most one vertex**. The first unresolved list size for this method is five at $a=b$, $s=a-2$, with costs $(2,4)$ up to exchange or $(3,3)$. Necessary equalities include
$$
 \begin{gathered}
 u=M(a-1)+t_U,\qquad v=M(a-1)+t_V,\\
 M(2a-1)=2M(a-1)+a+3,\qquad M(a)-M(a-1)\le4 .
 \end{gathered}                                                     \tag{5}
$$
For the second line, (2) reaches exactly $u+v+s-1$ using the first line, and any larger order suffices. Merging at $(a-1,a)$ gives the gap bound. The $\max(a,b)=2$ exception never arises here. Conversely a cost of four forces $M(a)\ge M(a-1)+4$ by the order of that block. For $(3,3)$ the extra point on either side gives the same lower bound. Thus **every five-constraint exception requires a gap of exactly four**. There is a further constraint on the lower ranks. In (2a) take $p=q=a-1-i$, $j=1+2i$. Comparing with (5) shows
$$
 M(a-1)-M(a-1-i)\ \ge\ \lceil 7i/2\rceil\qquad (1\le i\le a-3).
$$
In particular the preceding gap is at least four for $a\ge4$. These are deductions under failure, with no assumed gap theorem.

## 4. What to pass to synthesis

Use (2) as a second merge option with one spare unit. For a partition first test (3) with actual rank drops, then count only conflicts still needed for the top pairs. At target debt a failure has
$$
 k\ge m+3-s,\qquad c_U+c_V\ge m+4-s .
$$
At equality in the list bound both costs are at least two by the single-drop tests, so use the disjointness and exact trace conclusions of §3. The small-cover, near-maximum, and repeated-split tests in [Interface](Interface.md) can then be run on each surviving partition, including after moving the interface. They do not rely on simultaneous realization of rows in two unrelated inductive comparisons.

**First open implication.** For the five disjoint conflicts in (5), can one improve either rank-drop order by one, or gain one beyond (2) on a constructed pair of blocks? In particular for a bare matching the two minimum trace layers would have to be the complete complementary-size layers on five labels. The arbitrary matching and general separator target remain open. The [family with expensive transversals](Cubes.md) refutes a bounded deletion-cost shortcut. It satisfies the comparison.

## 5. Provenance and status

The refreshed fork branch `research/rr-36-synthesis` and the supplied reference both gave `382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b`, with no intervening changes. Work started in a separate sparse checkout on the previously absent `research/rr-39-separator`. The only report directory is `RamseyRelative/Parallel/39-separator/`. The inputs are the [Round 3 synthesis](../36-synthesis/README.md), [Gluing](../../Gluing.md), [Live](../../Traces/Live.md), [Switch](../../Traces/Switch.md), [Credit](../../Folding/Credit.md) and [Contact](../../Contact.md). No historical overlay is needed.

All new results are paper arguments. There is no numerical search or negative computational claim, no solver dependency, and no new kernel-checked result. No build or computation is needed to verify the proofs. For a repository check from the root with this branch checked out run

```bash
base=382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b
git diff --check "$base" HEAD
git diff --name-status "$base" HEAD
git log --format='%H %P' "$base"..HEAD
```
