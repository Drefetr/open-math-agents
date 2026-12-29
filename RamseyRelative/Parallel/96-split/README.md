# 96 · Retaining shared contacts with two copies

**The proposed cover rule is false.** A covered endpoint can be selected with a copy when another row contact marks its spoke. Even the proposed bipartite starting hypothesis can fail for **every** choice of subrows on the unchanged old graph. [Examples](Examples.md) gives a 23-vertex obstruction, a triple version and a sharp deletion family.

**Replacement theorem.** On a fixed old graph and with the prescribed site edges bare by row disjointness, §2 characterizes simultaneous restoration of every used group in every safe selection. With old support prescribed this takes only binary clauses. There is a single sufficient binary test without guessing support, and, for independent roots, exact binary tests for identical rows or for split rows when the root overlap graph is bipartite. At a first failure the minimum extra deletion for any of these sufficient constructions satisfies

$$
 L+|X|\ \ge\ 1+\Delta(C)+t+2. \tag{1}
$$

For independent roots, §§3–5 give link walks witnessing failure, a common deletion bound and simultaneous tests on the whole remainder. [Equality](Equality.md) proves an additional obstruction on the actual domains of 79. For a tight loss nine every residual cover vertex forces an odd walk **supported inside the same remainder**. With endpoint-containing covers on both sides, each side forces a pentagon with all five supports in that remainder. Universal exclusion of loss nine is open.

**Both covers containing the opposite endpoint.** [The two-pentagon supplement](Pentagons.md) excludes $C=12$ in this equality case. It uses both supported cycles on one remainder to find a pool of at least **16** vertices. A triple from this pool can afford **two** additional deletions with the four indicated cover labels. The joint collision bound in (7) applies to every independent triple and has a full-row version for safe sets. The general existence of a successful triple remains open.

## 1. Setting and construction

Use finite simple $K_4$-free graphs. An edge in a triangle is marked and every other edge is bare. A safe set avoids triangles and bare pairs. $S$ denotes its maximum size, $\rho$ a maximum on a domain under ambient markings. Recompute markings after edits. Intrinsic safety on an induced domain implies ambient safety. A top is an attaining set.

Write $M(r)=R(3,r+1)-1$, $M(0)=0$, $\Delta_j(r)=M(r)-M(r-j)$ and $\Delta=\Delta_1$. At the least failing cap take $C\ge12$, $n=M(C)+1$, $q=C-2$, as in [94, Bridge §§1,4,5,7](../94-synthesis/Bridge.md). The induction hypothesis below $C$ gives only order bounds. In this file no optimization of marks or bare edges is needed.

Take induced $R$ of order $n-L$ and $S(R)\le q$. Fix intrinsically safe $P=\{x_i:1\le i\le t\}$, $t\ge1$, delete any $X\subseteq V(R)\setminus P$, and put $T=R-(P\cup X)$, $N_i=N_R(x_i)\cap T$. The link at $i$ on $T$ is $T[N_i]$. Bare root contacts always refer to **$R$**, even when a witness has been deleted.

Use the sites of [93 §4][93]. Take two shores indexed by $b=0,1$, each with an empty site $w_b$ and a copy $i_b$ of each group. Put in all cross edges except $i_0i_1$ for each $i$. A copy $c=i_b$ has arbitrary row $A_c\subseteq N_i$ of old neighbours, and the two $w$ rows are empty. Keep $T$ unchanged for now. Require disjoint rows across site edges.

Every site edge is bare, since the site graph is bipartite and its ends have disjoint rows. A $K_4$ with a site would thus use exactly one site, impossible because each link lies in a neighbourhood in $R$ and is triangle-free. Every new witness of an old edge stands in for an old root. In particular an edge bare in $R$ cannot acquire a mark. The old part of a safe selection is safe in $R$.

Call a selection **restorable** when its old part together with all the distinct roots of its used groups is safe in $R$. If it uses $k$ groups, the sites number at most $k+1$. Indeed with an empty site selected the selection lies on its shore among the sites. Without one, either it lies on one shore or it uses just the two copies of one group. Thus universal restoration gives cap at most $q+1$. The order is $n-L-|X|+t+2$. Smaller-cap comparison gives (1). In particular $L+|X|\le\Delta(C)+t+2$ is a contradiction. At $L=9$ feasibility on a triple with no deletion suffices since $\Delta(C)\ge4$.

## 2. Which contacts actually block a selection?

Write $a_c(u)=[u\in A_c]$ and
$$
 s_c(u)=\bigvee_{v\in N_i\cap N_T(u)}a_c(v),\qquad
 B_c(u)=a_c(u)\land\neg s_c(u).
$$
Here $s_c(u)$ tests for a neighbouring contact even if $u$ itself is omitted. Exactly $B_c(u)$ makes the spoke a bare pair. Two sites in distinct groups are compatible if they are nonadjacent, here precisely when on the same shore.

**Local restoration lemma.** Subject to row disjointness across site edges, all selections are restorable if and only if the following hold.

1. At every copy include every $R$-bare contact in $T$.
2. At each copy $c=i_b$, for each link edge $uv$ **marked in the output**, require
   $$
   (a_c(u)\land a_c(v))\lor B_c(u)\lor B_c(v). \tag{2}
   $$
3. For adjacent roots $x_i,x_j$ and compatible copies $c,d$, require $B_c(u)\lor B_d(u)$ for each $u\in N_i\cap N_j$.

Indeed a copied $R$-bare spoke is bare. The three tests rule out respectively a bare pair, a triangle through one restored root and a triangle through two. Other conflicts are excluded by §1 and safety of $P$. For necessity use a single copy with its missed contact, a single copy with the supported old pair failing (2), or the two compatible copies with the common point. Each is a safe selection whose restoration fails. This proves an equivalence for **restoration**, which is stronger than the cap inequality.

### Binary clauses

Disjointness uses $\neg a_c(u)\lor\neg a_d(u)$, and bare contacts use positive units. The originally proposed clauses also impose $a_c(u)\lor a_c(v)$ on every link edge and $a_c(u)\lor a_d(u)$ at common tips. Call this the raw system. Those last two covers fail to check spoke support.

For (2), abbreviate $a=a_c(u), b=a_c(v), s=s_c(u), t'=s_c(v)$. The exact clauses are

$$
 (a\lor b),\qquad (s\Rightarrow b),\qquad(t'\Rightarrow a).
$$

If one endpoint is missing, the other must be present and isolated in the row. Each implication expands into one binary clause per witness. For a common tip use $a,b$ for the two incidences there and $s,t'$ for their respective support tests. Distribute

$$
 (a\lor b)\land(a\lor\neg t')\land(\neg s\lor b)\land(\neg s\lor\neg t').
$$

The last term forbids each pair of putative witnesses. These are precisely the two equivalences in [Split96.lean](Split96.lean).

* **All edges.** Apply (2) to every link edge. This single 2-CNF is sufficient.
* **Allow lost support.** Predeclare any old link edges with no witness in $T$ as skipped. For each such $uv$ forbid co-copying at **every** row containing both as candidates, by $\neg a_c(u)\lor\neg a_c(v)$. Omit (2) there, but keep every edge in spoke-support tests. Apply (2) to all other link edges. A skipped edge is bare in the output. Conversely, any universally restoring assignment passes the system that skips exactly its unsupported link edges. The union over declarations is exact. This argument makes no claim that the union is one 2-CNF.
* **Identical rows, independent roots.** Identify the two copies of each group. Test (2) just on links supported in $T$, and forbid co-copying each edge of two or more root links. Indeed co-copying that edge in one group would leave both endpoints absent at another by disjointness, failing (2). A newly marked edge in just one link is copied whole at both of its copies. This is a single exact 2-CNF for this restriction.
* **Bipartite overlap, independent roots.** Join groups sharing an old contact. When this graph is bipartite, any successful restoration with split rows yields one with identical rows. At each root take the copy indexed by its proper colour and duplicate it. The chosen rows are disjoint. Supported old pairs can only lose support, and the row tests at a retained copy do not change. This proves the exact test just given also decides existence here.

The unchanged old graph matters. For example if every link edge is bare in $T$, one may **erase all those edges** and use the raw system. No old triangle disappears, and every erased edge was marked in $R$. Now every row is independent, so its contacts are bare. A restored triangle through one root, including one with an erased opposite edge, is blocked by the raw cover. The same holds at common tips. This gives (1) for this edit. The counterexamples in [Examples](Examples.md) do not contradict it.

More generally preselect **any subset** of $T$-bare link edges to erase, and compute the support disjunctions on the edited old graph. At each erased $uv$ require $B_c(u)\lor B_c(v)$ at every copy of **each** root whose link contained $uv$. This distributes just as the common-tip clauses do. Keep the bare units and all other tests, including (2) for the retained supported edges. The same proof works because the erasures destroy no old triangle, each erased pair was marked in $R$, and every possible restoration triangle on an erased pair has a blocked endpoint. Thus the rule also allows partial loss of support. One must still forbid co-copying any retained edge declared unsupported.

## 3. Independent roots and constructive choices

For the raw system, assigning every private contact twice and every shared contact to its colour copy works under the proposed hypothesis. All bare contacts are private, any link edge with two shared ends joins opposite colours, and different groups only share a label on the same shore. The preceding edit proves the comparison consequence when all link edges lose support in $T$. On unchanged $T$ the proposed assignment can fail.

Here is a constructive correction on unchanged $T$. In each connected nontrivial link component at each copy the all-edge test allows precisely the full component or one shore of a bipartition. Indeed a copied endpoint forces every endpoint two steps away by (2). This propagates along every even walk. In a connected nonbipartite component an odd cycle permits both parities, and each edge needs an endpoint. On a bipartite component either side alone works because its spokes are bare. Shrink any full bipartite component to one shore and drop every optional isolate. This preserves the all-edge test and can only help disjointness. Keep all bare contacts, necessarily isolates. Independence of $P$ removes the common-tip test.

Consequently one can colour **whole link components meeting shared points**, including private paths, using consistent colours at shared points. Give each such contact only to its colour copy, and copy components off the shared points fully. This works when the indicated union is bipartite and shared contacts are marked in $R$. A shared optional isolate may be dropped instead. More generally one can choose either side separately at each copy. Bare or nonbipartite incidences are compulsory at both copies, forcing every other group to omit that point. Two compulsory incidences there already conflict. This handles component orientations and bare incidences without any signing assumption.

## 4. Conflicts and the cost of one common deletion

For any fixed binary system put arcs $\neg l\to m$, $\neg m\to l$ for each clause $l\lor m$, using $l=m$ for units. A conflict consists of paths in both directions between a literal and its negation. Necessity is immediate. Conversely, in the absence of such paths, order the strongly connected components topologically and make the later of each complementary pair true. Reverse complement arcs show that no true literal leads to a false one.

For independent roots the following projects the paths to the old graph. In the raw system a present incidence can force an absence at another root at the same shared label, changing copy bit. An absence forces a presence along an edge of its own link, keeping the bit. A bare unit reverses absence at the same incidence. The corrected all-edge system adds presence propagation along two steps of a link, and the reverse absence propagation. These lists exhaust its arcs. Thus a projected conflict is two walks from opposite signs of the same root incidence back to their own label and root with reversed sign, each with an **even** number of root changes. Walks may repeat vertices. Each root change uses an actual shared point, each link step an original triangle, and each unit an original bare spoke. Conversely these labelled walks lift by starting both at bit zero. This also describes the raw projection by suppressing the extra propagation moves.

Equivalently after the normalization in §3, an oriented side is a literal, its opposite side its negation. At a shared point, choosing its side forces the other root onto the opposite side at the opposite copy. Traversing that component to a next chosen contact uses an odd link path. A compulsory contact pins the competing choice at both bits. Thus a chain joining forced choices incompatibly, or two mutually contradictory even-change paths, suffices. Use the uncontracted walks for deletion, since deleting a vertex can split a component.

Let $\mathcal W$ consist of the sets of **old labels** used in paired conflicting walks of the all-edge system before deletion. Include all middle vertices of two-step moves and all clause witnesses, choosing a realization of every arc. Then
$$
 \min\{|X|:\text{all-edge system feasible after }X\}=\tau(\mathcal W). \tag{3}
$$
Here $\tau$ means hitting number. All bare units refer to $R$, and surviving clauses are exactly those with some surviving realization. A conflict after deletion therefore lifts to one missed pair of walks, and vice versa. The same proof covers safe nonindependent $P$ by adding the common-tip clauses with all their witnesses. It applies separately to the raw system, with no comparison inference for that system alone.

**Explicit upper bound for independent $P$.** Use identical rows. Independently choose a fair side of each bipartite nontrivial link component at each root. At a label $u$ let $f_u$ count compulsory incidences and $d_u$ the incidences with a side choice. Optional isolates are absent. Delete a label exactly when at least two groups chose it. For $f=f_u,d=d_u$ the probability is

$$
 p_u=\begin{cases}
 1 & f\ge2,\\
 1-2^{-d} & f=1,\\
 1-(d+1)2^{-d} & f=0.
 \end{cases}
$$

Each label uses independent choices across roots. Linearity gives $\tau(\mathcal W)\le\lfloor\sum p_u\rfloor$. Fixing each choice to minimize conditional expectation constructs the bound. Restrict the chosen rows to the surviving labels, which preserves (2) on every surviving edge. For arbitrary safe $P$, deleting all shared labels always suffices by full rows. Either upper bound $U$ yields comparison if $L+U\le\Delta(C)+t+2$.

At loss nine this forces $\sum p_u\ge t-2$. In particular for any independent triple with every shared incidence in a bipartite nontrivial component, let $n_j$ count labels of multiplicity $j$. Necessarily $n_2+2n_3\ge4$. At equality only $n_2=4$ is possible.

* With two triple labels, a root may omit both unless they lie on opposite shores of one component. If at most two roots have this constraint, give them different labels with identical rows. If all three do, put the first label at copy zero in every group and the second at copy one.
* With one triple and two pair labels, equality in the probability bound requires the three collision events to be disjoint and exhaustive. Either pair event must force both its incident roots to omit the triple label, since the third root can independently take it. Hence at each incident root the pair side is exactly opposite the triple side in the same component. Making all roots omit the triple now causes both pair collisions at once.

[Examples](Examples.md) shows sharpness for universal restoration. No obstruction count here is a lower bound for arbitrary rewiring.

## 5. Simultaneous tests on one full-order remainder

At $L=9$, induction and the two four-point gains force $|R|=M(q)=N$ and $\Delta(C)=\Delta(C-1)=4$. For each vertex $x$ of $R$ choose **one** normalized identical row $U_x$ as in §3 in its full link. These choices remain valid simultaneously on every independent triple, since removing the other two roots removes no neighbour. Form $H$ on $R$ by adding the pairs with $U_x\cap U_y\ne\varnothing$. Every independent triple of $H$ would work. Consequently $\overline H$ is triangle-free for **every** choice.

For a pointwise test fix any $x,U_x$. For each nonneighbour $y\ne x$ admitting a row avoiding $U_x$, condition its fair choices on avoidance. This is possible exactly when no compulsory incidence lies in $U_x$ and each flexible component meets $U_x$ on at most one shore. Write $p_{yu}^x$ for the resulting probabilities in $\{0,1/2,1\}$. For every nonadjacent pair of such $y,z$,
$$
 \sum_{u\notin U_x}p_{yu}^x p_{zu}^x\ge1.
$$
Otherwise two independently conditioned rows can avoid one another as well.

For a global test let $p_{xu}$ be the unconditioned probabilities, with value zero for noncontacts. Put
$$
 D=\sum_u\sum_{\substack{\{x,y\}\subseteq N_R(u)\\xy\notin E(R)}}p_{xu}p_{yu}.
$$
This upper bounds the expected number of edges added to $R$. Define
$$
 m=\lfloor N/2\rfloor,\qquad
 \lambda(a)=\min\{h\ge1:a\le h+M(h-1)\}.
$$
Then
$$
 e(R)+D\ \ge\ \binom N2-\lfloor N^2/4\rfloor+\lambda(m). \tag{4}
$$

**Proof.** Fix the rows. We bound the triangle-free graph $J=\overline H$. The elementary bound on any triangle-free graph of order $l$ is $l^2/4$. Indeed the neighbours of a maximum-degree vertex are independent, so the sum of degrees outside this neighbourhood upper bounds the edge count by $d(l-d)$.

If $J$ is bipartite with smaller shore $a\le m$, let $k$ count crossing edges of **$R$**. For $a>0$ we have $k\ge\lambda(a)$. This is immediate if $k\ge a$. Otherwise remove one endpoint per crossing edge, taking their union of size at most $k$. The remaining two nonempty domains have no edge between them, so their positive intrinsic ranks $p,r$ sum to at most $q$. Each has order at least $a-k$ and their total is at least $M(q)-k$. Both ranks cannot be at most two since $M(2)=5$ and $N-k>N/2\ge 45/2$ by [94 §1](../94-synthesis/Bridge.md). Smaller-cap comparison and the merge therefore give
$$
 k\ge M(q)-M(p)-M(r)\ge\min(p,r)+1,\qquad a-k\le M(k-1).
$$
Consequently $e(J)\le a(N-a)-\lambda(a)\le m(N-m)-\lambda(m)$, since the quadratic increases by at least one per step up to $m$ and $\lambda$ increases by at most one. An empty shore gives zero edges.

Otherwise take a shortest odd cycle, of length $g\ge5$. It has no chord. Each outside vertex has at most $(g-1)/2$ neighbours on it. Thus
$$
 e(J)\le (N-g)^2/4+(N-g)(g-1)/2+g\le N^2/4-N/2+5/4.
$$
This too is at most $\lfloor N^2/4\rfloor-\lambda(m)$ since $m\ge22$ and $\lambda(m)\le\lceil(m+1)/2\rceil$ by $M(h-1)\ge h-1$. Taking expectations proves (4). The gain is at least six, using $M(4)\le13$ as in 94 §4. A violation of either simultaneous test excludes loss nine even if other triples have long conflicts.

## 6. Scope, reproduction and hand-off to 111

The first unresolved implication is to force a successful triple or a different affordable construction on some actual equality remainder. Neither a feasible raw system nor its failure decides comparison. In particular a common bare contact can give an immediate obstruction on a triple. The tests do not show that all triples can be obstructed at the required order, or that this is impossible.

**For 111.** Keep $H,F_x,F_y$ of 79 fixed on one domain at a time. Use [Equality §§2–4](Equality.md) to require supported odd walks at *each* cover label and, when applicable, the two supported pentagons. Test the conditioned rows of §5 on their actual witnesses. Count repeated contacts once in (3). The comparison threshold is $t-3$ affordable deletions at $L=9$. A failure of the local restoration test leaves open other constructions and rank arguments.

**For 111 in the both-covers case.** Start with [Pentagons §§3–5](Pentagons.md). In this construction inequality (5) replaces the ordinary deletion threshold. Keep the same four additional labels when choosing the pool and counting the union of collisions. Each central edge also resists every partial signing inside its own one-end domain.

**Evidence.** The graph theorems are paper proofs. [Checks](Checks.md) separates the independent finite controls, the five standalone Lean lemmas and the source pins.

[93]: https://github.com/Drefetr/open-math-agents/blob/fcb01ea387cb964319f4c494297b63a7122797f7/RamseyRelative/Parallel/93-twostep/README.md
