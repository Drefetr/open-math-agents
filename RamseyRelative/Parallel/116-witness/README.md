# 116 · Removing the common witness without losing a vertex

Base **6c673c32fa0c636a110600bbd9a2e112e86d5bea** on research/rr-joint-repair.
The source refresh matched the pin. The assignment branch was absent.

**Fully interconnected copies.** [Section 9](#9-fully-interconnected-embeddings-are-excluded) rules out the entire §8 configuration. Delete the common tip and add three sites at cap $C-3$. No separation assumption is needed.

**Overlap.** [Section 8](#8-overlapping-copies-at-the-common-witness) excludes overlapping copies glued through the same fifteen labels. It also gives a necessary hit of size at least 30 for embedded copies.

**First failure.** [Section 7](#7-first-failure-excludes-the-construction-of-6) excludes the individual edge gluings and gives necessary crossing constraints for embedded copies.

**Continuation.** [Section 6](#6-a-shared-sole-witness-does-not-suffice-continuation) proves that the shared sole-witness hypothesis alone is insufficient, even for a simultaneous erasure anywhere in the exterior.

**Result (paper).** In the linked [GuardFamily §4](../../JointRepair/GuardFamily.md)
for every $t\ge21$, erase just $zs_u$ in $G[D]$. Add two nonadjacent
vertices on $H$ and $F_u$ respectively. This has order $2t+46$ and
exact safe cap $t+27=C-3$. Erasing $zs_x$ instead and using $F_x$
works too. One edge is optimal among erasures for the fixed Guard return.
Below we give structural conditions for the same saving with a transversal
of witnesses, including an arm test requiring no search over signs.

## 1. What the edit must preserve

Use the exceptional bare five-tip hypotheses of
[Guard §2](../../JointRepair/Guard.md), including its root incidences.
In particular $D=V\setminus(X_j\cup X_k)$ has order $n-15$,
$H=D\cap T_{vw}$ includes $p$, $T=D\cap T_{ux}$ has size four,
$Q=T\setminus H$, $J=T\cap H$ and $R=D\setminus(T\cup\{p\})$.
For $r=u,x$ respectively take $c=y,l$. Write
$P=D\cap N(r)$, $L=G[P]$, $F=P\cap N(c)$ augmented by $p$ at $u$.
Thus $F$ is independent and includes all bare contacts of $r$ in $D$.
The shores of $L$ are $T$ and $P\setminus T$, with $p$ isolated if present.
This uses the full arm, without choosing enlargements of the crossing
sets $A,B$ of [Bare §2](../../JointRepair/Bare.md).

For **every** edge $ij$ of $L$ store
$$W_{ij}=D\cap N_G(i)\cap N_G(j).$$
These sets miss $P$ by clique exclusion. Consider first simultaneous
erasures $E$ of edges marked in $G[D]$, leaving $L$ intact. In
$K=G[D]-E$ the complete updated record is
$$ W'_{ij}=\{d\in W_{ij}: id,jd\notin E\}.$$
Write $M'$ for the link edges with nonempty updated record. Start $X=F$
and iterate $X\gets X\cup N_{M'}(N_L(X))$ to stability.
Failure means $X$ contains an edge. Equivalently some simple odd
$F$-to-$F$ path still has every even step in $M'$. Indeed concatenate
the two even derivations to an internal edge of $X$, reversing the
second. Repeats cut out even segments by bipartiteness. Conversely
the even prefixes force the penultimate point. This is the
[paths.py](../../JointRepair/paths.py) test. Orient paths from the
non-$T$ shore. The possible lengths are 3, 5 and 7. Thus a cut must
empty **all** witnesses of at least one even edge on **each** path.
Erasing a witness on an odd edge alone has no effect on this test.

**Projection lemma.** If $X$ is independent, take
$U=P\setminus N_L(X)$. One may further omit any points outside $X$
isolated in $M'$. Attach independent sites $h,b$ with rows $H,U$.
Require every triangle of $G[D]$ lost to $E$ to contain a retained
edge bare in the **final** graph. Then the cap is at most $C-3$.

Indeed both rows avoid triangles, so the graph is $K_4$-free.
No ambient bare edge in $D$ was erased or promoted, since $H$ is
independent and any edge inside $U$ had ambient witness $r$.
The lost-triangle condition therefore projects every exterior selection
to ambient safety. It is also necessary for this identity projection
with no sites selected, since otherwise the lost triple itself is safe.
An edge bare in $K$ inside $U$ gains a mark and cannot pay this charge.

Return $y,l,v$ always, $w$ for $h$, and $r$ for $b$.
As in Guard §2, the returned roots are safe, the base three have
no exterior conflicts, and adding $w$ only requires excluding $H$,
done by bare spokes. The extra root's bare contacts and crossing tips
are excluded by bare spokes to $F\subseteq X$. All spokes to $X$
are bare since its link neighbours were omitted. A selected link
edge with $b$ cannot be internal to $U$ by the site triangle.
Otherwise it needs support in $K$ since neither site supports it.
An omitted end incident to $M'$ belongs to $N_L(X)$, forcing the
other end into $X$, impossible. Thus for zero, either one, or both
sites the gains in old labels are respectively 3, 4, 4, 5. This proves
the lemma for $S(G)\le C$.

## 2. Single witness and bounded sets

**Single spoke.** Suppose $s\in P\setminus F$, $z\notin P$ in $D$,
and every obstructing path has an even edge $si$ with $W_{si}=\{z\}$.
If $D\cap N(s)\cap N(z)$ is nonempty and consists entirely of points
$i\in P$ with $W_{si}=\{z\}$, erase $zs$. The cut succeeds.
Every lost triangle $zsi$ has $si$ bare afterwards. All link edges at
$s$ unsupported after erasure suffice to omit $s$ from the row
(it cannot enter $X$). More generally when some remain supported,
check that $s$ or $i$ is omitted for each such blocker, or that another
edge of that triangle is finally bare. The cut hypothesis alone
does not certify projection.

**Simultaneous thinning at the arm contacts.** For each
$s\in P\setminus(T\cup F)$ inspect $K_s=G[D\cap N(s)]$.
Call $s$ eligible if every nontrivial component meeting $P$ is
bipartite with all its $P$ points on one shore (per component).
For each eligible $s$ keep that shore and erase the spokes from $s$
to the other shore in those components. Leave other components alone.
This works simultaneously for **all** eligible $s$.

Indeed the centres are independent. Every erased spoke was marked,
no link edge was erased, and each lost triangle contains just one
centre. Its retained centre spoke is bare since all possible witnesses
lay on the erased shore. Every link edge at an edited centre now has
empty record, including those originally unsupported. No other link
record changes since each erased edge has just one endpoint in $P$.
Omit all edited centres from $U$ as allowed in §1. Their bare spokes
stay bare, even to points outside $P$. This proves the claim by the
projection lemma whenever the new closure succeeds.

Consequently in a first failure at the budget of §4, **on each arm**
there must be a supported path whose every even step ends at a
non-$T$ contact with a touched odd cycle or two $P$ points at odd
distance in a bipartite component of its neighbourhood in $D$.
Here a touched cycle means one in a component meeting $P$.
Take a shortest surviving path, so no internal point is forced
(an odd subpath to an endpoint would suffice). Each even step ends
at an ineligible centre, proving the assertion. This also proves
completeness for the operation of fully thinning any subset of
eligible centres, by monotonicity of the support records.

In particular let $Z\subseteq D\setminus P$ have size at most $k$,
including $k=1$. Suppose every path has an even step $is$ with
$\varnothing\ne W_{is}\subseteq Z$ ending at an eligible centre.
Then the return is affordable, regardless of the number of paths.
For a version erasing **only** spokes to $Z$, require that at each
chosen centre the union of the opposite shores above is contained
in $Z$. A simple sufficient case is that all nontrivial components
meeting $P$ there are stars centred in $Z$ with leaves in $P$.

**Thinning directly at witnesses.** Alternatively, for independent
$Z$ take any bipartite components with edges in each $G[D\cap N(z)]$,
$z\in Z$, and erase spokes to one shore per chosen component.
The same independent-centre argument applies. Here $z\notin P$
automatically protects the retained bare spoke from the second site.
For a particular path edge $ij$, killing witness $z$ is equivalent
to choosing the component containing $ij$, independent of shore.
Thus choosing all bipartite components is strongest for this operation.
For one common sole witness it suffices that every path has such an
even step in a bipartite component of its link.

For arbitrary bounded $Z$, even with edges inside it, the following
finite test is exact for partial erasures incident to $Z$ with identity
projection and these fixed returns. Enumerate subsets of the marked
edges of $G[D]$ incident to $Z$, then all $U\subseteq P$. Skip a failed
closure. Require the final lost-triangle test, bare spokes to $F$,
and for each $ij\in M'$ either both ends copied or a bare site spoke
at one end. These conditions suffice by the proof in §1. They are
necessary by selecting the lost triple alone, $b$ with one forced
point, or $b$ with the supported pair respectively. Bare spokes to
$F$ propagate to $X$ by the same pair test, justifying the skip.
This is a specification, with no claim of polynomial running time.

## 3. The linked family

Write $s=s_u$ or $s_x$ and $I=A_1$ or $B_1$ respectively in
GuardFamily notation. The entire link record on each arm is

| Edge | Number | Witnesses in $D$ | After removing $zs$ |
|---|---:|---|---|
| $iq_0$, $i\in I$ | 5 | $\{z\}$ | $\{z\}$ |
| $sq_0$ | 1 | $\{z\}$ | empty |
| $sq_1$ | 1 | $\{z\}$ | empty |

Indeed the only contacts across the shores are the listed joins.
For $iq_0$ the block contacts miss $q_0$, the other arm's ordinary
neighbours of $i$ miss $q_0$, and the $A_1,H_0$ join was removed.
The extra neighbours of $s$ in $D$ are $B_0$ or $c_a,d_a$ besides
$z,q_0,q_1$, and miss both tips and $z$. Hence the full common
neighbour set of $z,s$ in $D$ is exactly $\{q_0,q_1\}$.

The nonisolated forced labels are $I$ and $q_1$. All five paths
are $i,q_0,s,q_1$, by the tree structure. In particular the
middle edge, unlike a single first edge, cuts them all. After erasure
$X=F$, $N_L(X)=\{q_0,s\}$ and $U=F$. The two lost triangles
are blocked by $sq_0,sq_1$, both finally bare. In particular $q_1$
is copied but $s$ is not. The $H$ row is unchanged. This is also
a star at the arm contact in §2. Without an edit the supported paths
forbid the fixed rule by the pair test, proving one-edge optimality.

For equality, take $E_1$ of GuardFamily §3 with the $e_a$ part omitted.
It avoids both tips $q_0,q_1$ and $z,s_u,s_x$. It loses no support
on a selected pair, so its $t+27$ labels are safe without either site.
The construction is local, with no assumption that this family is
a first failure.

## 4. Price of deleting a label

Under the least failing cap hypothesis use $n=M(C)+1$, $C\ge3$,
$\Delta_3(C)\ge13$ and smaller-cap order comparison as in
[Returns §§1–2](../111-synthesis/Returns.md). With $d$ deleted labels
and two sites the order at cap $C-3$ is
$$n-13-d=M(C-3)+\Delta_3(C)-12-d.$$
Thus $d\le\Delta_3(C)-13$ suffices. All erasures above have $d=0$.
No minimum-mark or equality induction is used.

At $|D|=M(C-3)-1$ outright deletion of $z$ leaves only $M(C-3)$
after both additions. Here is a separate exact repayment test.
After deleting $z\notin P$ recompute the records and closure on the
remaining graph, restrict $H$ as well, and suppose the return succeeds.
Call the resulting graph $B$, of cap at most $C-3$ by §1
(deletion loses no triangle on surviving labels). A third site
with independent row $I\subseteq V(B)$ works exactly when $I$ hits
every safe $(C-3)$-set of $B$. All new spokes are bare, no old status
changes, and the site can be added precisely to selections missing $I$.
This gives order $M(C-3)+1$ at cap at most $C-3$ when it works.
There is no automatic credit for the deleted witness.

**First remaining obstruction.** A sole witness on each critical step
may lie in a nonbipartite link component and the arm contacts may
also fail the parity test above. Partial erasures can leave lost
triangles with all surviving edges marked. Section 6 resolves the shared-transversal question for partial
erasures with identity projection.
The residual path condition concerns the stated thinning operations
only.

## 5. Reproduction

From this directory run `python -B check116.py` with Python 3.10+
and assertions enabled. Output on Python 3.13.4 follows.

~~~text
Guard family 21 linked True order 101 input 51 profiles 52 52 52 repaired 51 marks 619 to 311 traces 45
21 u edges 7 order 88 cap 48
21 x edges 7 order 88 cap 48
24 u edges 7 order 94 cap 51
24 x edges 7 order 94 cap 51
32 u edges 7 order 110 cap 59
32 x edges 7 order 110 cap 59
~~~

[check116.py](check116.py) reuses [guard.py](../../JointRepair/guard.py)
for construction, the old control and exact cap. It checks both
directions of every link record, clique exclusion and all four return
patterns. For each old forbidden pair or triple contained in the
exterior plus returned labels it tests the sites with exactly the
exterior part. Heredity makes this exhaustive for projection.
The cap solver groups independent twins, since one selected twin
permits all, and branches on deleting or keeping a whole class in
the bare-pair and triangle constraints. Keeping forces all pair
partners out and shortens remaining incident triples. This exhausts
both possibilities. Thirteen isolated array placeholders contribute
exactly thirteen to the raw optimum and are subtracted.
These finite checks illustrate the paper proofs. No conjecture is
used as a lemma and no Lean compilation is claimed.

## 6. A shared sole witness does not suffice (continuation)

**Theorem (paper).** For every $t\ge21$ there is a finite local host
with the mixed minimum rows and the five-tip configuration in which
every link edge on both arms has the *same singleton* witness set
$\{z\}$ in $D$. Each arm has five obstructing paths. No simultaneous
edge erasure anywhere in $G[D]$ preserving identity projection of safe
selections can destroy even one of them. This remains true if projection
is tested only after the sites are installed. In particular it rules out
zero-cost partial signing erasures, including erasures at labels other
than $z$ and erasures of link edges themselves.

Here identity projection only requires that a safe selection using
neither site is ambient-safe on the same labels. For the stronger
conclusion that the sites fail, require the fixed returns of §1.
Edges of the final graph on $D$ must be a subset of the original ones.
We allow arbitrary site rows in the impossibility proof. There is no
assumption on the order in which edges are erased.

### Why an edge can be protected

Use the classical edge Folkman theorem for triangles. A finite
$K_4$-free graph exists in which every red-blue edge colouring has a
monochromatic triangle. See [Dudek and Rödl, On the Folkman Number
f(2,3,4)](https://rucinski.home.amu.edu.pl/tra/zima11/DR.pdf).
Take an edge-minimal such graph $F_*$ without isolates. This specifies
a finite construction even without a particular numerical bound.
For a canonical choice enumerate simple labelled graphs in increasing
order, then edge count, then lexicographic adjacency string, testing
cliques and all two-colourings, and take the first success. The theorem
ensures termination. No numerical search is needed here.

A partial signing colours some edges red or blue, requiring both
colours on each triangle containing a coloured edge. On $F_*$ it must
be empty. Otherwise the uncoloured edges form a proper subgraph and
can be coloured without a monochromatic triangle by minimality.
Combining the colourings gives a contradiction. Also every edge lies
in a triangle, since an edge in none could be removed. This is the
rigidity argument of [99, Rigid](https://github.com/Drefetr/open-math-agents/blob/1b27b1d5e1ced88a07cbbd53766802ee28a90a96/RamseyRelative/Parallel/99-support/Rigid.md).

To apply it, take **any** original triangle wholly in $D$. Colour
erased edges red, retained edges bare in the final graph blue, and
leave retained marked edges blank. A triangle touched by blue must
have a red edge or it would still mark all its edges. A triangle
touched by red must have a blue edge, since otherwise its three
vertices by themselves are safe in the output and forbidden in the
input. This uses the final marks, even those supplied by unselected
sites. Restriction to any copy of $F_*$ inside $D$ therefore forces
all its edges to survive marked. The argument also applies directly
to abstract partial signings.

### Construction and accounting

Start with the unedited linked family of §3. Let $B_*$ be the union
of the endpoints of all link edges on the two arms. Explicitly
$$B_*=A_1\cup B_1\cup\{q_0,q_1,s_u,s_x\},\qquad |B_*|=14.$$
For every $i\in B_*$ glue a fresh copy of $F_*$ along the edge $zi$,
identifying just the endpoints of one copy edge with $z,i$.
Interiors are pairwise disjoint. Each new interior vertex gets one
new private leaf adjacent only to it. Make no further changes.

* An interior vertex sees old labels only among the endpoints of
  its gluing edge. A clique of size four involving an interior would
  therefore lie in one copy. Leaves are harmless. The only old edges
  gaining witnesses are the gluing edges, already marked via link
  neighbours. No root sees a new vertex, hence each root neighbourhood,
  its induced link, the bare root contacts and the ambient pair prices
  are unchanged. Equivalently the old rows still work and every old
  obstruction to a cheaper row persists. All new labels lie in $D$.
* Neither arm acquires a new link vertex. The witness $z$ is outside
  both links. No interior sees two endpoints of a link edge, so
  the **entire** witness table in §3 before erasure remains exact.
  In particular the end edges as well as the even steps have sole
  witness $z$.
* Put $m=14(|V(F_*)|-2)$. The order becomes $2t+59+2m$ and the
  exact cap is $C'=t+30+m$. Each interior-leaf pair contributes at
  most one by its bare edge. Restriction to the old labels is safe
  there because their marks did not change. Conversely append all
  leaves to an old maximum selection. The same argument gives
  $S(G[D])=C'-3$ using $E_1$ and the three automatic returns.
  These leaves are part of the input construction. The proposed
  erasure is allowed no extra labels to spend.

### Exhaustion of the erasures and site choices

Every $zi$ above stays marked by rigidity. For any link edge $ij$,
the triangle $zij$ now has two blank edges. The third cannot be
coloured either. Hence $ij$ survives and still has witness $z$
inside the edited exterior itself. This proves the exclusion
simultaneously for all deletions without enumerating their subsets.
Even a sequence projecting at each stage composes to the same
identity projection.

For clarity, fix any one of the ten paths $i,q_0,s,q_1$ and a site
$b$ returning $r$ along with $y,l,v$. The site paired with either
endpoint must be unsafe, since the returned crossing $rc$ makes
a triangle with that endpoint. Thus both endpoint spokes are bare.
The retained end edges force $q_0,s$ both outside the row of $b$.
But $\{b,q_0,s\}$ is then safe because $q_0s$ is marked, and returning
$r$ makes a triangle. This rules out every such row even if the
other site is joined to $b$ or supplies additional marks.

This is a local counterexample to the sufficiency of a shared
sole-witness transversal. It does not assert first-failure order,
minimum marks, or failure of cap-only comparisons allowing different
returns or discards. In particular, the obstruction uses an
edge-Ramsey subgraph. Section 7 treats the additional first-failure hypotheses.

### Finite interface check

Run `python -B locked.py` next to the §5 check. Output on Python 3.13.4 follows.

~~~text
21 locked spokes 14 paths 10 site patterns 810
24 locked spokes 14 paths 10 site patterns 810
32 locked spokes 14 paths 10 site patterns 810
~~~

[locked.py](locked.py) checks the full directed witness tables before
gluing and the forced endpoint data. It traverses all $3^4$ possible
absent, bare or marked spoke states per path, including unrealizable
ones, testing the local contradiction. The Folkman input and the
universal exclusion are paper arguments. The script does not construct
a Folkman graph or require a solver. No Lean claim is made.

## 7. First failure excludes the construction of §6

**Answer (paper).** Yes for the Folkman copies glued along the
individual spokes as in §6. There are two independent reasons.
The private leaves give a strict decrease of marks. Even after dropping
the leaves, a copy attached only through its two endpoints is separated
too cheaply. More generally the fourteen interiors together require
at least **79** further vertices to hit the crossing constraints defined
below, even allowing hits inside the copies.

We distinguish a copy glued along an edge (no other attachments) from
a subgraph on the same vertices with arbitrary external incidences.
The latter still gives the rigidity argument of §6. The bounds below
constrain such embeddings and do not exclude all of them.

### Same-order descent on the stated host

Pick one copy and write $I$ for its vertices other than the endpoints
$z,i$. Delete every edge incident to $I$ except the private leaf
edges. In particular keep $zi$. This deletes marks and creates none.
The output is a spanning subgraph, hence remains $K_4$-free.

In any output-safe set replace every selected interior vertex by
its own leaf. The leaf was absent because the leaf edge is bare,
and distinct replacements are disjoint. The resulting set misses
$I$ and is safe in the input. Indeed the leaves now have no selected
neighbour, and off $I$ the induced edges are unchanged, with every
output mark also an input mark. Thus the order stays $n$, the cap
stays at most $C$, and the mark count drops strictly. This contradicts
global minimum marks. The argument works with extra edges at the
interior vertices provided the leaves remain private. It uses an
exchange of selected labels, which §6 did not permit in its identity
projection test.

### Boundaries without leaves

Assume a least failing cap $C$, order $M(C)+1$ and smaller-cap
comparison for order only. We no longer need minimum marks.
Suppose the fourteen edges $zi$ of §6 belong to fourteen copies of
edge-minimal unsignable graphs inside $D$ with disjoint interiors,
each interior avoiding the fifteen endpoints
$P_*=\{z\}\cup B_*$. The copies need not be induced or isomorphic.
Allow arbitrary additional incidences consistent with the host.
Write $I_i$ for the interiors. Each has at least 17 vertices and
contains at least seven neighbours of $z$, by the order and degree
bounds $q\ge19$, $h_v\ge8$ for an edge-minimal unsignable subgraph
in [111, Domains, opening](../111-synthesis/Domains.md).
These bounds apply to the copies, independently of the ambient
marked degrees. Any subset of $N_G(z)$ is ambient-safe by clique
exclusion and the witness $z$. In particular $C\ge112$ by counting
the fourteen endpoints other than $z$ and seven interior neighbours
per copy.

For any chosen collection of copies remove $z$ and their other
endpoints. Use one block for each chosen interior and a last block
for all remaining vertices. A **crossing constraint** is an ambient
bare edge or an input triangle wholly outside the removed endpoints
and meeting at least two blocks. A hit $X$ is a subset of those
blocks meeting every crossing constraint. In particular a marked
edge across blocks with all its witnesses removed costs nothing here.

After removing $X$ take the actual ambient ranks of the surviving
blocks. They sum to at most $C$, since ambient-safe sets on them
unite. Whenever at least two blocks survive, each has rank below
$C$. Its induced safe cap is at most that rank, so its order is at
most the corresponding $M$ by induction. If merging triangle-free
maxima at these ranks earns a total gain $g$ over the sum of their
orders, then the total number $s$ removed satisfies
$$s\ge g+1.$$
Indeed $M(C)\ge \sum M(r)+g$ by monotonicity, whereas
$M(C)+1-s\le\sum M(r)$. All ranks here retain the ambient marks
while counting, even if some witnesses have been removed.

We use the ordinary and prepared merges of
[111, Bridge §§2,4](../111-synthesis/Bridge.md) and
[110, §1](https://github.com/Drefetr/open-math-agents/blob/c49d28aa29e230de06c724853e5eb024c332f4fe/RamseyRelative/Parallel/110-prepared/README.md).
Two positive ranks with larger at least three earn the smaller plus
one. Two prepared children earn one more. For $k\ge2$ ranks
$r_0\ge\cdots\ge r_{k-1}\ge3$ a gain of
$$g_k=k-1+\lfloor k/2\rfloor-1+
\sum_{j=0}^{k-1}\operatorname{popcount}(j)r_j$$
follows by splitting recursively at the largest power of two strictly
below the length. Each right subtree has smaller or equal rank sum.
Each right turn charges the rank once, and there are $\lfloor k/2\rfloor-1$
nodes with two internal children (the bottom pairs number
$\lfloor k/2\rfloor$). At an ordinary node one may restart with
maxima of its children's ranks, retaining at least the orders already
earned. This uses no prepared structure on an arbitrary maximum.

**One copy.** Even a single copy isolated at its endpoints in a host
with the six safe roots outside it is impossible. Its interior has
rank at least seven, the other block at least six, so $s=2$ cannot
pay the required eight. This argument needs neither the other copies
nor the linked family's hub repair. In the fourteen-copy setting,
for the partition of any one copy a hit has size at least four.
Indeed three or fewer hits leave rank at least four inside and at
least $13\cdot7-3$ outside, requiring $s\ge6$ when $s\le5$.
A hit confined outside that interior needs at least seven labels,
since six or fewer leave both ranks at least seven.

**All copies.** Now remove all fifteen endpoints. If $X$ avoids the
interiors the fourteen ranks are at least seven. Their gain is at
least $g_{14}(7,\ldots,7)=194$. A remaining outside block can be
merged without losing anything, so $15+|X|\ge195$ and
**at least 180 outside labels** are needed.

Allow arbitrary hits. If $d$ labels of an interior are hit, the
following lower bounds apply to its remaining ambient rank.

| $d$ | 0 | 1 | 2–3 | 4–8 | 9–11 | 12–14 | 15–16 | 17 or more |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Rank floor | 7 | 6 | 5 | 4 | 3 | 2 | 1 | 0 |

Use the $7-d$ surviving neighbours and order at least $17-d$.
For the order test, $M(1),\ldots,M(4)$ are at most $2,5,8,13$.
The first two bounds follow from the elementary triangle-free
Ramsey recurrence starting at $R(3,2)=3$. For the third, a
triangle-free nine-vertex graph with independence at most three
would have degrees at most three and at most five nonneighbours
per vertex, forcing odd total degree. One more recurrence gives
the fourth. Smaller-cap induction therefore gives the displayed
rank floors. The last block contains the six safe roots and the hub
before hits. For $e\le6$ hits there it retains rank at least
$\max(1,6-e)$, and for $e\ge7$ use zero.

Here is the full finite minimization. Round each deletion count down
to the start of its bin, truncating $e$ at seven. Their sum $D_0$
is a lower bound on $|X|$. Sort the $k$ interior floors at least
three in decreasing order. At $k\ge2$ apply $g_k$ to them, then add
$r+1$ for each other positive floor $r$, including the last block.
Call the result $g$. Each sorted actual rank dominates its sorted
floor, and subsequent ordinary merges earn at least the indicated
amount since the initial total is at least six. Ignore zero floors,
merging any such surviving blocks for free. Hence
$$|X|\ge\max(D_0,g+1-15).$$
For $k<2$ use only $D_0$. Permuting the fourteen counts has no
effect, so the eight-bin multisets exhaust the cases.

Run `python -B boundary.py` in this directory. The deterministic
[checker](boundary.py) also compares the formula to recursive
merging on every large-block list. Output on Python 3.13.4 follows.

~~~text
Cases with at least two large blocks 925080
Bounds by k 168 156 144 132 120 108 96 85 84 80 80 79 83 85 91
Minimum 79 matching 27
Gain on fourteen intact interiors 194
~~~

Thus every hit has size at least 79. The union of a maximal disjoint
family of crossing constraints is a hit, so at least **27 pairwise
vertex-disjoint crossing constraints** must exist. This is a necessary
condition, with no claim of sharpness. The unmodified §6 construction
already fails the same two-block inequality with the leaves of one
copy included in its interior block. In the all-copy test the leaves would instead
count as outside contacts, so this regrouping matters.

**Remaining question.** An edge-minimal Folkman subgraph somewhere
in the host is unavoidable in a failure, since a good signing would
give comparison by either triangle-free side. What is excluded here
is the specific separated attachment used to protect the spokes.
Section 8 addresses overlap. The §7 proof alone does not decide whether copies with
enough crossing constraints, or another rigid subgraph can protect a
shared sole witness in a minimizer. The descent and inequalities are
paper proofs with the displayed finite arithmetic check. No new Lean
compilation is claimed.

## 8. Overlapping copies at the common witness

**Result (paper).** Arbitrary overlap of the copies in the §6 gluing
does not rescue the construction. Even without private leaves, they
cannot be attached through those fifteen labels in a first failure.
The interiors may share vertices and edges, and a copy may use other
attachment labels. We give a separate obstruction for embeddings with
additional incidences. In that case already one copy at $zq_0$ forces
a hit of size at least **30** for every seven-neighbour choice below.

Use the mixed bare five-tip setting of §1, the full link tables of §3
**before** erasure, and the fourteen distinct endpoints $B_*$ of §6.
Put $P_*=\{z\}\cup B_*$. We use no other edges or estimates from the
example family. In particular we do not assume its hub repair, part
sizes outside the displayed paths or exact input cap. Both links are
on the full $D$. Their edges have sole witness $z$ there. Use least
failure at $n=M(C)+1$ and smaller-cap comparison for order only.
The argument therefore also applies at global minimum marks.

### What a copy at the middle spoke forces

Let $F$ be an edge-minimal unsignable subgraph in $G[D]$ containing
$zq_0$. As in §7 its minimum degree is at least eight. Every edge of
$F$ has two or more common neighbours in $F$, since a signing after
its deletion could otherwise be extended by choosing its sign.
Now $q_0$ sees each of the twelve non-$T$ path vertices, but these
edges are all thin in $D$, so none belongs to $F$. It misses $q_1$
by independence of $T$. Consequently
$$L=N_F(q_0)\setminus\{z\}\subseteq D\setminus P_*,
\qquad |L|\ge7.$$
At least two members of $L$ see $z$ by thickness of $zq_0$. Together
with $B_*$ they give $C\ge16$, since an open neighbourhood is
ambient-safe. Every member of $L$ misses all twelve non-$T$ endpoints
by the singleton witness table. It also misses $u,x$ since otherwise
it occurs on a further link edge at $q_0$.

### A test even for fully embedded copies

Choose **any** seven points $S\subseteq L$. Let
$V_0=D\setminus(P_*\cup S)$. For every ambient bare edge or triangle
in $S\cup V_0$ meeting both parts, record its intersection with $V_0$.
This gives singletons and pairs. For every transversal $X\subseteq V_0$
of this family,
$$
 |X|\ \ge\ 1+\Delta_{10}(C)-23
 \ge\ 24+\min(10,C-10)\ \ge\ 30. \tag{8.1}
$$
In particular there are at least fifteen records disjoint on the
$V_0$ side, by taking a maximal disjoint collection. They need not be
disjoint on $S$. One can check the hit test by taking all forced
singletons and covering the remaining pairs.

For the proof restore the twelve non-$T$ endpoints to the working
domain, that is, take
$$E=D\setminus(S\cup\{q_0,q_1,z\}\cup X).$$
The choice of $X$ still protects $S$ because no member of $S$ sees
any of those twelve endpoints. Keep $G[E]$ and add two nonadjacent sites
with rows $E\cap N(u)$ and $E\cap N(x)$. Both rows are independent
by the full tables, so all new edges are bare and clique exclusion
holds. Every safe selection restricts to an ambient-safe subset of
$E$, which accepts $S$ by the hit test and neighbourhood safety.
Return $y,l,v$ always by the paid rows. Return $u,x$ for the two
respective sites selected. Each such root misses $S$ and all selected
old points, and the roots are safe together. This proves cap at most
$C-10$ at order $n-15-7-3-|X|+2=n-23-|X|$.
Use induction, then the ordinary merge of §7 at $10,C-10$ with
$M(10)\ge45$. The estimate reaches 34 at $C\ge20$.
No separation or hypothesis on bare edges inside the copies' union
is used in (8.1).

### A single interior block, regardless of multiplicity

Here is the precise cut exclusion. Take any
$I\subseteq D\setminus P_*$ containing seven points of $L$, and put
$B=V(G)\setminus(P_*\cup I)$. Suppose

1. every edge inside $I$ is marked in $G$, and
2. no ambient bare edge or triangle meeting both $I$ and $B$ survives
   removal of $P_*\setminus\{z\}$.

These conditions are impossible. The second condition even allows
marked edges across the two blocks if all their triangles are lost
in that removal. In the gluing take $I$ to be the union of all copy
vertices outside $P_*$. Every interior edge supplied by a copy is
marked, and gluing supplies no edges from $I$ to $B$. This verifies
both conditions with any amount of overlap. Extra private leaves as
in §6 are handled directly by the descent of §7, using the union of
the interiors when each vertex has its own private leaf.

Write $a=\rho(I)$ and $b=\rho(B)$ locally, using $a$ for a rank
instead of the hub. We have $a\ge7$ by $L$. Also $b\ge7$ because
$y$ sees seven labels of $X_j$: its mate $v$, all common tips and
the exclusive part at $y$. The exclusive part at $v$ is just $w$ by
[MixedRows §3](../../JointRepair/MixedRows.md). The analogous count
holds at $l$. The blocks' tops unite, so $a+b\le C$. In particular
both ranks admit smaller-cap order comparison. Set
$d_I=M(a)-|I|$, $d_B=M(b)-|B|$ and $j=C-a-b$.
The ordinary merge followed by adding $j$ isolated vertices gives
$$
 15\ \ge\ \min(a,b)+2+d_I+d_B+j. \tag{8.2}
$$
Indeed $|I|+|B|+15=M(C)+1$. We need consider only smaller rank
7 through 13.

### The interior estimate

In **any** domain of ambient rank $a$ with no ambient bare edges
inside it, choose a maximum safe set $U$. Let $h$ count the nonisolated
points of $G[U]$, and $e$ its edges. For each exterior vertex of the
domain count its contacts $t$ among these $h$ points. They contain
an edge, or the vertex could be added. When $t=2$ charge both ends
of that edge. When $t=3$ charge one point meeting all contact edges,
which exists since $U$ has no triangle. Each charged point could be
replaced by the requester alone. Two nonadjacent requesters there
would replace it together, an increase. Thus its requesters form a
clique in its neighbourhood and there are at most two. This uses
the absence of bare constraints in the domain.

Each requester costs at least four in contacts plus charges, including
those with $t\ge4$. Each of the $h$ positions has domain degree at
most $a$ by neighbourhood safety. Hence
$$
 4(|I|-a)\le ha-2e+2h\le h(a+2)-2\lceil h/2\rceil.
$$
This estimate needs no information about which copies supplied the
marks. The resulting bounds below give $d_I\ge14-a$ whenever
$a\le13$, contradicting (8.2) if $a$ is the smaller rank.

### Three independent sites on the other block

Put $E=B\cap D$. The fifteen paid labels are in $B$. On $G[E]$
place three mutually nonadjacent sites with rows
$H\cap E,N(u)\cap E,N(x)\cap E$. The rows are independent since
all link edges meet $P_*$. They may overlap. All new edges are bare.
Return $y,l,v$ always, $w$ for the first site since it excludes all
remaining tips of $vw$, and $u,x$ for their respective sites since
they then miss the entire selected exterior. This uses only labels
of $B$ and proves cap at most $b-3$. Thus
$$ |B|\le M(b-3)+12.$$
For $8\le b\le13$ this gives $d_B\ge14-b$, again impossible when
$b$ is the smaller rank.

**Rank seven.** The following bound applies also with $z$ adjoined
to $B$ if the enlarged rank is seven. Write $B'$ for either such
block. Neither $y$ nor $l$ sees a point of $B'\cap D$, since each
already has seven neighbours among the paid labels. The vertex $v$
sees $y,w$ and at least three tips of $yv$ among the paid labels
by [MixedRows §§2–3](../../JointRepair/MixedRows.md), using
$c_y\le3$ and $c_v=1$. Hence at most two points of $H$ remain
in $B'$. At most two points of $T$ remain since $q_0,q_1$ are gone
and $z$ misses $u,x$. Off $H\cup T$ all six roots return together:
the two extra root neighbourhoods are independent, $p$ is absent,
and the other crossings are excluded by the paid rows and the absence
of contacts at $y,l$. The remaining exterior has rank at most one
and order at most two. Therefore $|B'|\le15+2+2+2=21$.

At $b=7$ this gives $d_B\ge6$, leaving only $j=d_I=0$ and
$|B|=21$ in (8.2). Adjoining $z$ to $I$ cannot preserve rank by
smaller-cap comparison since $|I|=M(a)$. Adjoining it to $B$ cannot
preserve rank by the preceding bound. Two increased selections both
contain $z$ and unite by condition 2, giving size $a+b+1>C$.
This finishes the exclusion.

**Checking every possible interior at once.** On the vertices outside
$P_*$ join two labels if they occur together in an ambient bare edge
or triangle avoiding $P_*\setminus\{z\}$. In particular a triangle
through $z$ joins its two remaining points. Condition 2 is exactly
that $I$ be a union of components of this auxiliary graph. Discard
components meeting the paid labels or containing an ambient bare edge.
The union of all remaining components lies in $D$ and contains no
ambient bare edge, since such an edge would itself connect the parts.
It is therefore the largest set satisfying both conditions before
requiring seven points of $L$. This union can contain **at most six**
members of $L$ in a first failure. Equivalently, all but at most six
of those neighbours must connect by the indicated constraints to a
paid label or a bare edge. This is a component search on the host,
independent of how the copies overlap.

### Arithmetic and scope

The small Ramsey entries use the [classical table through
$R(3,9)$](https://link.springer.com/article/10.1007/s00373-024-02755-y),
the [upper bounds of Radziszowski and
Kreher](https://repository.rit.edu/article/651/) and the achievable
orders in [111, Domains](../111-synthesis/Domains.md). Run
`python -B overlap.py` here. The last two columns compare the required
deficit with the weaker of the two estimates. Rank seven needs the
extra argument above.

~~~text
Local contact graphs 7
rank  interior  outside  required deficit  obtained deficit
7 20 21 7 6
8 26 29 6 6
9 31 34 5 5
10 37 39 4 6
11 43 47 3 5
12 51 54 2 6
13 58 62 1 4
cap 16 or larger, hit at least 30
cap 17 or larger, hit at least 31
cap 18 or larger, hit at least 32
cap 19 or larger, hit at least 33
cap 20 or larger, hit at least 34
~~~

[overlap.py](overlap.py) checks the local charge cases and the integer
arithmetic. This is a paper result, with no new Lean compilation.
The conclusion concerns the §6 interface. A general embedding can
have extra bare edges between interior labels or constraints crossing
the union. It must pass (8.1) and violate at least one cut condition
for **every** eligible $I$. Section 9 excludes it by a different return. The singleton condition on
one displayed middle edge alone does not supply the full tables used
here.

## 9. Fully interconnected embeddings are excluded

**Theorem (paper).** No first failure satisfies the full §8 link
tables. In particular no Folkman embedding protecting the shared
witness there can survive, even with arbitrary extra bare edges and
crossing constraints and even if it passes both §8 tests. Neither the
existence of a Folkman subgraph nor minimum marks is needed for this
conclusion. The input is the mixed bare five-tip setting of §1, the
two full links of §3 on the same $D$, $n=M(C)+1$, $\Delta_3(C)\ge13$
and comparison at smaller caps. The gap and the row incidences are
those of [MixedRows §§1–3](../../JointRepair/MixedRows.md) and
[Guard §2](../../JointRepair/Guard.md).

### Delete the tip, keep the witness

Use $c(u)=y,c(x)=l$. In the obstructed case the two paths end at
$q_1$, which therefore sees both $y$ and $l$. Indeed in either
full link the only simple odd paths of length at least three are
$i,q_0,s_r,q_1$ and their reversals, for $i$ in the corresponding
five-point part. A shorter obstruction is impossible by independence
of $F_r$. If either arm has no supported forced path, Guard §2 already
gives the contradiction on $D$ with two sites. This also handles the
case when only the link tables and no endpoint flags are specified.

Set $E=D\setminus\{q_0\}$ and $T'=T\cap E$. Keep $G[E]$ unchanged.
Add **three mutually nonadjacent sites** with these rows:

| Site | Row in $E$ | Additional root when selected |
|---|---|---|
| $h$ | $H\cap E$ | $w$ |
| $b_u$ | $T'\cup(F_u\cap E)$ | $u$ |
| $b_x$ | $T'\cup(F_x\cap E)$ | $x$ |

Here $F_r=(D\cap T_{r c(r)})\cup\{i\in D:ri\text{ is bare in }G\}$.
In particular $p$ belongs to both the first and second rows.
The last two rows share all remaining tips of $ux$.

The only link edge left on arm $r$ is $s_rq_1$. Its full witness
set in $E$ is still $\{z\}$. But $s_r$ misses $c(r)$, since otherwise
$r,c(r),s_r,q_1$ form a four-clique. Also $rs_r$ is marked via $q_1$.
So $s_r$ is outside the row and $q_1$ belongs to it. This proves
independence of each arm row and coverage of its one remaining edge.
The first row is independent by clique exclusion at $vw$.

**Projection for all eight patterns.** All site spokes are bare.
No triangle uses a site, so the graph is $K_4$-free and the markings
on its old part are precisely those of $G[E]$. Deleting $q_0$ can
lose old marks. This only restricts safe selections there. Even
shared contacts of different sites gain no new mark.

Take an output-safe selection with site part $I$ and old part $U$.
The latter is ambient-safe in $G$. Return $y,l,v$ always, then exactly
the roots specified by $I$. The paid rows allow the base three and
adding $w$ requires only missing $H$, guaranteed by $h$. For each
returned $r=u,x$, the old bare contacts and crossing tips with
$c(r)$ are excluded by its row. No selected pair can form a triangle
with $r$ because the sole link edge meets that row. If both arms are
returned then $U$ misses $T'$, excluding every triangle through $ux$.
Other root crossings have no exterior tip by the row hypotheses.
All six roots are safe together in the original hub neighbourhood.
Thus the returned selection has size $|U|+3+|I|$ with no discard.

The output has cap at most $C-3$ and order
$$
 |D|-1+3=n-13=M(C-3)+\Delta_3(C)-12\ge M(C-3)+1.
$$
This contradicts smaller-cap comparison. At the tight budget
$|D|=M(C-3)-1$ the third site pays exactly for the deletion.
The two-site identity-erasure obstruction in §6 is unaffected:
this comparison removes a vertex and restores both arms conditionally.

### A simultaneous test beyond the table

Here is a criterion for any **one** deletion $d\in D$. Use
$E=D\setminus\{d\}$ throughout, $T'=T\cap E$, and restrict $F_r$ to
$E$ using the original root marks. Let $L_r$ be the link on
$E\cap N_G(r)$ and $M_r$ its edges with a common neighbour in $E$.
Write $N_L(X)$ for the union of the indicated link neighbourhoods.
On each arm start $X_r=F_r\setminus T'$ (with $F_r$ now restricted)
and iterate
$$
 X_r\gets X_r\cup N_{M_r}(N_{L_r}(X_r)).
$$
The stable set lies on the non-tip shore. Put $Y_r=N_{L_r}(X_r)
\subseteq T'$. The test is
$$
 F_u\cap Y_u=F_x\cap Y_x=Y_u\cap Y_x=\varnothing. \tag{9.1}
$$

**Exact scope.** Fix the three nonadjacent sites, the $H\cap E$
row and the return rule in the table. Let the two other rows be
arbitrary subsets of their own root neighbourhoods in $E$, even
allowing marked spokes. Every output-safe selection must accept the
specified returns with the same old labels. Such rows exist exactly
when (9.1) holds.

For sufficiency choose $X_r\cup(T'\setminus Y_r)$. This is independent
by construction and contains $F_r$. Every supported link edge is
covered: a tip in $Y_r$ forces its supported neighbours into $X_r$.
An uncovered link edge has no witness in $E$ and gains none from
the independent rows. Hence it is bare and cannot be selected.
The last disjointness in (9.1) puts each tip in at least one row.
The eight-pattern proof above applies with this joint
coverage. In particular support must be recomputed after deleting
$d$, even when $d$ is outside both links.

For necessity each forced point needs a bare spoke, by testing it
with just its site. Neighbours of bare spokes in the link must be
omitted. A supported edge at an omitted point forces a bare spoke
at its other end, since otherwise the site and both endpoints would
be safe and returning its root would create a triangle. Support
in $E$ persists under any allowed site additions. Induction forces
bare spokes on $X_r$ and omissions on $Y_r$. Thus a forced point
cannot lie in $Y_r$. A tip omitted on both arms could be selected
with both arm sites, contradicting return of $ux$. This proves
necessity without an independence restriction on the candidate rows.

Consequently a first failure must fail (9.1) for **every** deletion.
A useful support-free corollary takes the union over the two arms
of the tips adjacent in their links to forced non-tip contacts.
If this union has at most one point, delete that point (any one tip
if empty). Then both $Y_r$ are empty, whatever the witness sets.
This already excludes the §8 obstruction: only $q_0$ can belong
to that union. A shared witness on a different pair of links need
not imply this common-tip condition.

### Deterministic controls

From this directory run `python -B three.py`. Output on Python 3.13.4 follows.

~~~text
Single arms 712 pairs 506944 feasible 407168
21 deletions tested 86 only q0 patterns 8 order 88 cap 48
24 deletions tested 92 only q0 patterns 8 order 94 cap 51
32 deletions tested 108 only q0 patterns 8 order 110 cap 59
~~~

[three.py](three.py) varies each of four possible edges on a
two-by-two link through absent, unsupported and supported, and takes
all independent forced sets. For each state it checks all sixteen
copied rows, recording the tips with bare spokes when the forced and
supported-pair tests pass. Each ordered pair of states shares the
two tips and has separate non-tip shores. The Cartesian product of
those row choices must cover both tips. This checks the abstract
criterion including unrealizable support flags. No second arm site
can support an edge of the first link since the two domains intersect
only on the independent tip set.

On the linked family the script tests (9.1) at each deletion and
constructs the successful graph. It verifies the residual witness
tables, clique exclusion, bare spokes, all eight patterns by the
minimal-conflict test of §5, and exact caps by the same twin recurrence.
These controls do not assume any control graph is a first failure.
The general exclusion and row criterion are paper proofs. No Lean
compilation is claimed. The remaining problem for this method is
a different pair of full links failing (9.1) for every deletion,
possibly through several distinct tips. The exact tables in §6 cannot
supply it.
