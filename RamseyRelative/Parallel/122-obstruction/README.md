# 122 · One shared contact repairs Blocker

**[Sharp repair with a shared contact](Shared.md).** Five added spokes
preserve the exact safe cap throughout the Blocker family and for all
four class choices. Sites 4 and 14 share one point. The repair adds
six marks to the ordinary output, including the site edge. Both five
additions and six mark gains are optimal even with arbitrary overlaps.
At order 201 the cap stays 90 and marks fall from 1165 to 600.
Run [shared.py](shared.py) with `python -B shared.py`.

## Earlier result · A mixed host defeating paid spokes at arbitrary sites

**[Paid-spoke obstruction](Blocker.md).** For every integer $t\ge40$
there is a mixed host of order $2t+121$ and cap $C=t+50$ where every
four-clique-free augmentation with disjoint rows at adjacent sites
has safe size at least $C+1$. This includes marks on prescribed spokes,
all four class enlargements and every strict total mark budget.
The proof works even without a budget. Nine exterior selections suffice
for all rows. The example of order 201 has cap 90 and forces at least
91. Run [blocker.py](blocker.py) with `python -B blocker.py`.

## Earlier result · Ten paid marks repair the entire Rise family

**[Paid repairs and sharp lower bound](Paid.md).** With prescribed
spokes kept bare, ten marked spokes at site 0 plus two bare additions
preserve the cap and strictly decrease marks. Every such repair needs at least ten marked spokes and twelve added contacts.
The literal Guard rule allowing marks only at site 6 while preserving
prescribed bareness is blocked. If three prescribed marks can also be
paid, site 6 alone suffices. These results cover every weight, arm size
and ordinary enlargement in Rise. Run [paid.py](paid.py) with `python -B paid.py`.

**[Actual cap obstruction](Rise.md).** A second family forces an exact
rise from C to C+1 for every legal choice of independent rows, including
all four class enlargements. For each choice a single maximum exterior
selection works with both lists {0,6,7,14} and {0,6,12,14}. The example
of order 233 has input cap 143 and output cap 144. Run
[the deterministic verifier](rise.py) with `python -B rise.py`. The proof and
full output are in [Rise.md](Rise.md). The paid repair excludes
these hosts from minimum-marked first failures.

## Earlier result · A common supported link blocks every quartet

**Paper theorem.** Start with either [GuardFamily](../../JointRepair/GuardFamily.md)
host, basic for $t\ge20$ or shared witness for $t\ge21$. Let $Z$ be any
finite triangle-free graph on $m$ vertices. The extension below has order
$2t+59+3m$ and safe cap $C=t+30+2m$. It has the following sharp thresholds.

* A [Guard §1](../../JointRepair/Guard.md) single-quartet certificate exists
  exactly when $\chi(Z)\le4$. This holds separately for every allowed
  enlargement of the ordinary classes in Bare §2.
* Fix **any one** of the four exceptional lists. There are legal rows
  allowing a quartet to return to every compatible intrinsically safe exterior
  selection for that list exactly when $\chi(Z)\le5$. The quartet may even
  depend on the selection. Above this threshold, for every choice of rows a
  single compatible four-point exterior selection defeats all quartets at once.
* At every chromatic number the original three extra spokes still give
  **actual output cap $C$**, with strict mark decrease. The original three
  unaugmented profiles give $C+1$.

Thus the shared-witness example of order 170 blocks all the specified
certificates. Order 242 gives the stronger selection obstruction. These are
local examples. Neither asserts first-failure minimality. The cap-preserving
output excludes this entire class from minimum-marked failures at the stated
cap and order. No smaller-cap hypothesis is needed.

## Exact feasibility test

Use [test_guard.py](test_guard.py) with a simple K4-free host in the stated
setting, roots numbered 0 through 5 in cyclic order, exterior bit set D,
and fixed disjoint classes A,B,H,Q, with p in H. The graph is a list of
integer adjacency masks. The routine checks the ordinary assumptions on
rows and root coverage. It yields every ambient-safe four-subset of the
fifteen deleted labels together with witnessing rows or None. The optional
core argument can be zero. All marks for this test are computed from the
original graph, with support of exterior edges tested **inside D**.

Start with the prescribed rows from masks 192,52,3840,28672. For a quartet
force coverage of every bare exterior neighbour and every exterior tip of
a quartet edge. Require at least one endpoint of every supported exterior
link edge at a quartet member. These are precisely the three clauses of
[Covers](../../JointRepair/JointRepair.lean) with common guard K. Indeed
a missed singleton or pair itself gives an intrinsically safe obstruction,
and any new forbidden pair or triangle upon return has one of these forms
or is internal to the quartet. For the ordinary table, remove already
guarded points separately at each root and use the union of the two guards
on a double conflict.

For every point involved, choose one value from

| Value | Sites that must see the point |
|---|---|
| 0 | 6 |
| 1 | 0 and 3 |
| 2 | 12 and 14 |
| 3 | none required |

Forbid 3 at forced points and forbid two 3s on a required pair.
Delete a site choice if its packet contains adjacent sites, if a prescribed
point of one of its rows sees this point, or if an adjacent row already
contains this point. Forbid equal values below 3 on exterior edges.
Search all remaining assignments by choosing a smallest domain, branching
on every value and deleting conflicting values.

**Exactness.** From legal rows choose one witnessing packet for each
involved point of K and 3 elsewhere. Row independence and disjointness give
all constraints. Conversely add only the chosen packets to the prescribed
rows. A failure of disjointness would involve the same point at adjacent
sites, which the packet and prescribed-row checks exclude. Independence
follows from the edge constraints and prescribed checks. Actual K may
contain additional points, which only helps coverage. Thus no assumption
about routing optional contacts was imposed. The code rechecks successful
rows directly. It caches identical obligations and can first solve a subset
of pair constraints on a supplied core. Infeasibility there prunes only
supersets. The paper obstruction below independently certifies every zero.

The site graph and ordinary table stay fixed, with u the endpoint of the
bare spoke. In the linked case the only enlargement choices add $s_u$ to A
and/or $s_x$ to B. There is no free interchange of u and x in this table.
We check both orders of the separate Bare §3 profile as controls. Marked
site spokes, changes to D and different site graphs are outside the test.

## Construction and preservation

Use the names and all joins of GuardFamily §§1–4, including its auxiliary
point $z$ (label 16). Add Z, join **every** vertex of Z to
$P=\{a\}\cup Y\cup L$ and to $z$, and give each vertex $h$ of Z two
fresh private vertices $d_h,e_h$ making a triangle with it. These triangles
are vertex-disjoint. Add no further edges. In particular Z has no root
contacts. Write $H=H_0\cup\{p\}$ as before.

The common old neighbours $P\cup\{z\}$ are independent. A clique meeting
Z away from private vertices uses at most two Z points and one old point.
Private vertices have degree two. No old edge gains a witness, including
on the exterior. All root neighbourhoods and their induced edges are
unchanged. Thus the ambient minimum rows are still
$\{x,u,a,y,l,p\}\cup Q$, $\{y,v,a,u,w\}\cup Y$ and
$\{w,l,a,v,x\}\cup L$. Common tips and bare contacts are compulsory and
each residual nonempty exclusive star costs one centre as in GuardFamily.
This gives prices 10,9,9, union 20, the same fifteen deleted labels,
$T=Q$ of size four and empty J. Both private tip types persist.
On the linked host the paths through $q_0,s_u,q_1$ and
$q_0,s_x,q_1$ starting in $A_1,B_1$ retain witness $z$ in D on every edge.
The common-neighbour and thinning tests at p are unchanged.

Every safe selection restricts to an old safe selection and pays at most
two per new triangle. Conversely every old safe selection extends by all
private pairs, marked via their omitted centres. This proves the cap formula
from GuardFamily. The argument applies verbatim to each old output with
its rows left unchanged on the new points. In those graphs the only old
neighbour of Z is $z$, so again no old edge changes status. This proves
all the output formulas, including the three-spoke repair at $6:c_a$ and
$0,3:d_a$. All site edges there are bare, exterior marks are recomputed
inside D and the old mark $yv$ disappears.

**Compulsory traces.** Extend each old trace by the private pairs. For the
first trace and an arbitrary independent auxiliary guard, use the old
omitted-part rule on the original blocks. In each new triangle omit the
guard point if present, otherwise omit the centre. All resulting choices
are intrinsically safe together. Any edges among selected centres are
supported by the unselected $z$ in D, Z is triangle-free, and the old
trace misses all their old neighbours. The returning $y,l,v$ miss the new
vertices. Thus size $C-3$ is retained for every guard, with p present,
A and Q missed and B and $H_0$ hit, also under enlargements. The second
and third traces retain their opposite arm hits with the private pairs.

## Proof of the thresholds

Every exceptional list uses only sites outside the B,H groups. Each such
site in the lists has a neighbour in **each** of those groups, directly
from the fifteen masks in [bare.py](../../JointRepair/bare.py).
Consequently its row cannot see p or a fixed $b\in B_0$. Neither can K
contain either point since each packet meets every list.

The safe pair $p,b$ excludes u by bareness, excludes taking v and w
together and excludes taking x and l together. At most three roots remain
selectable. Every other deleted label belongs to P and sees all of Z.
Every edge of Z is supported by $z$ in D. Hence a quartet certificate
requires K to meet every Z edge. But K is a union of three independent
sets, so together with the independent complement on Z this would
four-colour Z. Equivalently, when $\chi(Z)>4$ take a missed edge $hh'$.
The set $\{p,b,h,h'\}$ is intrinsically safe, misses K and cannot accept
**any** quartet. For an individual exceptional list the union of its four
rows is a union of four independent sets. When $\chi(Z)>5$ the identical
argument gives a missed edge for that union. The four exterior points
now actually coexist with the list in the output since all site edges
are bare and exterior support via $z$ survives.

Conversely take the original three spokes and quartet $a,x,y,w$.
For a four-colouring place the first three colour classes at the three
packets respectively. They miss all prescribed points in those rows by
nonadjacency and have no edges to $c_a,d_a$. Packets are independent
and classes disjoint. The fourth colour can remain uncovered. Any isolated
vertices of Z should first be moved to colour one to cover bare hub spokes.
The only new hub link edges are internal to Z and no new point sees a root.
This proves sufficiency. For a fixed list use four colour classes, one
at each of its sites, and leave the fifth uncovered with the same isolate
convention. The union of the list rows contains the old K and covers the
new conflicts. This construction may depend on the list.

For explicit graphs start with a single edge and repeat the Mycielski
construction. Keep the old graph, add independent clones seeing the old
neighbours of their originals, then add a point seeing exactly all clones.
Triangle freedom follows from independence of each old neighbourhood.
Copying colours and using a fresh colour at the last point gives the upper
bound. In any colouring replace every original of the last point's colour
by its clone's colour. The replaced originals are independent and each
clone avoids all unchanged neighbours' colours. This saves one colour on
the old graph, proving the matching lower bound. Orders 11,23,47 thus
give chromatic numbers 4,5,6. This is the negative certificate without
any reliance on solver status.

## Reproduction and scope

Base and refreshed source research/rr-joint-repair were both
6c673c32fa0c636a110600bbd9a2e112e86d5bea. Use Python 3.10+ with assertions
and the standard library from this directory. The only repository imports
are from the pinned JointRepair tree. [verify.py](verify.py) calls both
guard.py controls, checks the graphs, paths, rows, traces and outputs,
and exhausts the quartet test. Its independent upper-bound audit branches
directly over safe subsets of the base graphs. Identical open neighbourhoods
allow taking an entire class whenever one member is taken. Representatives
test bare contacts and triangles against earlier choices. The total weight
still possible drops by the class size on exclusion, so pruning at the
claimed cap is exact. The triangle bound above transfers this audit to
the extensions. The displayed marks are unordered input and repaired counts.
Chi zero denotes the empty extension. Linked counts run through neither
enlargement, B only, A only, both.

~~~text
python -B verify.py
Guard family 20 linked False order 99 input 50 profiles 51 51 51 repaired 50 marks 599 to 293 traces 81
chi 0 order 99 cap 50 safe 1171 feasible [100] marks 599 293
chi 4 order 132 cap 72 safe 1171 feasible [100] marks 762 357
chi 5 order 168 cap 96 safe 1171 feasible [0] marks 969 456
chi 6 order 240 cap 144 safe 1171 feasible [0] marks 1446 717
Guard family 21 linked True order 101 input 51 profiles 52 52 52 repaired 51 marks 619 to 311 traces 45
chi 0 order 101 cap 51 safe 1171 feasible [100, 100, 100, 100] marks 619 311
chi 4 order 134 cap 73 safe 1171 feasible [100, 100, 100, 100] marks 782 375
chi 5 order 170 cap 97 safe 1171 feasible [0, 0, 0, 0] marks 989 474
chi 6 order 242 cap 145 safe 1171 feasible [0, 0, 0, 0] marks 1466 735
~~~

These are paper proofs and deterministic Python checks. No new compiled
Lean or conjectural computation is claimed. The existing Guard.lean
theorem gives the positive transfer from its Rows hypotheses.

**Why the earlier family falls short.** Actual failure for every legal augmentation
would require, for every row choice, some exceptional list compatible
with a size $C-3$ intrinsic selection. Indeed the ordinary cases already
pay and $y,l,v$ always return. Conversely that size with four sites
suffices. Our four-point witnesses need not extend to this size. The [new construction](Rise.md) achieves this uniform tightness.
