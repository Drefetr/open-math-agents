# Pooling several records in one Ramsey label group

Two separated records can jointly pay three labels even when
**neither** can pay two on its own. In the family below every
record has a singleton blocking both shores after any affordable
deletion. Nevertheless the pooled construction uses all $M(3g)$
sites on $g$ pairs of records, with no deletion. The optimum
in the stated return model is within $4g$ sites of this.

There is a general price at maximum order. For arbitrary disjoint
independent trial tests, even a sparse supply of cross interactions
can be tolerated. If the construction fails at small opening cost,
either many different test pairs have disjoint physical edges or
many tests have disjoint, simultaneous shortages of actual returns.

## 1. Unlabelled returns inside a group

Use a four-clique-free host $G$ at safe cap $C$ and slack
$k=L(C)-|G|$ to maximum order. Safe sets avoid triangles and
bare edges. Open disjoint, mutually anticomplete groups $P_i$
of total size $p$. A group can contain arbitrary internal edges.
Delete an additional common exterior set $Z$, leaving $W$ outside
the opening and deletion. For $S$ intrinsically safe in $G[W]$ put
$$
 c_i(S)=\max\{|D|:D\subseteq P_i,\ S\cup D
                     \text{ originally safe in }G\}.
$$
These maxima add in this **one** selection since distinct groups
are anticomplete. The same applies within a group split into
anticomplete records. No prescribed decomposition of the required
total into record contributions is necessary.

Give group $i$ a positive integral budget $d_i$ and $d_i$ slots.
Each slot $l$ is given an independent test $T_l\subseteq W$.
Require pairwise disjoint tests, with empty tests allowed.
The test for a slot of $i$ is
$$
        S\cap T_l=\varnothing\quad\Longrightarrow\quad c_i(S)\ge d_i.
                                                               \tag{1}
$$
A single miss can pay every slot of this group. This is stronger
than just paying the particular number requested in a selection.

Let $D=\sum_i d_i$. If tests in distinct groups are anticomplete,
one can install a triangle-free template of order $M(D)-D$.
With one additional disjoint valid test per group, also anticomplete
to tests of other groups, one can install **all** $M(D)$ sites.
Only groups lacking that additional test need lose their $d_i$
reserved sites. Here $M(j)$ denotes maximum triangle-free order
at independence at most $j$.

Indeed in a triangle-free extremizer take a maximum independent
set of $D$ labels, one per slot. Each nonlabel requests its
neighbouring labels. For each group requested, choose **one**
of the requested slots there and attach the site to that test.
Put the additional test on each retained label of its group.
All site rows are independent. Adjacent nonlabels request disjoint
slots, and adjacent rows are disjoint including at retained labels.
Thus all new edges are bare and no exterior edge acquires a tip.
The exterior part of any safe output selection is intrinsically
safe in $G[W]$ and misses every selected test.

If $J$ is the selected set of sites, the union of nonlabel requests
and selected labels has size at least $|J|$, by adjoining the unseen
labels to the selected nonlabels in the original template. The
sum of the budgets of the touched groups therefore pays for $J$.
Apply (1) independently in those groups and add the resulting
returns to the same exterior. The gain is the installed site count
minus $p+|Z|$. Discarding labels never changes the template used
for counting.

## 2. Sparse interactions and physical failure certificates

The following test does not require anticompleteness **between
tests**. Use only the $D$ ordinary slots. Assume (1), and put
an edge in $F$ for each pair of tests in different groups with
a physical edge between them. For large $D$ put
$$
 b=\lfloor D/4\rfloor,\quad N=M(b)-b,\quad
 q=\lceil 2b^2/N\rceil,\quad H=D^2/(1024q).
$$
If $|E(F)|\le H$, one can install at least $N/4$ sites.
Use [TwoOptions §1](TwoOptions.md#1-a-template-avoiding-arbitrary-forbidden-pairs)
on the slots with $F$ forbidden. Requests are independent in $F$,
disjoint at adjacent sites, and their union over an independent
selection has size at least the selection size. Choose just one
requested test in each touched group per site as before. The
union count uses the **original requests** before this thinning.
Equation (1) pays for all requested slots in the group even when
only one of its tests was used. This is why edges between tests
of the same group do not matter.

Here is a version allowing failures of (1). Suppose $|P_i|\le h$
and $d_i\le |P_i|$. Any failure has an intrinsically safe witness
of size at most
$$
                    B=2h+\binom h2 .
$$
In the failing $S$, mark which single opened points cannot be added,
choosing for each one a blocking clique with at most two exterior
points. For every pair of opened points forming a triangle with
a point of $S$, retain one such exterior point too. The retained
subset still misses the test and is safe in the same exterior.
It preserves every obstruction to adding subsets of this group,
since internal obstructions need no witness. It is nonempty if the
group itself has original safe rank at least $d_i$, which we now
assume.

Keep the groups and slot names fixed. After $Z$ and after **every**
subsequent deletion one may choose all disjoint independent trial
tests afresh on the remainder. Recompute intrinsic exterior safety.
If (1) fails, delete a small witness to a current failure.
Otherwise, if there is a physical crossing edge on a previously
unused slot pair from different groups, record that pair and
delete both endpoints. Stop if neither move applies. Each step
deletes at least one point. For a fixed system one may just
restrict the tests on each step, in which case (1) persists once
achieved. Intrinsic safety in a smaller induced graph implies
safety in the larger one and a missed restricted test is still
missed. For adaptive tests the two moves may alternate. At termination the
only remaining edges of $F$ are on used pairs. For $s$ witness
deletions and $m$ edge deletions we obtain
$$
 \boxed{\quad m>H\quad\text{or}\quad
       k+p+|Z|+Bs+2m\ge N/4 .\quad}                                \tag{2}
$$
Indeed the opposite gives an output above $L(C)$. All witness
selections are intrinsically safe in the initial exterior too.
Their disjointness is on the selections, not on unselected tips
that may support their edges. Every one defeats all simultaneous
returns of its stated size in the corresponding group and misses
its test at the time of the move. It need not miss a later test.

In particular, whenever a valid disjoint system exists one may
choose it first. If a shortage move is needed under this policy,
**every** disjoint system currently has some shortage. The witness
can still depend on the chosen system. If the initial tests already
satisfy (1), restricting those tests throughout gives $s=0$.

For fixed $h$ and $k+p+|Z|=o(D^2/\log D)$, (2) forces
$s+m=\Omega_h(D^2/\log D)$ by [Ramsey growth](RankLoss.md).
This applies in particular to pairs of separated four-point records
with three slots per pair, for every trial system. A balanced
version retires a group after $\lceil D/\log D\rceil$ shortages
on its own slots. Ignore its slots but keep its points open.
If at least half the slots retire this already supplies
$\Omega_h(D^2/\log D)$ shortages. Otherwise apply (2) with the
remaining slot count and the same opening cost, charging all
deletions so far. Thus either a Ramsey-scale edge packing remains
or a linear number of groups each have $\Omega_h(D/\log D)$
disjoint shortages. For the latter assertion use the upper load
bound and at most $D$ groups, discarding groups below a sufficiently
small constant times $D/\log D$.

## 3. Separation from individual tests, even after deletion

Use $g$ groups of two records each, indexed $(i,0),(i,1)$.
Each record is a path $u,x,y,v$ with $A=\{u,y\}$ and $B=\{x,v\}$.
There are no edges between paths. The following four common sets
and all private classes have size $b_0\ge M(4g)$, with all classes
independent. Complete joins are specified below. There are no other
edges except the leaves added last.

* Join $H_A$ to $H_B$ and each to the corresponding shore on
  every path.
* On each path take private classes $p,s,q,d$. Join $p$ to $s$,
  and both to $A$ and $H_B$. Join $q$ to $d$, and both to $B$
  and $H_A$.
* Join $Z_0$ to $Z_1$. Join $Z_j$ to both path ends $u,v$ on
  all records of index $(i,j)$.
* Give each exterior vertex its own pendant leaf.

All triangles use $p,s$ with one common tip in $A\cup H_B$ or
$q,d$ with one in $B\cup H_A$. Possible tips on either spine
are independent. The graph is four-clique-free and the paths
and their contacts to $Z_j$ are bare. The leaves together with all
path ends form an independent maximum, by the perfect bare matching
of leaves to exterior points and path ends to middle points.
These are genuine separated records of a single maximum. The
opening has size $8g$.

Ignoring the $Z_j$ contacts temporarily, simultaneous loss of
both shores in an originally safe exterior requires meeting all
four private classes on that record. Indeed $H_A$ and $H_B$
cannot coexist and each excludes the opposite private pair by a
triangle. On restoring the contacts, a hit on $Z_j$ can spoil
one point of an available shore, leaving its middle point.
At most one of $Z_0,Z_1$ is hit. Thus within each group missing
the two $p$ classes together guarantees **three** returns, as
does missing the two $s$, the two $q$, or the two $d$ classes.
These are four disjoint independent tests per group, anticomplete
between groups. Use three slots and the additional test in §1.
The resulting gain with no deletion is
$$
                          M(3g)-8g .                               \tag{3}
$$

All the following comparisons concern a return proof adding
opened points to every compatible exterior selection, with arbitrary
triangle-free sites, originally safe rows disjoint on site edges
and common exterior deletion. Empty exterior bounds independence
by $4g$ by the path matching, so deleting $b_0$ points already
prevents gain. Under any cheaper deletion the following hold.

1. A singleton from $Z_j$ leaves at most one return on every
   path of type $j$ since the middle edge is bare. Every test
   guaranteeing two points of even one such path must therefore
   contain every surviving member of $Z_j$. Two disjoint tests
   on that path are impossible, even for arbitrary choices of
   two returns. A single independent test guaranteeing **four**
   on a group would have to contain survivors from both adjacent
   common sets, also impossible.
2. A site guaranteeing any predetermined point must exclude a
   survivor of $H_A$ or $H_B$ according to the point's shore.
   Users of either fixed survivor form an independent set, so
   requiring this of every site allows at most $8g$ sites.
3. Pick one surviving $z\in Z_0$. Sites seeing it are independent
   and number at most $4g$. All other sites induce a triangle-free
   graph of independence number at most $3g$, since every independent
   set there is compatible with the singleton $z$ and only $3g$
   points can return. Hence the gain is at most $M(3g)+4g-8g$.
   In (3) this loses only an additive $4g$ in the upper estimate.
4. Deletion alone cannot guarantee even one return across the
   opening at this price. One representative from every private
   class blocks all opened points at once. The selected private
   edges still have tips in surviving $H_A,H_B$, so this selection
   is intrinsically safe in the remainder.

The example is below first-failure order. It separates pooled and
individual guarantees in the presence of the single-record
obstruction from [BalancedRecords](BalancedRecords.md). It does
not establish that the pool tests can be supplied in every
first failure. In (2) the two kinds of physical resistance may
still coexist.

[Checks](pooled_shores.py) exercise the counting rule, witness
compression and physical control.
