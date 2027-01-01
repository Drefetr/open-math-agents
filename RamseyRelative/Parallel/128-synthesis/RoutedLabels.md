# Routing the reserved labels through compatible chains

Choose the template after seeing the exterior. For the full-row
request model, a single extra site is possible **exactly** when
one compatibility component contains two disjoint rows. There is
also a quantitative upper bound in terms of a vertex cover on the
labels. It is sharp. One can attain a gain of $M(h)-h$ from $h$
disjoint chains, even when keeping their initial labels as ordinary
reserved labels would only give $M(h)-2h$.

Here $M(j)$ is the maximum triangle-free order with independence
number at most $j$, with $M(0)=0$. The construction combines
[PathClosure](PathClosure.md) with [SwitchTemplate](SwitchTemplate.md).
In §4 we optimize even over arbitrary rows in a physical example.

## 1. What can any template buy?

There are $t$ labels with fixed contact sets $R_i$. A hereditary
family of allowed nonempty requests includes all singletons.
A site of request $D$ uses the union of the $R_i$ for $i\in D$.
Choose any triangle-free site graph $F$, requiring disjoint rows
and disjoint requests at adjacent sites. For every independent
site set $I$ require
$$
                 |I|\le\left|\bigcup_{v\in I}D_v\right|.           \tag{1}
$$
Equivalently one can adjoin the $t$ independent labels to $F$,
joining each site to its requests, to obtain a triangle-free
template of independence number $t$. Indeed all unseen labels
can accompany $I$. The baseline is one singleton site per label.
Let $g$ be the best excess of $|F|$ over $t$.

Let $K$ join labels with an allowed pair request. Within each
component $P$ of $K$ make a graph $E_P$ joining labels whose
rows are disjoint, regardless of whether their pair is allowed.
Let $h_P$ be its minimum vertex cover size. Then
$$
  \boxed{\quad g\le\sum_P (M(h_P)-h_P),\qquad
        g>0\ \Longleftrightarrow\ \text{some }E_P\ne\varnothing.\quad} \tag{2}
$$

Every request lies in a single component by heredity. Fix a
minimum cover $H$ in $P$. The sites requesting any point of
$P-H$ are independent together. Two such points either coincide,
forbidding adjacency by disjointness of requests, or their rows
intersect. So these sites number at most $|P|$ by (1).
The remaining sites in this component request only $H$. Adjoin
$H$ as abstract labels to them, obtaining at most $M(|H|)$
vertices by the same template rule. This proves the bound.

For the converse take a simple path in $K$ joining the disjoint
ends. Use a site per path edge requesting its two labels, and a
singleton per end. Join just the two end sites. Since one end
site is absent from any independent set, the selected path sites
can be assigned distinct requested labels by directing the path
towards the absent end site. Use singleton sites elsewhere.
This is the earlier path construction. The converse bound shows
that arbitrary request lengths and arbitrary triangle-free site
graphs cannot evade the zero-gain case.

## 2. Returning a reserved label through a path

Take $h$ vertex-disjoint paths in $K$, each of positive length,
from $x_i$ to $z_i$. Take any triangle-free graph $Q$ with a
maximum independent set indexed by the $h$ starts. For $v$
outside this independent set let $D_v$ be its neighbouring starts.
Require these requests allowed and their rows disjoint across
edges of the nonlabel graph. Also require
$$
       R_{z_i}\cap\bigcup_{x\in D_v}R_x=\varnothing
                         \quad\text{whenever }x_i\in D_v.          \tag{3}
$$
For example it suffices that the starts have disjoint rows and
every subset of starts is allowed, with each end row disjoint
from all start rows. The end rows can all coincide.

Keep the nonlabel graph and its requests. **Replace** each
abstract label $x_i$ by a site requesting only $z_i$, retaining
all its adjacencies in $Q$. Add an isolated pair site for each
path edge, and isolated singleton sites on all unused labels.
All site edges pass the disjointness tests. The resulting gain is
$$
                            |Q|-h.                                \tag{4}
$$
Indeed each path contributes its number of vertices minus one
in isolated sites. To check (1), match any selected nonlabels
to distinct requested starts by Hall in $Q$. A used start has
its end site absent. Assign its selected path edges towards
the end, never spending the start again. On every other path
assign the edges towards the start, leaving the end for its
singleton. Nothing requires paths to have equal length.

In particular if a cover $H$ from §1 supplies the starts of such
paths within its component and admits an extremal $Q$, that
component attains the upper bound. Choices can be made separately
on different components.

A useful interpolation has only $s$ of the $h$ starts routed.
Omit the other $h-s$ abstract labels from $Q$, with their starts
still available to nonlabels. The gain is $|Q|-2h+s$ by the same
proof. Thus a partial routing can pay a deletion even when
the unmodified template falls short.

## 3. One original graph and one deletion

Use a four-clique-free graph of order $n$ and safe rank $C$.
Safety excludes bare edges and triangles with witnesses frozen
in that graph. Open a safe shore $A$ of size $t$, optionally
also a disjoint safe shore $B$ of size $t$. Delete a common set
$Z$ outside the opening. Write $W$ for the remaining exterior.
Require no triangle with two points of one shore and a tip in
$W$. For $i\in A$ take $R_i=N(i)\cap W$. Allow a request when
its union row is originally safe and all original bare neighbours
of its requested points in $W$ are isolated there. This family
is hereditary and singleton requests qualify.

Install the sites of §1 on $G[W]$ with their rows. If $B$ is
opened, also install the $t$ abstract labels from (1), with the
edges prescribed there. Use the common row $N(B)\cap W$ at each
abstract label. Require it to pass the same safety and isolation
tests for $B$ and to avoid all site rows adjacent to a label.
This is the full switch. More local rows can use the reachability
rule of [SwitchTemplate §1](SwitchTemplate.md#1-the-switch) instead.

The output has order
$$
                            n+|F|-t-|Z|.                           \tag{5}
$$
Surviving rows are safe and disjoint across site edges. Thus
there is no four-clique, every site edge is bare and no originally
bare exterior edge receives a tip. A safe selection projects to
an originally safe exterior and independent sites. Without an
abstract label the exterior can take all requested points of
$A$ together. Bare blockers are excluded by isolated contacts,
triangle pairs by row edges and two-point obstructions by the
tip condition. Apply (1). With a selected abstract label it can
take all $B$ for the same reasons, and the enlarged site graph
has independence number $t$. Both arguments use the same output.

At maximum order, for **every** deletion meeting these tests
and every routed system above,
$$
                      |Z|\ge |Q|-2h+s .                           \tag{6}
$$
In particular $h$ full routes at the extremal template cost
at least $M(h)-h$. The contacts obstructing different routes
are paid only once. At zero cost (2) is an exact test for gain
within the prescribed request model. It does not characterize
all possible returns after arbitrary changes of rows.

## 4. A family where the entire routing premium pays

Let $h$ be sufficiently large, $t=2h$, and set
$$
                   d=M(h)-h-\lfloor h/2\rfloor>0 .
$$
Use the [record host of SwitchTemplate](SwitchTemplate.md#3-an-exact-separation-on-actual-conflict-records)
with the following contact sets. There are $h$ paths
$u_i,x_i,y_i,v_i$, with all edges $u_i x_j,y_i x_j,y_i v_j$
and no others among their vertices. Write $A=\{u_i,y_i\}$ and
$B=\{x_i,v_i\}$, taking unions over all indices. Add

* one private neighbour of each opened point,
* $d$ common neighbours of $A$, forming $D$,
* a set $P$ of $M(t)+1$ common neighbours of just the $u_i$,
* a set $R$ of $M(t)+1$ common neighbours of $B$.

Give each added contact a fresh leaf. All contacts are distinct,
and there are no further edges. The bipartite host has a perfect
matching on the outer path edges and the contact-leaf pairs.
The $u_i,v_i$ and all fresh leaves form a maximum, so these are
actual disjoint records for its one-part partition.

Delete $D$ and use paths of one edge in the request graph
from $y_i$ to $u_i$. The starts have disjoint rows, every
request is allowed, and (3) holds. The $u_i$ rows all meet
on $P$. Thus $K$ is complete, and the $y_i$ are a minimum
cover of the disjointness graph (use the matching $y_i u_i$).
With the full switch onto $B$ the resulting gain is
$$
                      M(h)-h-d=\lfloor h/2\rfloor.                \tag{7}
$$

### Optimality over arbitrary contact rows in the return model

Allow any exterior deletion and any triangle-free site graph
with independent exterior rows disjoint across edges. For every
independent set of sites and every safe exterior set missing
their rows require a simultaneous return of as many opened
points in the original host. Choices can depend on both sets.

At most $M(t)$ sites are possible by taking the empty exterior
and using the internal perfect matching. For positive gain some
$p\in P,r\in R$ therefore survive. If also $q\in D$ survives,
the independent pair $q,r$ forbids every opened point. All
sites must contact at least one of these two, giving at most
$2t$ sites since users of each point are independent. So $D$
must be paid in full.

The sites using $p$ or $r$ number at most $2t$ by the same
argument. On all other sites, adjoin independent abstract labels
for the surviving private neighbours of the $y_i$, adjacent to
their users. Say $f$ of these private neighbours were deleted.
The enlarged graph is triangle-free. Any independent set of
ordinary sites there can face $p,r$ and all unseen private
neighbours simultaneously. Only the $y_i$ not thereby blocked
can return. Hence the enlarged graph has independence at most
$h$ and there are at most $M(h)-h+f$ other sites. Subtract
$2t$ opened points and at least $d+f$ deletions to recover (7)
as an upper bound. This proves exact optimality for this model.

### Why disjoint groups alone can fail

Even with the $B$ switch, consider partitioning $A$ into groups
of pairwise disjoint surviving rows and using a separate (1)
template on each group. Under the same neighbourhood rule and
for positive gain, $D$ is gone and $P$ still has a survivor.
Each group contains at most one $u_i$. A group of size $b$
gains at most $g_0(b)=M(b)-2b$ before deletions. Groups of
size one gain zero. For $2\le a\le b$,
$$
                        g_0(a)+g_0(b)\le g_0(a+b-1).
$$
Indeed the [ordinary merge](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs)
gives $M(a+b-1)\ge M(a-1)+M(b)+a$ for $b\ge3$.
Use $M(a)-M(a-1)\le a+1$ by deleting a closed neighbourhood
in a triangle-free extremizer. For $a=b=2$ use $M(2)=5$
and $M(3)\ge8$ by the pentagon and the eight-cycle with
opposite chords. Since $\sum(b-1)\le h$ across groups and
$g_0$ is nondecreasing by disjoint union with an edge, their
total gross gain is at most $M(h+1)-2(h+1)$.

For infinitely many $h$ the jump $M(h+1)-M(h)$ is at most
$h/2$, since otherwise summation contradicts
[Ramsey growth](RankLoss.md). At those $h$ the gross bound
is at most $d$, leaving no positive gain. No monotonicity
of jumps is used. The host has order twice its cap and is
below first-failure order. The open issue is to force a system
beating (6) in a hypothetical failure.

[Checks](routed_labels.py) exercise the converse, routing,
common deletion and physical rows. The proofs are on paper.
