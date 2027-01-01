# Keeping the labels in a Ramsey replacement

[RecordSplits](RecordSplits.md) opens four points per record and
installs five sites. We can use **all** vertices of one extremal
triangle-free graph across all records. In particular the usual
independent labels can themselves be installed as sites, paid
through a different shore. Closing the resulting implications
makes this a test on exterior sets of size at most three.

For $t=2m$ and $m$ opened records the new order is
$$
                 n+M(t)-2t-|Z|,                                  \tag{1}
$$
where $Z$ is one exterior deletion and $M(t)$ is the maximum
triangle-free order at independence number at most $t$.
The last section gives an exact separation from **every** fixed
pool of at most $t$ returns within the stated installation model.
The benefit of changing pools can be exactly $t$ even after
optimizing the site graph and the deletion.

## 1. The switch

In a four-clique-free graph $G$ of order $n$ and safe cap $C$,
take disjoint originally safe shores $A,B$ each of size $t$.
Safety excludes bare edges and triangles. Index them by **any**
bijection as $a_i,b_i$ for $i\in[t]$. Put $W=V(G)-(A\cup B)$.
No condition is imposed on the graph between the shores.

Take a triangle-free $Q$ with a maximum independent set
$L=[t]$ and $|Q|=M(t)$, which has independence number exactly
$t$ since otherwise an isolate could be added. Write $D_v$
for the neighbours in $L$ of a site $v$ outside $L$. For
every independent $I\subseteq Q-L$,
$$
                    |D(I)|\ge |I|,\qquad D(I)=\bigcup_{v\in I}D_v,
$$
by adjoining all unseen labels. All statements work also for a
smaller template of independence number $t$, replacing $M(t)$
by its order in (1).

Draw $j\to i$ whenever $b_j a_i$ is an edge of $G$. Let $K_j$
be all indices reachable from $j$, including itself. Give each
site a list of original points it requests:
$$
         P_v=\{a_i:i\in D_v\}\quad(v\notin L),\qquad
         P_j=\{b_i:i\in K_j\}\quad(j\in L).
$$
In particular the $B$ requests can overlap without limit. All
labels can use the same list. The two sides play different roles
and may be interchanged before construction.

**Decoding.** Let the selected sites be independent, with $I$
outside $L$ and $J$ inside it. Let $K=\bigcup_{j\in J}K_j$.
Return
$$
         \{b_i:i\in K\}\ \cup\ \{a_i:i\in D(I)-K\}.                \tag{2}
$$
These are requested points. The two portions are anticomplete
by reachability. Their size is $|K\cup D(I)|\ge |I|+|J|$ since
$J\subseteq K$ and $J$ misses $D(I)$. Only coexisting requests
on each **single** shore need to be safe with the exterior.
In particular selecting labels changes the decoder even when
the selected nonlabels have not changed.

One can shorten a label's list. Start at $j$ and explore only
arcs whose destination belongs to
$$
            E_j=\bigcup_{v\notin L,\ vj\notin E(Q)}D_v .
$$
For selected $j$, all of $D(I)$ is in $E_j$. Thus a contact from
a reached point to an index in $D(I)$ still reaches that index.
This proves (2) with the shorter lists. The argument allows
different choices between full and shortened reach for each label.

## 2. A physical price for one output

For each site $v$ take row $R_v=W\cap N_G(P_v)$, using open
neighbourhood union. Make the following list. It is permissible
to pay by either exterior points or **discarded sites**.

* For a bare edge or triangle of $G$ in $R_v$, list its points
  together with site $v$.
* For an edge of $G[R_v]$ incident to a bare neighbour of a point
  of $P_v$, list its ends together with $v$.
* For $vw\in E(Q)$ and $x\in R_v\cap R_w$, list $\{v,w,x\}$.
* For a triangle $p q x$ of $G$ with $p,q$ on the same shore and
  $x\in W$, consider every way of requesting $p,q$ by sites
  $v,w$ that can be selected together (including $v=w$).
  List $\{v,w,x\}$.

Take a common cover $Z\cup U$ with $Z\subseteq W$, $U\subseteq V(Q)$.
Keep $G[W-Z]$, put in $Q-U$, and join every surviving site to
its surviving row. The new order is (1) less $|U|$.

**Proof.** Surviving rows are originally safe, and adjacent sites
have disjoint rows. Hence the graph has no four-clique, all
site edges are bare, and no originally bare exterior edge acquires
a tip. Any output safe set consists of independent sites and an
originally safe exterior $S$. Every selected site releases all
its requested points individually. Indeed their surviving bare
neighbours in the row are isolated there and hence bare contacts
of the site. An opposite triangle pair in $S$ would be a row edge
selected with the site. On each shore the released points coexist
with $S$ by the final list and safety of the shore. Now apply (2)
to obtain at least the output selection size in $G$. We use the
original template for the inequality on $D(I)$ even if labels
were discarded. No equality of distinct extremizers is needed.

At maximum order the cover number is at least $M(t)-2t$.
Maximal disjoint packing thus gives at least $(M(t)-2t)/4$
obstructions disjoint in **sites as well as exterior vertices**.
Each contains at least one of each. When only exterior deletions
are priced, drop the sites from the list and the denominator
becomes three. With the predetermined choice $U=L$ the switch
is unnecessary and the budget decreases by $t$, recovering
the reserved-label comparison. In particular a price much
larger than $t$ cannot be attributed solely to the label rows.

At a sufficiently large least failure of maximum order,
[RecordSplits §1](RecordSplits.md#1-physical-extraction) supplies
$t=\Omega((C/\log\log C)^{1/3})$ in any of the stated partitions.
By [Ramsey growth](RankLoss.md), the disjoint obstruction scale
is now $\Omega(t^2/\log t)$, compared with order $t$ for individual
pentagons. This is conditional on failure of (1) to give a gain,
as it must be in the extremal graph. It leaves the task of
finding a cheap cover.

## 3. An exact separation on actual conflict records

Use $m$ paths $u_i,x_i,y_i,v_i$ with $A$ consisting of the $u_i,y_i$
and $B$ of the $x_i,v_i$. Include every $u_i x_j,y_i x_j,y_i v_j$
and no other edge among these points. Write $t=2m$, and take
$t$ large enough that $d=M(t)-3t>0$.

Give every point of $A\cup B$ its own private neighbour. Add
$d$ common neighbours of all $A$ and separately $d$ common
neighbours of all $B$. Call these sets $H_A,H_B$. Give every
private or common neighbour a fresh leaf. There are no further
edges. The graph is bipartite with a perfect matching using
$u_i x_i,y_i v_i$ and the leaf edges. The $u_i,v_i$ and all
leaves form a maximum $T$, so the middle edges with their path
contacts really are disjoint records in the one-part partition.
The two shores are independent.

Delete $H_A$. Every nonlabel row now uses only private neighbours
of its requested $A$ points. Adjacent nonlabels cannot request the
same point by triangle-freeness of $Q$. Label rows use only the
other private neighbours and $H_B$. Hence the list is covered.
Formula (1) gives net gain **$t$**. The opening can face a common
bill asymptotically as large as $M(t)$.

### Upper bounds even with arbitrary rows

Keep the same opening and allow any exterior deletion, any
triangle-free site graph with disjoint rows at adjacent sites,
and arbitrary independent rows in the surviving exterior.
Require a **return proof**: for every independent site set and
every compatible safe exterior selection, one can add at least
as many opened points to that selection in the original graph.
Compatibility means that the exterior selection misses the
selected rows. The choice of returns may depend on both selections.
All calculations below concern this proof mechanism.

The empty exterior shows independence number at most $t$ by the
matching inside the opening. If both common sets have a survivor,
pick one from each. Their pair is independent and forbids every
opened point. Each site row must contain one of the two survivors.
Sites using one survivor are independent by row disjointness, so
there are at most $2t$ sites. Otherwise at least $d$ deletions
were paid and there are at most $M(t)$ sites. Hence the optimal
gain is exactly $t$.

Now restrict all returns to **any fixed pool of at most $t$**
opened points, possibly meeting both shores. Enlarge it to size
$t$ if necessary. Suppose one common set was erased, and $f$
of the pool's private neighbours were deleted. Add to the abstract
site graph $t-f$ independent labels for the surviving private
neighbours. Join each to all sites whose row contains that point.
The enlarged graph is triangle-free by row disjointness.

For any independent site set $I$, take as exterior selection
all those surviving private neighbours missed by its rows.
They are independent together. Each forbids its own pool point,
so at most $t$ minus their number of returns are available.
Consequently $I$ together with the unseen labels has size at
most $t$. The enlarged graph has order at most $M(t)$, leaving
at most $M(t)-t+f$ sites. The deletion cost is at least $d+f$.
After the $2t$ opening the net gain is at most zero. If both
common sets survive we already have this bound.

Equality is attained by erasing $H_A$, using $A$ alone and
discarding all labels of the template in §1. The gap is therefore
exactly $t$. The extra labels matter even against an optimized
fixed pool. This family has order twice its cap, well below
first-failure order. It does not rule out different recoveries
based directly on exterior rank.

[Checks](switch_template.py) test reachability, covers, actual
output ranks and the abstract label count. The unbounded statements
are paper proofs.
