# A joint order formula for packet returns without a fixed anchor

The optimizing seed in [PacketOwners §6](PacketOwners.md) gives a
bound on **every** subset of the independent labels. The same seed
need not appear in all the returns. We use this to optimize the
number of new sites over different groups of labels sharing one
deletion. The answer is a minimum over partitions of the available
rows. It gives the actual net order certified at unchanged cap.

Sections 4–5 give two controls with the same conditional deficits
and omission prices. Pooling groups in the first pays a deletion
that defeats every fixed singleton anchor in the direct split test.
In the second **no deletion** pays for the direct formula, even with
free choice of all rows. One joint exchange still gives a linear
order gain. Neither graph is a first failure.

## 1. Credits for a single site

Freeze the bare edges and triangles of one four-clique-free graph
$G$ of order $n$ and safe rank $C$. Fix independent labels $J$.
Write $\delta(A)$ for $C$ minus the maximum safe size through
$A\subseteq J$. For a positive integer $q$ put
$$
 p=\max_{A\subseteq J}(q|A|-\delta(A)).
$$
An integer upper bound for $p$ also works. In particular the small-seed
branch with optimizing $Y$ has $p=q|Y|-\delta(Y)$, and
$$
                     \delta(A)\ge q|A|-p                            \tag{1}
$$
even when $A$ omits the entire seed. No asymptotic input is needed
once this inequality is supplied.

Delete $D$ outside $J$ and keep all surviving edges. Use a finite
menu of originally safe rows $R$ outside $J\cup D$. A site sees
exactly its row. All sites are independent, including copies.
The old part $T$ of a safe selection is originally safe, since
no originally bare edge gains a tip. A row contains no triangle,
so there is no new four-clique. If a site is selected, $T$ misses
the isolates of its row and contains no edge of that row.

For label $x$ its blockers are original bare neighbours as
singletons and the other two points of each triangle at $x$.
Remove blockers meeting $D$, meeting an isolate of $R$, or
containing an edge of $R$. Let $t_R(x)$ be the minimum number of
points hitting the remaining blockers. Use
$$
                w_R(x)=\max(0,\min(q,q+1-t_R(x))).
$$
In a triangle-free graph $t_R(x)=|N(x)-(D\cup R)|$.
For any nonempty list $I$ of selected sites define
$$
         f(I)=\sum_{x\in J}\max_{R\in I} w_R(x).
$$
Then **$|T|\le C+p-f(I)$**. Indeed request just the labels with
positive maximum, forming $A$. For each missing label use one
best selected row. Delete a cover of its remaining blockers from
$T$ and add the label, for net cost at most $q-\max w_R(x)$.
Present labels cost zero. These operations work in union because
no two labels are adjacent and no blocker contains a label.
Apply (1) to the resulting safe set through $A$.

The same argument allows higher certified weights via a joint
exchange. For each selection of sites one must obtain **one**
originally safe replacement of $T$ of at least its size on which
each requested missing label can be cleared for at most
$q+1-\max w_R(x)$ points. No label is removed during clearance.
The replacement can depend on the entire selected list. More
generally it suffices to end with one safe set through $A$ of
size at least $|T|-q|A|+f(I)$, counting any restored labels in
the size. Section 5 uses this version.

## 2. Exact optimum for the certificate

Discard row types with $f(\{R\})\le p$. Write $E$ for the remaining
types. The maximum number of sites with repetitions satisfying
$$
                       |I|\le f(I)-p                                \tag{2}
$$
on every nonempty sublist is
$$
 \boxed{\displaystyle
      \rho(D)=\min_{\mathcal P\ {\rm partition\ of}\ E}
                   \sum_{B\in\mathcal P}(f(B)-p).}                  \tag{3}
$$
Use zero for the empty menu. This is exact for (2), not a
necessity for all cap-preserving installations. In particular
the output has order $n+\rho(D)-|D|$ at cap at most $C$.
At [maximum order](DistanceRecovery.md) we must have
$\rho(D)\le |D|$ for every common deletion. For equality one
can use the strict marked-edge test in [PacketConversion §1](PacketConversion.md)
on any attaining installation.

**Proof and construction.** Write $z_R$ for the installed count
at row $R$. The constraints are equivalent to
$z(B)\le f(B)-p$ for all nonempty $B\subseteq E$, by testing all
copies of the types in $B$ and using monotonicity. Each partition
gives an upper bound by summation. Starting empty, add a copy
wherever possible. Singleton bounds make this finite.
At termination every type lies in a tight set by integrality.
Two intersecting tight sets have tight union. Indeed $f$ counts
the union of the level sets
$$
             \{(x,j):1\le j\le w_R(x)\}
$$
and is submodular. Apply the inequalities on the nonempty
intersection and union, with the subtraction of $p$ twice.
The maximal tight sets therefore form an attaining partition.
This proves (3) without an assumption of compatible optimizing
selections for different rows.

A useful first-failure obstruction follows. Choose a minimizing
partition with fewest parts. Each part has a union of levels of
size $p+d_B$ with $d_B\ge1$ and $\sum d_B\le |D|$. Two different
unions share **fewer than $p$ levels**, since otherwise merging
would not increase the cost. In particular a deletion of $d$
vertices must confine all useful rows to at most $d$ such groups.
The total number of levels across them, counting repetitions, is
at most $(p+1)d$. This is a simultaneous restriction for the
entire menu after the same deletion.

## 3. A direct graph construction when $p=q$

Join labels $x,y$ when for each $j=1,\ldots,q$ there is a row
with $t_R(x)\le j$ and $t_R(y)\le q+1-j$ after the same $D$.
If this graph has $v$ vertices including isolates and $c$ components,
there is an installation of order
$$
                         n+q(v-c)-|D| .                             \tag{4}
$$
Use one site for each split on each edge of a spanning forest.
For a selected list orient each used edge from its first label
to its second. If its selected splits range from $l$ to $r$,
the two promised weights are $q+1-l,r$, with sum at least
$q$ plus the number selected there. On a tree start at one edge
and add edges meeting the previous tree at one endpoint. Each
added edge can duplicate at most $q$ credits there. Different
used trees have disjoint labels. Hence (2) holds.

This also explains why the endpoint budgets sum to $q+1$.
A missing label adds a point when restored and a present one
needs no clearing. For example an independent row missing just
one neighbour per label pays full credit on both labels in a
triangle-free graph. A single optimizing singleton does not
distinguish components that can spend the same deletion.

## 4. A module with essential crossing edges

We give the two controls explicitly. All graphs here are
triangle-free. The module adapts the binary tree in
[ExchangeVotes](ExchangeVotes.md) to keep **both** kinds of edges
used in the obstruction essential.

There is one leaf per bit. Inside a leaf put three disjoint edges
$u_jv_j$ for $j$ modulo three. Call their shores zero and one.
Use three selectors $z_j$ forming a clique, with $z_j$ joined to
$v_j,u_{j+1}$. Add a representative $r$ independent of these
nine points. Four independent neutral points each see all ten
points so far. In this description **replace every edge except
the three $u_jv_j$ by its own path of length three**. Write $b$
for the number replaced, here $b=49$.

The maximum size in the leaf is $b+5$. To see this, fixing the
original points gives one internal point per path except where
both endpoints occur, costing one there. Removing one endpoint
per such violation gives the upper bound by independence in
the unsubdivided graph plus $b$. The same reasoning works under
any forbidden original points. An independent choice attains
its size plus $b$ by completing paths. A top in the unsubdivided
graph needs the representative, one selector and one endpoint
of each matching edge. The selector forces both shores to occur.
Consequently even in the subdivided leaf forbidding the
representative or either whole shore loses at least one.
The neutral four with path completions attain $b+4$ without
any endpoints or representative. For **any one prescribed
endpoint** a top can have it as the unique selected member of
its shore. For $u_j$ use $z_j$ and for $v_j$ use $z_{j-1}$,
taking the other shore on the free edge. Erasing $u_jv_j$
allows a gain of one using $z_{j+1}$ and both ends of that free
edge.

Combine leaves in a full binary tree. At an internal node with
child representatives $u,v$, join them by a fresh length-three
path. Add a complete bipartite graph between $\{z,z'\}$ and
$\{y_u,y_v\}$, and edges $uy_u,vy_v$. Use $z$ as representative.
No triangle is created. If child neutral sizes are $d_1,d_2$,
put $d=d_1+d_2+3$. A neutral selection of size $d$ uses both
child neutral choices, one path interior and $y_u,y_v$. The
maximum is $d+1$. Indeed both children attaining their extra
unit forfeits the path interior. At least one child must attain
its extra unit to reach $d+1$, forcing the two switch places
to be $z,z'$. In particular every top uses the representative
and some leaf top. Any prescribed leaf top can propagate to
the root with neutral siblings. An extra unit after erasing
a matching edge propagates in exactly the same way.

Thus a tree on $s$ bits has neutral size $d=s(b+4)+3(s-1)$
and top size $d+1$. Requesting a binary word means forbidding
the indicated shore in each leaf. This drops its rank exactly
one. The same neutral selection works for every nonempty
family of words.

## 5. The packet data and the two wirings

Take $g\ge 16$ a power of two, $m=2g$ independent labels grouped
in pairs, and $q\ge1$. Use words of length $s=8gq+2q+1$.
Join each label to its indicated three endpoints at every bit.
Add the following disjoint modules.

* For each label $i$ use $q+1$ four-vertex paths. Join $i$ to
  their first endpoints and all other labels to their last
  endpoints.
* Give each label $q$ five-cycles, joining it to position zero of
  each. Positions start at zero in cyclic order.

All contacts of each label form an independent set. With no
labels the cap attained is
$$
                    C=d+1+2m(2q+1).
$$
With one label the tree loses one, exactly offset by the label.
Each cycle can still take two. A path pays two unless both
endpoints are blocked, when it pays one. For at least two
selected labels precisely their path groups lose one per path.
This proves the cap and
$$
 \delta(A)=0\quad(|A|\le1),\qquad
 \delta(A)=q|A|+1\quad(|A|\ge2).
$$
Thus $p=q$ and every optimizing seed is a singleton.
Use a prescribed maximum with first and third vertices on each
path, zero and two on each cycle, and a tree top with just one
active leaf at the last bit. Its omission prices on every label
subset are the same for both wirings below since the last bit
is identical. Outside the tree alone there are $2q+1$ private
bare blockers per label. With $q$ of order $\log g/\log\log g$
the packet counts have the scales of PacketOwners. The
construction uses no private leaves of degree one.

**Essentiality.** Erasing any bit contact of a label permits
that label together with a tree top meeting its prescribed
shores only at the released endpoint, and full path and cycle
contributions. This gives $C+1$. Erasing any matching edge in
a bit gives $C+1$ without labels by §4. These are precisely the
contacts and crossing edges used to price the rows below.

**First wiring.** Use $8q$ bits per group with zero on its pair
and one elsewhere. Use $2q+1$ final bits distinguishing first
and second labels in every pair. Delete all three zero endpoints
in each of these final bits. Within each pair the surviving
neighbourhood union is independent. The two endpoints of a
four-vertex path are nonadjacent, and no bit contributes a
matching edge. Apply (4) to get a net gain of at least
**$gq-3(2q+1)$**. This is linear in $C$.

In contrast, for every optimizing singleton seed no direct
installation of [PacketConversion §1](PacketConversion.md)
using its original allowances pays, even optimizing the deletion
and quotas. Here $a=0$ and each active label has $c+h_i\le2q+1$
by the pair deficit. A row needs at least three times the
Hamming distance minus $2q+1$ permanent deletions because every
differing bit presents three disjoint bare crossing edges.
With only the seed's partner active this costs at least $4q+2$
for at most $2q+1$ sites. For each other active group, its own
$8q$ bits require at least $24q-(2q+1)$ deletions, disjoint
across groups. With $l\ge1$ such groups at most
$(2q+1)(2l+1)$ sites are possible, below the deletion cost.
This comparison concerns original direct budgets, without
reoptimized deficits or exchanges.

**Second wiring.** Index labels by binary vectors of length
$\log_2 m$. Use $4q$ repetitions of the $m$ bits given by
binary inner products with all such vectors. Keep the last
$2q+1$ bits. Distinct labels differ on at least $4gq$ bits
since a nonzero binary linear form is balanced (translate by
a vector of value one).

Every useful direct row needs positive weight on two labels
since $p=q$. Each may miss at most $q$ undeleted neighbours.
Thus $|D|\ge 12gq-2q$, while even the one-part upper bound on
all sites is $q(m-1)$. **Every direct menu fails to gain for
every deletion.** This includes arbitrary independent rows,
not just rows using a prescribed pair.

**A funded return in both wirings.** Install $q(m-1)$ independent
sites with the same row, all the label contacts outside the tree.
This is an independent row. With any site present, those contacts
are absent. If any label is already present the old tree has
size at most $d$. Exchange it for the common neutral choice
without loss and add all missing labels. If no label is present,
the exchange may cost one but inserting the labels adds $m$.
In both cases the original graph has a selection at least as
large as the old part through all labels. Equation (1) proves
the cap bound. The net order gain is **$q(m-1)$ with no
deletion**. The exact deficit even allows $qm+1$ sites.

In this last argument the possible one-point loss is paid from
the restored labels, a direct modification of §1. On a witness
for erasing a bit contact there is already a label and the tree
has size $d+1$. Replacing that tree need not preserve size.
The output test instead deals only with originally safe old
parts avoiding the row. There is no inference of redundancy
from this exchange.

## 6. What the joint exchange must cost in a first failure

There is a direct test for the last construction without a
separated tree. In the original graph choose a row $R$ as in §1
and a region $H$ outside $R\cup D\cup J$. Use any $A\subseteq J$
with $\delta(A)>|D|$. For an answering old selection $T$ put
$U=T-(H\cup A)$ and $B=T\cap A$. Require $U\cup A$ safe.
It suffices to put in $H$ at least one point of every blocker
on the labels in $A$ not already removed by $D$ or the row.
Define
$$
 r_U(F)=\max\{|Z|:Z\subseteq H,\ U\cup F\cup Z\text{ safe in }G\}
 \qquad (F=B,A).
$$
An answering selection here means an originally safe subset of
$G-D$ missing the isolates of $R$ and containing no edge of $R$.
For each such selection the net exchange cost is bounded by
$$
                   r_U(B)-r_U(A)-|A-B|.
$$
Indeed replace its part in $H$ by an optimum through $U\cup A$.
If the maximum cost is $e<\delta(A)-|D|$, install
$\delta(A)-e$ independent sites on $R$. The old part of a
selection using any site has size at most $C-\delta(A)+e$.
This proves strict order gain at the same cap.

At maximum order there must therefore be **one** answering
selection with
$$
          r_U(B)-r_U(A)\ge |A-B|+\delta(A)-|D|.                    \tag{5}
$$
To obtain one of size at least $C-|D|$, attach $|D|+1$
sites and take an excess, which necessarily uses a site.
For every optimum $Z$ through $U\cup B$, project onto $Z$
all forbidden cliques in $U\cup A\cup Z$ meeting $A-B$.
They give nonempty singletons and pairs. Their cover number
is at least the right side of (5), since any cover leaves a
completion through $U\cup A$. Thus at least half that many
disjoint projected blockers must occur in each such optimum.
Rank loss in (5) survives arbitrary replacement within $H$,
which is stronger than a large cover on the initial selection.
In the two controls take $H$ the tree and $A=J$. The cost is
at most zero for every answer, exactly the funded case above.

## 7. Scope

This gives a precise barrier to inferring a direct installation
from packet data, even with essentiality of every edge used in
the obstruction. The controls have order only linear in the cap,
have other redundant contacts and are triangle-free. They do
not meet the maximum-order first-failure hypotheses. We have
not forced the required exchanges or a profitable partition rank
there. No numerical threshold or Lean endpoint is claimed.

[Checks](packet_rank.py) compare the rank construction with
direct packing and partition minima and test the controls.
