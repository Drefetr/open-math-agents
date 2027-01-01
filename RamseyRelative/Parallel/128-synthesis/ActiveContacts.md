# Simultaneous returns after exterior support loss

Opening an independent pool can make many old contacts unnecessary.
The test below discards them **after each common exterior deletion**.
It retains a contact if a different label restores the support that
would have made the contact unnecessary. This feedback is essential
even for the cap, with an unbounded gap in §4.

One consequence is a stronger packing theorem. The short paths of
[RandomSiteEdges](RandomSiteEdges.md) and the common neighbours of
[DenseLabelGroups](DenseLabelGroups.md) can carry disjoint evidence
of surviving triangle support. This includes the points witnessing
support, even when they lie off the paths.

## 1. The return rule

Let $H$ be four-clique-free of safe cap $C$. Safety excludes triangles
and bare edges (edges in no triangle). Fix independent labels $I$ of
size $t$. For any surviving exterior $W\subseteq V(H)-I$ keep $H[W]$
unchanged. Write $B_i$ for the neighbours in $W$ of $i$ along edges
**bare in the original $H$**. Start $R_i=B_i$ for every label.

* For each edge $xy$ of $H[W]$ with a tip in $W$, put both ends
  in every $R_i$ with $i$ adjacent to both ends in $H$.
* Whenever $xy$ is an edge in some $R_j$, put both ends in every
  $R_i$ with $i$ adjacent to both ends in $H$. Repeat to stability.

Use the least closure. A point of $B_i$ has no neighbour in
$N_H(i)$, so it cannot start a propagation. All rules are monotone
in $W$, including when a point loses its last exterior tip.
Let $K(W)$ consist of $H[W]$ together with the independent labels
seeing exactly their rows $R_i$.

**Simultaneous return theorem.** For $S\subseteq W$ safe in $K(W)$,
the largest set of labels returnable together to $S$ in $H$ is
$$
 A(S)=\{i:S\cap B_i=\varnothing,\quad H[S\cap R_i]\text{ edgeless}\}.
                                                               \tag{1}
$$
Every safe set of $K(W)$ is originally safe. In particular $K(W)$
has cap at most $C$, with all labels retained at zero order cost.

Indeed any exterior edge selected in $S$ must have a tip in $K(W)$,
either exterior or a label seeing both ends. Both rules ensure that
**every** original label seeing both ends still sees them both.
Thus (1) tests every possible triangle blocker. Original bare
contacts remain bare, and independence prevents any joint blocker
using two labels. The exterior already avoids original bare edges
and triangles. This proves both assertions. Every retained marked
contact is still marked, because it was inserted with its partner.

In fact the safe rank of the compressed graph is exactly
$$
 \max_{S\subseteq W\ {\rm safe\ in}\ K(W)} (|S|+|A(S)|).
$$
The set $S\cup A(S)$ works in the compressed graph itself since
the only bare label contacts there are the original bare ones.
The displayed maximum tests exterior selections with support from
all rows retained, even rows of unselected labels.

These rows are least among subrows preserving safety of every
selection in the direction above and keeping every retained
originally marked contact marked. A removed original bare contact
would free its two ends. Once an exterior edge has a retained tip,
omitting even one contact from another original label seeing that
edge would free the original triangle on that label and the edge.
Indeed the exterior edge is marked and any retained contact in
the triple stays marked by hypothesis. Induction on the rules
proves the claim. Allowing a lone retained contact to become bare
would invalidate this minimality argument.

**A smaller-cap use.** At maximum order $n=L(C)$ at the least
failing cap, let $M(c)$ be maximum triangle-free order at independence
at most $c$. Put $Y=V(H)-(I\cup W)$. For every nonempty $A\subseteq I$
we have
$$
     |Y|+|A|+\left|\bigcup_{i\in A} R_i\right|
                  \ \ge\ n-M(C-|A|).                               \tag{2}
$$
Remove $A$ and its rows from $K(W)$. Every intrinsically safe set
in the remainder stays safe on restoring vertices and can take back
all of $A$ in $K(W)$ since it misses their rows. Use the smaller-cap
comparison. Thus the same deletion pays for all rows lost through
the closure, even with the other labels still in the graph.

## 2. Physical witnesses and paths

A retained incidence $ix$ has one of the following certificates.
All labels remain available as witnesses and only exterior points
are charged.

* An original bare edge uses $x$ alone.
* A direct activation uses $x,y,z\in W$ with $ixy$ and $xyz$
  triangles. The tips $i,z$ are nonadjacent by four-clique-freeness.
* A propagated activation has an edge $xy$ with two distinct label
  tips $i,j$ and an exterior triangle $xuv$ with a label tip $l$
  on $xu$. Reserve $x,y,u,v$. To see this, at the first round
  adding $ix$ via $j$, both $jx,jy$ were present earlier. Trace
  the earlier incidence at **the same $x$** back to a direct
  activation. No incidence on this chain can be originally bare.
  One can take $xy$ without exterior tip since otherwise $ix$ was
  direct. Then $y$ differs from $u,v$. The tip $l$ can differ
  from both $i,j$.

For the third type require that such a propagation history actually
exists in $W$. Its internal derivation need not be reserved. The
reserved points certify the displayed diamonds, not an autonomous
derivation after arbitrary further deletions.

Here is a greedy packing with no fixed depth. Start with all exterior
points. Whenever two different labels with an unused pair have a
common row point or adjacent row points, take the corresponding path
of length two or three. Reserve the union of the two incidence
certificates just described (at most eight exterior points), delete
it from $W$, recompute the rows, and continue until impossible.
Any choices work. Let $m$ be the number of paths, $F$ their label
pairs, and $D$ all reservations. All the recorded configurations
coexist in $H$ with disjoint exterior supports. In particular each
marked end comes with an exterior triangle through its path point
and an actual diamond there. Two ends of one path may share evidence.

Write $k=L(C)-|H|$. At termination every two- or three-step path
between labels in $K(W)$ has pair in $F$. A maximal distinct-pair
packing there thus has size at most $m$, and slack is $k+|D|$.
[RandomSiteEdges §2](RandomSiteEdges.md#2-charging-the-actual-contacts)
applied to that graph proves
$$
                       k+m=\Omega(t^{3/2}).                        \tag{3}
$$
For a direct finite price at a maximum-order first failure, set
$r_i=|R_i|$. Rows on any independent set of $F$ are disjoint and
mutually anticomplete. Their union is safe in $K(W)$ since each
row is a neighbourhood. Taking earliest labels in random closed
$F$-neighbourhood orders gives $\sum_i r_i/(1+\deg_F i)\le C$.
The cheapest-half inequality of
[DensePools §2](DensePools.md#2-smaller-cap-price-for-the-cheapest-part)
and (2) give, for $a=\lfloor t/2\rfloor\ge1$,
$$
              n-M(C-a)\le 8m+a+\frac{aC}{t^2}(t+2m).              \tag{4}
$$
In particular $t=\Omega(C)$ forces $\Omega(M(C))$ disjoint
exterior records by $n-M(C-a)\ge M(a)$ and Ramsey growth.
For labels with no bare contacts each record contains an actual
exterior triangle. The distinct endpoint pairs are prescribed by
the paths, not necessarily by the direct tips of the diamonds.

## 3. A second allocation with support

The dense group conclusion also holds with this stronger packing.
Assume $k+m=O(t^{3/2+d})$, $a,d\ge0$, $\beta>0$ and
$a+3d+2\beta<1/2$. After the first packing allow any additional
$O(t^{3/2+d+a})$ exterior deletion. Recompute the rows. Run the
same greedy procedure on common points alone with quota
$\lfloor t^a\rfloor$ per pair. Row monotonicity keeps all these
pairs in $F$, so the additional reservations cost at most $8mt^a$.

At termination let $O$ be the overlap graph of the final rows.
Each edge has a full quota already allocated. All but $o(t)$ labels
split into groups of size $\lfloor t^{1/2-d-a-4\epsilon}\rfloor$
for sufficiently small fixed $\epsilon>0$, each missing at most
a $48t^{-\beta}$ fraction of pairs in $O$. Indeed the sampling
and concentration argument of [DenseLabelGroups §§2–4](DenseLabelGroups.md)
uses only $|F|=m$, $O\subseteq F$ and the absence of such a group
on a fixed positive fraction to construct its template. Install
it in the **final** $K(W)$. Nonedges of $F$ still give disjoint
anticomplete rows by monotonicity. Thus each requested union is safe
with bare neighbours isolated, adjacent sites see disjoint rows
and every independent selection returns its requested labels.
The template size $\lceil t^{3/2+d+a+2\epsilon}\rceil$ exceeds
all deletions plus $t+k$ for large $t$, the same contradiction.
This use of monotonicity allows a different least closure after
each reservation.

## 4. Two controls

For $t$ independent labels joined completely to an exterior matching
of $s$ edges, all label contacts are marked. The closure is empty.
Every label returns to every independent exterior selection together,
since all matching edges become bare. For $s=t^2$ the original rows
permit a common point for every pair with all points distinct. The
new packing is empty. The host has cap $\max(2s,t+s)$. It has substantial order slack.

Conversely take labels $a,b$, exterior $x,y,p,q,z,w$, and edges
$$
 ax,ay,ap,aq,bx,by,xy,xp,xz,pz,yq,yw,qw.
$$
The direct activations at $a$ restore support on $xy$. Neither
contact of $b$ activates directly, so stopping early would free
$b,x,y$. Replace $b$ by $h$ independent copies and each of $x,y$
by $3h$ independent copies, with complete edges over old edges.
Safe projection holds because triangles and bare edges lift exactly.
A maximum uses both large classes since omitting one gives at most
$4h+5$ points, below $6h+2$ for $h\ge2$. With both, $a,b$ are
excluded and at most one from each of $p,z$ and $q,w$ is possible.
Taking both classes with $z,w$ attains $6h+2$.
Stopping at direct activations permits all $h$
copies of $b$ in addition, raising the cap by $h$. The full rule
restores both contacts of every copy.

These results supply a simultaneous return and a sufficient
order-gain test. They do not prove that (2) fails or the required
supported packings are impossible at Ramsey order.

[Finite checks](active_contacts.py) accompany the paper proof.
