# Paths paid for by private maximum traces

The private maxima of [TraceAnchors](TraceAnchors.md) can
all exist and every label can have arbitrarily many
length-three paths to the same point of the row, yet a
single reconstruction gains one vertex per label. The last
interior point of the path has to coexist with the label
and its confined trace. We force distinct such points even
for marked targets. Within each certifying maximum the chosen
path also participates in a matching for **all** missing
row points.

## 1. The simultaneous order test

Use [TraceAnchors §1](TraceAnchors.md) in a four-clique-free
$H$ at safe cap $c$. Throughout, original safety excludes
bare edges and triangles of $H$, even for sets inside
$W\subseteq V(H)$. The row $D\subseteq W$ is independent.
There are $r$ originally safe packet rows in $W$. Write
$u(R)$ for the number for which $R$ contains neither an
isolate nor an edge of the row. For every originally safe
$R\subseteq W$ assume
$$
\begin{aligned}
 R\cap D=\varnothing&\implies |R|+u(R)\le c-h,\\
 u(R)>0&\implies |R|+u(R)\le c-1,\\
 |R|=c&\implies |R\cap D|\ge p
\end{aligned}
$$
with $h,p\ge1$. Write $n_0=|W|+r+h$. In particular these
hypotheses hold at the equal opening of CandidateReset
under the budget in TraceAnchors. The no-packet case just
needs the clear bound with $p=h$.

Let $P$ be independent in $W-D$ outside the packets, with
pairwise disjoint links $N_i=N_H(i)\cap W$. Put
$$
 U=D\cap\bigcup_{i\in P}N_i,\quad
 Z_i=D\cap N_H[N_i],\quad
 F_i=Z_i\cup U,\quad E=D-\bigcup_{i\in P} Z_i .
$$
Assume $|U|<p$. Choose any nonempty $I\subseteq P$ and any
target $d_i\in E$ for each $i\in I$, repetitions allowed.
Choose optional omissions $Y\subseteq W-P$. Write
$L_i=N_H(d_i)\cap W$. Call $x\in L_i$ near if it has a
neighbour in $N_i-Y$. We need the following records at $i$:

1. An originally safe $T\subseteq W-Y$ of size $c$ with
   $T\cap P=\{i\}$ and $S=T\cap D\subseteq F_i$.
2. **Every** original blocker for $d_i$ in $T$ meets the
   near set. A blocker is a singleton bare neighbour or
   the two other vertices of an original triangle.

There is always a blocker in part 1 since $d_i\notin T$.
A near endpoint $x$ of any such blocker supplies a path
$i,y,x,d_i$ with $y\in N_i-Y$ and $x\in T$.

**Theorem.** If no member of $I$ has a record then
$$
                        L(c)\ge n_0+|I|-|Y|.                     \tag{1}
$$
Here $L(c)$ is the maximum order at safe cap $c$. It equals
the triangle-free order $M(c)$ below a least failure. At the
failing cap use the actual maximum order. The same order test
works without targets at some labels, omitting part 2 there.

### Construction

Use the complete cross edges of [CrossSites §4](CrossSites.md)
instead of the ordered ones. Keep $H[W-Y]$. Install the packets,
$h-1$ full rows $D$, an anchor with row $P\cup(D-U)$, and
one site $z_i$ for each $i\in I$ with row
$$
                    N_i\cup(P-\{i\})\cup(D-F_i).
$$
Restrict rows off $Y$. There are no site-site edges. On the
old vertices also join each $i\in I$ to **all** non-near
vertices of $L_i-Y$. These additional edges are the change
that tests coexistence.

Here are the support details. Every $L_i$ misses $D$, $P$
and every $N_j$ by independence of $D$ and the definition
of $E$. In particular no addition joins two labels. The
new neighbours of $i$ are anticomplete to $N_i-Y$ and form
a subset of a single target link. Their internal edges have
the original target as a tip. Thus every triangle using a
new old-old edge consists of a label and two of its new
neighbours. There is no four-clique there since a target link
is triangle-free. No site sees both ends of an added edge:
packets avoid the labels and the other rows miss every
$L_i$. Each site row is safe in $H$, with no edge between
the three displayed parts of a copy row. Hence no old bare
edge acquires a tip and no four-clique uses a site.

### Proof of the cap

For an output safe selection with old part $R$, restore each
label absent from $R$ whose copy is used. This gives an
originally safe $T$ since the site rules out every original
bare neighbour and every selected link pair. Labels are
independent. Neither trace nor packet compatibility changes.
Apart from the packets and full sites there is at most one
unpaid point, either the anchor or a double $i,z_i$. A double
excludes all other labels and copies by bare cross edges.
The anchor excludes all original labels.

The first two rank bounds pay when the trace is empty or a
packet is used. Otherwise an excess needs $|T|=c$ and one
unpaid point. The anchor would force $S\subseteq U$, too
small. For a double at $i$ one has $T=R$, and the site
forces $S\subseteq F_i$. A non-near original bare neighbour
of $d_i$ cannot occur in $T$ since it is isolated in the
target link and its new edge to $i$ is bare. Two non-near
points forming a blocker would give a selected triangle
with $i$. This proves part 2 even for nonbipartite marked
links. Thus an excess produces a record, proving (1).

## 2. What must be simultaneous

Suppose $n_0=L(c)$. After any fixed $Y$ at most $|Y|$ labels
in $P$ can lack a record for **some** choice of target. Indeed
choose one bad target per exceptional label and use all those
labels as $I$. So the quantifier over targets is inside the
guarantee for each surviving label. The maximum can depend
on the target.

Fix targets and a nonempty $I$ with $|Y|<|I|$. There are
records at no fewer than $|I|-|Y|$ distinct labels of $I$ with
pairwise distinct near blocker endpoints $x$. Moreover
the endpoint at $i$ can be used as the representative of $d_i$
in an injection along original edges
$$
                D-S\longrightarrow T-D
$$
inside the chosen record, using only points of actual blockers.

**Inner assignment.** For each record at $i$, project each
blocker of $d_i$ to a near member. For every other missing
point of $D$ project each blocker to any one of its members.
For any set of missing points, dropping the union of their
projected neighbours allows inserting the whole set in $H$,
since $D$ is independent. The cap gives Hall. Fix any one
covering matching for this record. Its assigned endpoint for
$d_i$ is near. We do not need to extend a prescribed edge.

**Outer assignment.** For $A\subseteq I$ let $B_A$ be the
union of the assigned endpoints for the targets over all
records at the labels of $A$. Deleting $B_A$ in addition to
$Y$ can only shrink the near sets. Every remaining record
would have been an earlier record, yet each earlier record
lost a vertex of its $T$. So (1) gives $|B_A|\ge |A|-|Y|$.
Hall with $|Y|$ dummy destinations proves the assertion.
The first interior vertices $y$ are distinct automatically.
No $y$ equals any $x$ since all $L_i$ miss every $N_j$.
In particular for one common target these are internally
vertex-disjoint paths in the same old graph. The different
$T$ need not coincide.

For example at $Y=\varnothing$ every assigned endpoint
must satisfy
$$
               |F_i-N_{\rm bare,H}(x)|\ge p ,
$$
since $x$ coexists with the entire trace. Even when ordinary
path matchings are abundant, this filter or the actual
record test can rule out every assignment.

## 3. Direct theorem on the entire maximum-order graph

**No packet or trace hypothesis is needed for the path
conclusion itself.** Let $G$ have order $L(c)$ and safe cap
$c$. Choose any independent $P$ with disjoint neighbourhoods.
Fix any common target
$d$ at distance at least three from every label. For each
$i\in P$ choose any independent $D_i$ containing $d$ and
disjoint from $P$ and all label neighbourhoods. Require
every point of $D_i$ at distance at least three from $i$.
For instance $\{d\}$ always works. After any
$Y\subseteq V(G)-(P\cup\{d\})$ there are at least
$|P|-|Y|$ internally disjoint paths $i,y,x,d$ avoiding $Y$
from different labels (with target off $Y$). Each $x$ occurs
in a maximum $T_i$ meeting $P$ just at $i$ and avoiding
$Y\cup D_i$. Every blocker of $d$ there meets the near set.
The chosen $x$ represents $d$ in a matching of $D_i$ into
$T_i$ by actual blockers. In particular, before omissions
$$
 |P|\le |\{x\in N_G(d):x\text{ lies in some such maximum
 and has a neighbour in the corresponding label link}\}|.
$$

For the proof discard the anchor, packets and full rows
entirely. For any active subset $I\subseteq P$ and omissions
$Y$ add the remote contacts to each active label as in §1.
Use just the sites with rows
$$
                 N_G(i)\cup(P-\{i\})\cup D_i
$$
off the omissions. These three parts are pairwise disjoint
and anticomplete. No row sees both ends of a new contact
since every $D_i$ misses $N_G(d)$. The support proof is
unchanged. The order is $L(c)+|I|-|Y|$. Every excess must
use a double at some $i$ since the copies otherwise project
injectively. Its old part is the required maximum and $D_i$
is excluded by bare contacts. Thus if $|I|>|Y|$ at least
one record exists. The two Hall arguments apply with $D_i$
inside the individual record. In the outer argument none of
the assigned endpoints is the target, so all further omissions
still avoid it.

This applies directly at the least failure with $c=C$ and
order $L(C)$, regardless of the excess over $M(C)$, mark
minimality or existence of an unmarked pivot. The numerical
degree bound from this statement alone can also follow from
simpler deletion tests. The useful restriction is which
neighbours can serve, with the prescribed avoidances and
the same maximum paying for the entire matching.

## 4. A separation with many available paths

Let $l,p\ge2$ and $k\ge l$. Take an independent $D$ composed
of disjoint $p$-sets $U_1,\ldots,U_l$ and a point $d$. Use
[ContactTables §3](ContactTables.md) to realize the deficit
$\max(0,p-|S|)$ at every trace $S\subseteq D$ in a
triangle-free graph of cap $c_0$. This is possible since
adding one point lowers the deficit by at most one.

Add $l$ disjoint edges $i a_i$ with labels $i\in P$ and
join $a_i$ to $U_i$. Add $k$ points $v$ each seeing $d$,
every $a_i$, and its own private leaf. To give every pair
of labels distance three, also add a path of length three
between them with fresh internal vertices, giving each
internal vertex a private leaf. There are no other edges.
This graph $H$ is triangle-free. Its cap is
$$
                    c=c_0+l+k+l(l-1).
$$
The new label edges and pendant edges give the bound, and
all labels and private leaves attain it over every trace
optimum. Use $W=V(H)$, $h=p$, no packets. Every $p$-subset
is a maximum trace, so splitting $D$ fails.

The links of the labels are disjoint, $U$ is empty and
$Z_i=U_i$. Every label has a private maximum with trace
$U_i$: choose $i$, all $a_j$ for $j\ne i$, and all pendant
leaves over that trace optimum. Thus **every order** of
TraceAnchors fails with no deletion, by its exact first-label
test. There are also $k$ choices of $v$ in paths $i,a_i,v,d$
per label, allowing a simultaneous assignment even after
discarding $k-l$ of those choices.

Yet with target $d$ the only near points are these $v$.
A private maximum at $i$ must take every $a_j$ for $j\ne i$
to attain the matching bound. Thus no $v$ can occur in it.
No record survives. Formula (1) with no deletion gains $l$
over $|H|+p$. The advantage here is on the prescribed list
with no deletions. This low-order family is not a first
failure and other openings may work as well.

It remains open whether a maximum-order counterexample
can meet the simultaneous record requirements for all
eligible lists and targets. [Checks](trace_paths.py) test
the construction and the inner and outer assignments.
