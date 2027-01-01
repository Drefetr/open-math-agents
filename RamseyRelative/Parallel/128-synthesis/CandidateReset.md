# A bounded template for replacing all candidate contacts

The opposing maxima in [TipTransfers](TipTransfers.md) **can**
defeat every simultaneous pair change on one graph. They can
even defeat every nonempty triangle-free wiring if the only
permitted exterior change is deleting incidences. We give a
connected family with actual maxima witnessing this. Changing
the external contacts freely on the same opening gives a
Ramsey order gain.

For that larger operation a template with a prescribed surplus
can be reduced to at most **twice the surplus** vertices.
At equality of the owner and candidate counts, a single edge
is a complete test for the existence of a positive template
surplus. The reduction retains the actual triangle supports.

## 1. The operation and price

Use the following hypotheses from [TipTransfers §1](TipTransfers.md).
In a four-clique-free $H$ of cap $c$, safe selections avoid
triangles and bare edges. A safe set $D$ has the property
that every clear selection has size at most $c-p$. Clear
means originally safe and containing no isolate or edge of
$H[D]$. There are $t$ independent owners $X$ and a candidate
set $B$, disjoint from one another and from $D$. Put
$W=V(H)-B$.

Use $r$ safe packet rows in $W$, each assigned to one owner
and containing all but at most $o$ points of $D$. Require
that for each packet there is a set of at most $o$ omissions
in $D$ whose removal from any originally safe selection
compatible with the packet makes it clear. A row is compatible
if the selection contains no isolate or edge of that row.
The rows $E\cup(D-N_H[E])$ with $o\ge |D\cap N_H[E]|$
from TipTransfers satisfy this. For a clear selection inside
$W$, every owner without a blocked packet must be absent and
individually insertible in $H$. These conditions suffice even
without independence of $B$.

Remove $B$ entirely. Keep $H[W]$. Install the packets and
$f\ge1$ full rows $D$ as mutually nonadjacent sites.
Separately install a triangle-free graph $Q$, with each
vertex $v$ seeing any originally safe row $J_v\subseteq W$.
Require disjoint rows across edges of $Q$. There are no
edges between $Q$ and the other sites. No incidence of $B$
is prescribed. The order is
$$
                      |H|-|B|+r+f+|Q|.
$$
Write $q=\alpha(Q)$ and $\tau(Q)=|Q|-q$ for its vertex
cover number.

Every site row is triangle-free and every edge inside it
was originally marked. Thus there is no four-clique or new
tip on an originally bare edge. The edges of $Q$ stay bare.
A selection in $W$ is tested with tips in the **whole
output**, including all sites. Let $\mathcal R_Q$ be this
family, independent of the positive multiplicity $f$.
It is contained in the originally safe family. Write $Q_R$
for the induced graph on sites of $Q$ with rows compatible
with $R$. As in TipTransfers, the exact output rank is
$$
 \max_{R\in\mathcal R_Q}
  \bigl(|R|+u(R)+f\mathbf1_{\{R\text{ clear}\}}+\alpha(Q_R)\bigr), \tag{1}
$$
where $u(R)$ counts compatible packets. No triangle uses two
sites. A site is blocked exactly by a selected isolate or edge
of its row.

**Price.** If $o+r+q\le p$ and $p+t-r-q\ge1$, take
$f=p+t-r-q$. The cap holds precisely if
$$
               \alpha(Q_R)\le c-|R|
               \qquad(R\in\mathcal R_Q,\ |R|>c-q).               \tag{2}
$$
Indeed these inequalities are necessary even with no full
site selected. For clear $R$ at least $t-r+u(R)$ owners can
be inserted together in $H$ while preserving clarity. For
nonclear $R$ compatible with any packet one has
$|R|\le c-p+o$, paying for $r+q$. The remaining nonclear
selections are handled by (2) or their size. This gives
$$
               L(c)\ge |H|+p+\tau(Q)-(|B|-t),                     \tag{3}
$$
where $L(c)$ denotes maximum four-clique-free order at cap
$c$. Below a least failing cap $C$ use $L(c)=M(c)$, the
triangle-free comparison order. At $c=C$ one uses the
actual maximum order, with no assumption on its excess.

## 2. Compressing the existence test

Fix $k\ge1$, $t\ge1$ and
$$
                              o+r+k\le p .
$$
The following are equivalent.

1. Some installation of §1 with at least one full row has
   cap at most $c$ and $\tau(Q)\ge k$. Its size, independence
   number and full-row multiplicity are unrestricted.
2. There is a triangle-free $Q_0$ with safe rows disjoint
   across edges, $\tau(Q_0)=k$, $|Q_0|\le2k$, satisfying (2)
   with its own witnesses.

In particular the second test only uses selections of sizes
$c-k+1$ through $c$. It still quantifies over rows in the
entire exterior. This is a bound on the template, not on
the complexity of finding the rows.

**Proof.** Take an inclusion-minimal induced subgraph $Q_0$
of the first template with cover number at least $k$. A vertex
deletion costs at most one in cover number. Thus its cover
number is $k$ and deletion of any vertex decreases that
number by one. Consequently every vertex is omitted by
some maximum independent set of $Q_0$.

For completeness, for any nonempty family of maximum
independent sets with union $U$ and intersection $I$,
$|U|+|I|\ge2\alpha(Q_0)$. Start with one set. On adding
another maximum $A$, the lost intersection $I-A$ can be
combined with $A\cap U$ since every point of $I$ is
nonadjacent to all other points of $U$. Thus
$|I-A|\le |A-U|$, proving the claim by induction. For the
whole family $I$ is empty, so $|Q_0|\ge2\alpha(Q_0)$ and
$|Q_0|\le2k$.

Keep just these template vertices with their old rows.
Dropping sites can only remove tips inside $W$, hence
$\mathcal R_{Q_0}\subseteq\mathcal R_Q$. The retained row
compatibilities are unchanged. Necessity in (1) gives (2)
for $Q_0$, even if the original installation did not use
the price formula. Conversely $q_0\le k$ so §1 applies.
The new full rows only repeat existing support. This proves
the equivalence.

At $|H|=L(c)-p$ and $|B|\ge t$ take $k=|B|-t+1$ whenever
the budget allows. A successful small test would gain one
vertex. Therefore **every** large installation in this
model at cap $c$ has $\tau(Q)<k$. The same conclusion uses
$k=L(c)-|H|-p+|B|-t+1$ at other orders if positive and
affordable. The statement concerns the surplus in (3).
Extra full sites obtained from slack beyond the bound in
§1 are a separate possible source of recovery.

### Equality and two rows

For $|B|=t$, $|H|=L(c)-p$ and $o+r+1\le p$, $k=1$.
The reduced template is one edge. For every two disjoint
originally safe rows there must be a size-$c$ selection
in $W$ compatible with at least one of them, safe using
the actual supports after installing those rows, the packets
and the full row. Otherwise (2) holds. A row here may have
internal marked edges. When originally bare contacts are the
only ones at $B$, deleting $B$ removes no triangle supports
and the tested size-$c$ family is simply the original maxima
avoiding $B$.

Here is a consequence not limited to individual candidate
pairs. For an originally safe row $J\subseteq W$ let $d_J$
be the minimum number of points one must remove from an
original size-$c$ selection in $W$ to make it compatible
with $J$, minimized over all such selections. They exist
by the preceding assertion using empty rows. In particular
$d_D\ge p$ by the clear bound. Any two such rows of positive
price satisfy
$$
                        |I\cap J|\ge d_I+d_J-1.                   \tag{4}
$$
Otherwise divide their overlap between two omission lists
of sizes below $d_I,d_J$, respectively. The trimmed rows
are disjoint and still block every such maximum. Indeed
compatibility with a trimmed row implies compatibility with
the original row after dropping the omitted points. This
contradicts the single-edge test.

For instance let $P\subseteq B$ be independent, suppose
$J=N_H(P)\cap W$ is originally safe, and every point in
$J$ bare-adjacent to a member of $P$ is isolated in $H[J]$.
Compatibility with $J$ permits restoring all of $P$ to a
selection in $W$, by checking bare blockers and triangle
pairs. Hence $d_J\ge|P|$, forcing
$$
                  |D\cap N_H(P)|\ge p+|P|-1                      \tag{5}
$$
for nonempty $P$. In particular **every candidate**, marked
or unmarked, sees at least $p$ contacts of $D$. For a single
candidate the link automatically satisfies the hypotheses.

## 3. One family blocking all simultaneous erasures

We now construct the obstruction in the old operation and
break it under the larger one. Let $t\ge4$. Take independent
candidates $B=\{b_1,\ldots,b_t\}$ and independent tips $U$.
Give each candidate a private tip $u_i$. For every pair $i,j$
give it a common tip $v_{ij}$ seeing exactly those two
candidates. One may give each pair arbitrarily many distinct
such tips. Write $\nu(S)$ for the maximum matching size
from $S\subseteq U$ into $B$ in this incidence graph.

Use [ContactTables §3](ContactTables.md) on $U$ to realize
the deficit
$$
                          d(S)=t-\nu(S).
$$
Indeed $d(S)+|S|$ is nondecreasing since each new tip adds
at most one match. Thus a triangle-free graph $G_0$ with
$U$ independent has a conditional maximum of size
$C_0-t+\nu(S)$ at **every** exact trace $S$ on $U$.
The construction is finite. Explicitly one can take the
decreasing function $|U|-t+\nu(S)-|S|$ and use the
binary-tree switches of ContactTables on its positive
levels. Every switch leaf at a positive level sees at
least one tip because the function vanishes at $U$.
All constants added by switches are absorbed in $C_0$.

Keep $G_0$ and the prescribed incidences to $B$, and add
one owner $x_i$ seeing $b_i$ and its three private leaves
$L_i$. Use no other edges. The connected host $H$ is
triangle-free. Put
$$
               D=U\cup\bigcup_i L_i,\qquad p=3t,\qquad c=C_0+3t.
$$
For a selection with trace $S$ at most $t-|N_B(S)|$ candidates
fit. Since $|N_B(S)|\ge\nu(S)$, the contribution of $G_0$
and $B$ is at most $C_0$. The owner stars contribute at
most $3t$. Take the empty tip trace, all candidates and
all private leaves for equality. Outside $D$ the contribution
of $G_0$ is at most $C_0-t$, and the owner-candidate edges
pay for at most $t$ more. Again the empty trace with all
candidates attains equality. Thus the clear rank is exactly
$c-p$. Use one packet per owner on
$\{x_i\}\cup(D-L_i)$, so $r=t$ and $o=3$. On a clear
selection missing $x_i$, its only possible blocker is $b_i$.

**Opposition for every pair at once.** Fix any one common
tip $v_{ij}$. Use the trace
$$
                   S_i=\{v_{ij}\}\cup\{u_l:l\ne i\}.
$$
It has a perfect match, so some selection of $G_0$ with
this trace has size $C_0$. Along with all private leaves
this gives an original maximum of $H$ avoiding $B$.
Only $v_{ij}$ blocks $b_i$. The analogous maximum with
$S_j$ has the same sole blocker for $b_j$. Both maxima
exist in the same host, and the choice of which one to
use can follow the proposed wiring.

Install any nonempty triangle-free graph on $B$ by deleting
only old incidences from $B$ to $W$ as in TipTransfers.
For each installed edge $b_ib_j$, at least one of its
spokes at $v_{ij}$ must go. The corresponding maximum
above can now take the released endpoint. This violates
the cap before any sites are selected. Other changes on
$B$ cannot interfere because no other candidate is needed.
For the empty wiring the clear optimum with all candidates
takes every site even after any spoke deletions. Thus there
is **no positive gain** with any simultaneous choice in
that model on this opening.

## 4. Resetting the same opening at Ramsey scale

Delete $B$. Take a triangle-free graph of order $M(t)$ and
independence number $t$ (a smaller number permits another
isolate). Reserve a maximum independent set with labels
$1,\ldots,t$. Let $Q$ be the remaining graph. For each
vertex of $Q$ take as its row the union of the $L_i$ for
its adjacent labels, as in [ReturnSlots](ReturnSlots.md).
These contacts were not available by retaining subsets of
the old candidate contacts. Rows are independent and
disjoint across edges. Every independent set $I$ in $Q$
sees at least $|I|$ labels since all unseen labels can be
adjoined to it.

For any $R$ in $W$ safe in the output, any usable independent
set $I$ in $Q$ therefore excludes at least $|I|$ entire
leaf triples. Each corresponding owner star contributes at
most one instead of three, and $G_0$ contributes at most
$C_0$. Consequently
$$
                         |R|+2|I|\le c .
$$
This proves (2). Since $q\le t$, $o+r+q\le3+2t\le p$.
Equation (3) gives at least
$$
                          M(t)-2t
$$
extra points over $|H|+p$, an unbounded superlinear gain
by [Ramsey growth](RankLoss.md). The original order
$|H|+p$ is attainable by adding $p$ full sites to $H$.

Even the single-edge test succeeds here. Every size-$c$
selection in $W$ needs all three leaves in every star.
The two disjoint rows $L_1,L_2$ therefore both block every
such selection. One edge already gains one vertex.

The host is well below extremal order. Its artificial private
leaves allow other easy improvements. What the example
settles is the failure of a universal argument based only on
retaining subsets of existing candidate incidences. It does
not show that the opposition can occur at full order. In fact
the private tips may be multiplied too: keeping one designated
copy per label in the proof preserves the opposing maxima.
Adding fresh contacts and testing **all** rows in §2 accounts
for information that the old opposition lacks.

The unresolved existence question at equality is to force
two suitable disjoint rows or exploit the intersecting
family and (4) in a maximum-order graph. At larger gaps
one must also find the opening and meet the depth and
packet budgets of §2. [Checks](candidate_reset.py) test
the reduction, the matching-deficit construction, and the
opposing witnesses.
