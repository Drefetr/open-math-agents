# Paying for the pairs left after simultaneous tip exchanges

A surviving triangle can help the return. Its tip is missing from
any intrinsic selection using the opposite edge, so a group of
such tips is available for exchange. We can spend that group to
remove selected endpoints. This changes the
[universal return](PoolRounds.md#5-exact-price-of-changing-the-pool)
test in two ways.

* Only the remaining obstructions need a physical deletion.
* That final deletion is **available again for every exchange**.
  A support can be deleted on one part of the graph and still
  supply a replacement on another.

The conclusion is a smaller-cap graph. The control in §4 separates
this test from universal return by an unbounded amount even with
growing minimum degree and no useful single-tip move on the
displayed selection.

## 1. A certificate in a fixed graph

Fix a four-clique-free graph $G$ of order $n$ and safe rank $C$.
Safety excludes triangles and bare edges (edges without a tip)
in the stated host. Let $J$ be a nonempty originally safe set and
let $r$ be an upper bound on the maximum number of points that
can accompany all of $J$ in the original graph. One can always
use $C-|J|$, or subtract the [conditional deficit](ParticipatingLabels.md).
Pay a preliminary deletion $K$ outside $J$, possibly empty. Fix
$W=G-(J\cup K)$ and use **intrinsic** safety there.

Project each original forbidden clique contained in $J\cup V(W)$
and meeting $J$ onto $V(W)$. Keep the distinct singletons and
pairs as a list $F$. Redundancies can be retained. For a list
$R$ write $R[T]=\{e\in R:e\subseteq T\}$. A safe $T$ in $W$
with $F[T]$ empty can accompany $J$ in $G$.

Start with $R=F$. Erase a record $e$ from the list if for every
safe $T$ in $W$ containing $e$ there is a safe $T'$ in $W$ with
$$
              |T'|\ge |T|,\qquad R[T']\subseteq R[T]-\{e\}.       \tag{1}
$$
Any certified sequence suffices. For instance the following
**local** rule needs no enumeration of selections.

Choose a nonempty independent set $Q$ in $W$ disjoint from $e$,
each of whose points is excluded by $e$ itself in $W$. For a
pair $xy$ take any nonempty group of its common neighbours in
$W$. These are independent by four-clique exclusion. For a
singleton one may take independent bare neighbours. Require
that $Q$ contain no singleton of $R$. On $V(W)-Q$ list

* $f-Q$ for every intrinsic forbidden clique $f$ of $W$ meeting $Q$,
* $f-Q$ for every record $f$ of $R$ meeting $Q$,
* $e$ itself.

If these sets have a cover $B$ with $|B|\le |Q|$, (1) follows
by taking $(T-B)\cup Q$. Indeed $T$ misses $Q$, all new conflicts
and new records are prevented, and $e$ was hit. The projected
sets are nonempty of size at most two. A record erased earlier
can be introduced by the present move.

Here and below erasing a record changes only the certificate.
No edge of $G$ or $W$ is changed.

## 2. Final deletions and the Ramsey test

Let $R$ be the remaining list. For $D\subseteq V(W)$ let $R_D$
keep the singletons outside $D$ and the pairs outside $D$ having
at least one tip **in $W-D$**. Write $\tau$ for minimum vertex
cover size, allowing singleton requirements. Then
$$
                    \boxed{s(W-D)\le r+\tau(R_D).}                \tag{2}
$$
Here $s$ is intrinsic safe rank. In particular to get $s(W-D)\le r$
it suffices to hit the remaining singletons and every triple
$xyz$ with $xy\in R$ and $z$ a tip in $W$. A single tip deletion
can kill arbitrarily many pairs.

**Proof.** Take an intrinsic maximum $S$ in $W-D$. It is safe in
$W$ and $R[S]\subseteq R_D$. Remove from $S$ a minimum cover of
$R[S]$. In $W$ undo the list erasures in reverse order. At each
step the current selection has no selected record of the list
before restoration. If the restored record is selected, apply (1)
for the list including it. Now none of that list is selected.
Size never falls. At the end the selection can accompany $J$,
so $|S|-\tau(R[S])\le r$. In particular a tip used in a swap
can belong to $D$. A point of $K$ cannot. Recomputing all the
exchange tests in $W-D$ would lose this distinction.

At the least failing cap let $M(i)$ be the maximum triangle-free
order at independence number at most $i$, $M(0)=0$. Assume
$n>M(C)$ and smaller-cap comparison for all ranks below $C$.
For every integer $0\le b<C-r$, it follows that
$$
  |J|+|K|+|D|<n-M(r+b)
       \quad\Longrightarrow\quad \tau(R_D)\ge b+1.                \tag{3}
$$
A violation supplies the actual smaller-cap counterexample $W-D$.
Even without comparison one can adjoin a disjoint triangle-free
extremizer of cap $C-r-b$ when $\tau(R_D)\le b$. This gains order
if $M(C-r-b)>|J|+|K|+|D|$.

## 3. What must resist on one selection

There is a stronger necessary condition than (3). Under its
strict order hypothesis take the same $S$ as above, of size
at least $r+b+1$. Among safe sets $T$ in $W$ of size at least
$|S|$ with $R[T]\subseteq R[S]$, minimize $|R[T]|$. The preceding
reverse argument with a cover of $R[T]$ gives
$$
                \tau(R[T])\ge |T|-r\ge b+1.                      \tag{4}
$$
Thus at least $\lceil(b+1)/2\rceil$ disjoint records coexist
on $T$ by maximal matching, and all its selected residual pairs
had surviving tips already in $W-D$. The selection $T$ itself
may use $D$.

For **any** independent $Q\subseteq V(W)-T$ containing no residual
singleton, form the family $\mathcal B_Q$ of projections onto $T$
of the intrinsic forbidden cliques and residual records contained
in $T\cup Q$ and meeting $Q$. For each $e\in R[T]$,
$$
                    \tau(\mathcal B_Q\cup\{e\})\ge |Q|+1.         \tag{5}
$$
Otherwise a cover allows the same simultaneous exchange, strictly
decreasing the optimized count. This uses one $T$ for every
choice of $Q$, including independent groups from different links.

In particular fix a selected residual pair $xy$ and let $Z$ be
all its tips in $W$ without residual singletons. They miss $T$.
For every $z\in Z$ consider its blockers on $T$ from the same
two lists. Discard those touching $x$ or $y$, and project each
remaining blocker arbitrarily to one of its points. Every
$Q\subseteq Z$ has at least $|Q|-1$ distinct projected points
in its union, since deleting those points and $x,y$ suffices in
(5). Hence **all but at most one tip have distinct further
contacts in $T-\{x,y\}$** by Hall with a dummy point. The
contacts come from actual blockers. The projection can be
adversarial because independence of $Z$ prevents joint blockers
using two tips. With only $x$ deleted the same argument gives
$|Q|$ distinct points outside $x$, possibly including $y$.

The last qualification matters. A tip with no further contact
can resist both one-end swaps only if both $xz$ and $yz$ are
residual pairs. Indeed either retained spoke is supported in $W$
by the removed endpoint. This conclusion concerns a tip without
a residual singleton. The simultaneous test (5) still applies
when individual swaps are all blocked.

### Keeping the actual owners of the residual records

For a proposed common deletion from one comparison bank in
[SharedCompletion](SharedCompletion.md), take any nonempty
$J$ in that bank. More generally the next argument holds for
any safe $J$. Write $m=|J|$, choose $1\le j\le m$ and suppose
$$
              m+|K|+|D|<n-M(C-j).
$$
Use $r=C-m$ and $b=m-j$ above. We may require the same $T$
to have **no selected erased record**. Indeed choose the
minimum residual count as before, break ties by maximum size,
then undo the erasures on this selection without first deleting
a cover. At each step only the currently restored record can
be newly selected among the erased records restored so far.
Removing it by (1) cannot introduce any residual record.
Minimality and the tie-break preserve both the residual list
on the selection and the size. Thus (4) and (5) still hold on
the final $T$.

Now for every original forbidden clique in $J\cup T$ pick
**any** one edge between $J$ and $T$. These cliques all cross,
and their exterior parts are selected residual records, each
already present on $S$. Every vertex cover of the picked graph
hits all those cliques, so has size at least
$m+|T|-C\ge m-j+1$. Bipartite matching gives at least that
many distinct owners in $J$ with distinct contacts on $T$,
for every projection on the same selection. At $j=1$ every
owner is represented. This does not give disjointness of
the unprojected cliques or of their tips. In particular it
does not identify a nomination with a surviving obstruction
without testing the original clique.

## 4. A separation with no low-degree vertices

Take integers $q,t\ge1$, $h=q+t$ and $a\ge2$. Use $d\ge1$
ordinary blocks. Each has a base of $2a$ vertices inducing
any triangle-free graph of independence number $a$ with a
perfect matching, and $a$ independent private tips seeing its
entire base. Use one special block with base $K_{h,h}$ and
$t$ independent private tips seeing it. Finally take $q$
independent points $J$ seeing every base and no tips.
There are no further edges. For growing minimum degree use
$K_{a,a}$ in every ordinary block and let $a,h$ grow.

All triangles consist of a base edge and a tip (possibly in $J$).
Every edge is supported, and four-cliques are impossible. Put
$D$ equal to the special tips and $K=\varnothing$. Then
$$
       C=2ad+2h,\qquad n=3ad+3h,\qquad r=C-q .
$$
Indeed with no $J$ selected, each block can take its whole base,
or at most half the base with its private tips. With at least
one $J$ selected, at most half of every base is possible, and
all tips and $J$ can be taken with those halves. Both bounds
are attained. Every vertex belongs to a maximum. Deleting only
$J$ or only $D$ leaves rank $C$, since all base edges retain
a tip. Deleting both leaves rank $2ad+h=C-h$ because the special
base becomes bare. The other blocks retain rank $2a$.

Here $F$ consists of all base edges. For each ordinary edge
use as $Q$ all $a$ private tips of its block. All its projected
requirements are covered by a minimum vertex cover of that
base of size $a$, including the edge itself. So erase all ordinary
records. On the whole base selection in $W$, replacing just one
endpoint by one private tip would leave a base edge by the perfect
matching, creating a triangle. No single such swap works.
The special records disappear from $R_D$ after deleting their
common supports. Formula (2) already gives cap at most $C-q$
at total cost $h$. For example take $t=1$ and $q\ge2$. Then
$M(q)\ge2q>h$ pays for a strict gain even at that weaker cap.

There are two useful checks on the distinction between hosts.
Taking $J\cup D$ as the return set from the outset proves the
sharp drop $h$ by the same ordinary exchanges with no final
deletion. Conversely, keep the original return $J$ and enlarge
the final deletion by one ordinary tip. The certificate still
works. On that block in the smaller graph the whole base is
still safe, but every selection avoiding its base edges has
size at most $2a-1$. Requiring the exchanges to stay in that
smaller graph would fail.

In contrast any deletion outside $J$ making **every** intrinsic
selection able to accompany $J$ must in each ordinary block
delete all private tips or cover all base edges. Otherwise a
surviving supported edge alone refutes the requirement. This
costs at least $ad$ outside $J$ and exactly $ad+t$ suffices
and is necessary including the special block. For fixed $q,t$
even $M(q+t)$ is eventually much too small for that bill.
The comparison is for this prescribed return and disjoint
recovery. The family lies below Ramsey order, and other returns
may be cheap.

The new test does not show that the nominations in
[SharedCompletion](SharedCompletion.md) supply an affordable
choice of $J,K,D$. For that implication one needs a way to
exclude (4)–(5) on the same selection or a different funded
construction. A count of incompatible users does not control
the blockers of their possible replacements.

[Finite checks](tip_exchanges.py) exercise the deletion order,
simultaneous blockers and the separation. The general proofs
are on paper.
