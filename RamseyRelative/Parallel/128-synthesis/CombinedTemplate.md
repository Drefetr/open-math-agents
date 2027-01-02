# Combining a return count and a deficit in one Ramsey template

Let $M(k)$ be maximum triangle-free order at independence at
most $k$, $M(0)=0$. In a four-clique-free graph $H$ of safe cap
$C$, suppose $b$ independent labels have disjoint rows with legal
union, and every safe selection through any label has size at
most $C-a$. Then for $b\ge r(a)$ we can add
$$
             \boxed{M(a+b-r(a))-2(b-r(a))}                       \tag{1}
$$
vertices at cap $C$. Here $r(a)$ is the largest chromatic number
of a triangle-free graph of independence at most $a$. We give
a self-contained bound $r(a)=O(a/\log(a+2))$ for positive $a$.

The two allowances enter **one** Ramsey argument. Reserving all
$b$ labels naively leaves positions with no request. We colour
that induced graph and use different witnesses there. This differs
from [RecoveryLayers](RecoveryLayers.md), which installs separate
templates, and [ReturnSlots](ReturnSlots.md), where unconditional
slack already pays positions with no request.

## 1. The finite construction

Safety excludes triangles and edges without a tip. Take $t$
independent labels $P$ in $H$ with pairwise disjoint open
neighbourhoods $R_i$. Require their union safe in $H$ and every
bare neighbour of a label isolated in the union. This is the legal
union condition. Suppose each safe selection meeting $P$ has size
at most $C-a$. Put $W=V(H)-P$.

Take a triangle-free graph $Q$ of independence at most $a+t$ with
$t$ independent positions identified with $P$. Partition its
remaining positions into $D$ seeing a label and $E$ seeing none.
Then $\alpha(Q[E])\le a$ by adjoining all label positions.

Open $P$ and keep $H[W]$. Install $Q-P$. At $v\in D$ use the
union of $R_i$ over its adjacent labels as row. At each $v\in E$
use any row $S_v\subseteq W$ safe in $H$. Require adjacent rows
disjoint. Among $D$ positions this is automatic by triangle
exclusion in $Q$. A selection passes a row if it misses its induced
isolates and contains no edge of the row.

For every $T\subseteq W$ safe in $H$ require
$$
    \alpha\big(Q[\{v\in E:T\text{ passes }S_v\}]\big)
                                  \le C-|T|.                      \tag{2}
$$
It suffices that every such $T$ passing any one of these rows has
size at most $C-a$. In particular one may colour $Q[E]$ and use
one such row per colour, disjoint between colours and from the
union of label rows.

**Proof.** The output is four-clique-free, site edges are bare,
and no exterior edge originally bare in $H$ acquires a tip. For
an output-safe selection let $T$ be its exterior and $U$ its
independent set of sites. Thus $T$ is safe in $H$ and passes the
selected rows. If $U$ sees no label, (2) pays the selection.
Otherwise let $I$ be the nonempty set of labels it sees. In $Q$
adjoin every unseen label to $U$, giving
$$
                  |U|\le a+|I|.
$$
In $H$ all of $I$ can join $T$. Each bare contact was an isolate
of a selected row, each blocking pair would be a selected triangle,
and labels are independent. Hence $|T|+|I|\le C-a$. This proves
the cap and gain $|Q|-2t$. In particular if (2) is omitted, any
actual excess uses **only** positions in $E$ and one exterior
selection of size greater than $C-a$.

For spare rows one may use full neighbourhoods of surviving
vertices outside $P$ anticomplete to $P$ with deficit at least
$a$ in $H$. Indeed a passing selection either contains the
vertex or can add it. The spare vertices need not be mutually
nonadjacent, and no joint legality of their rows is needed.
Only the specified disjointness at edges is necessary.

For (1) put $t=b-r(a)$, use a Ramsey extremizer at $a+t$ and
choose any $t$ of its maximum independent set. Such a set has
size $a+t$, since otherwise an isolated vertex could be added.
The unreserved labels in $H$ supply the spare colours as just
described. They stay in the exterior, so no additional order
charge arises. At $a=0$ use $r(0)=0$. If spare rows are unavailable,
simply discard $E$. This gives the unconditional alternative
$$
                     M(a+b)-M(a)-2b                              \tag{3}
$$
by reserving all $b$ labels and using $|E|\le M(a)$.

## 2. A bound on spare colours

Here are elementary details to keep the asymptotics independent
of any sharp Ramsey estimate. In a triangle-free graph on $n$
vertices of maximum degree $\Delta\ge2$, take a uniformly random
independent set $I$. At each $v$ expose $I$ outside the closed
neighbourhood and let $k$ be the number of neighbours still free.
The conditional probability of selecting $v$ is $1/(1+2^k)$,
and the conditional expected number of selected neighbours is
$k2^{k-1}/(1+2^k)$. The neighbours are independent.

If $k\ge(\log_2\Delta)/2$ the latter expectation is at least
$(\log_2\Delta)/8$. Otherwise $\Delta$ times the first probability
is at least $\Delta/(1+\sqrt\Delta)$. Summing over $v$, the sum
of both quantities is at most $2\Delta\,\mathbb E|I|$. Thus
$\alpha\ge c n\log(\Delta)/\Delta$ for an absolute $c>0$.
Also $\alpha\ge\Delta$. Together these yield
$\alpha=\Omega(\sqrt{n\log(n+2)})$, by splitting at
$\sqrt{n\log(n+2)}$ and using monotonicity of $\log x/x$ for
$x\ge3$. Bounded degree follows by greedy colouring.

Repeatedly removing an independent set of this guaranteed size
colours the graph in $O(\sqrt{n/\log(n+2)})$ colours. Indeed
while the remaining order is between $N/2$ and $N$ the cost is
$O(\sqrt{N/\log(N+2)})$. Sum the dyadic ranges down to $\sqrt n$
geometrically and use the same range bound below that with the
logarithm replaced by a constant. If $\alpha\le a$, the first
estimate gives $n=O(a^2/\log(a+2))$, proving the stated bound
on $r(a)$.

## 3. Order consequences

If $H$ has order $L(C)-q$, where $L(C)$ is the maximum possible
order at cap $C$, every gain above is at most $q$. In particular
let $s$ be least with $M(s)>q+2b$. For $b\ge r(a)$,
$$
                         a+b-r(a)<s.                             \tag{4}
$$
The statement still applies if $H$ was obtained by a same-order
reset preserving cap and the required through-label prices.

The combined price can exceed both $M(b)-2b+M(a)$ and
$M(a)+b$ by an unbounded amount. Take $b=a$ and use
$M(2a-r(a))>(9/4)M(a)$ along an unbounded sequence. To justify
that sequence, recall the elementary random construction in
[ReturnSlots §2](ReturnSlots.md). With edge probability
$n^{-3/4}$ the expected triangle count is $O(n^{3/4})$ and
the expected number of independent sets of size
$\lceil 4n^{3/4}\log n\rceil$ tends to zero by the binomial
bound. Deleting one point per triangle yields
$M(k)=\Omega((k/\log k)^{4/3})$ by choosing $n$ a small constant
times $(k/\log k)^{4/3}$. If the displayed strict jump failed
eventually then $M(\lfloor1.95a\rfloor)\le(9/4)M(a)$ eventually
by Section 2. Iterate along $a_{j+1}=\lfloor1.95a_j\rfloor$
from sufficiently large $a_0$. Growth of at least $1.94$ in the
argument contradicts the lower bound since $1.94^{4/3}>9/4$.
No comparison of consecutive jumps is used. These hypotheses
are realizable, for instance by the common deficit construction
in RecoveryLayers §5 with $a$ roots. This comparison concerns the
two displayed guarantees, not all other openings.

## 4. Returning to the matching barrier

Use [BankReset §4](BankReset.md) with its $p=\tau(F)$ requests
and $a$ blocks. An assignment preserving the prescribed deficit
can separate exactly $b=\nu(F)$ requests. Their rows lie in the
independent bank and are jointly legal, so (1) applies to the
separated subset. All other requests stay in the graph. This is
compatible with their full bank contact, since $P$ in Section 1
consists only of the labels actually opened.

For $p\ge a$ and $p$ sufficiently large, the gain is at least
$M(a)+p$ uniformly in $F$. Indeed $b\ge p/2$ by taking the
endpoints of a maximal matching as cover. Thus $t=b-r(a)\ge p/3$
eventually, uniformly since $r(a)=o(a)$ and bounded $a$ cost
boundedly many colours. Now
$$
 M(a+t)-2t\ge M(a)+M(t)-2t\ge M(a)+p
$$
by disjoint union and $M(t)\ge5t$ eventually. Hence the matching
barrier to full separation does not prevent the full target gain
even when only half the requests separate.

For these particular controls one can also use ReturnSlots
directly on all the leaves and larger shores, using one slot per
matched edge and one per block. The combined theorem needs no
additional slots for the $a$ units and allows supported edges in
the rows. The open issue is forcing enough jointly legal rows or
another payment in an actual maximum-order failure.

[Checks](combined_template.py).
