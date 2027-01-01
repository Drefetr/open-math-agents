# Rebuilding at Ramsey order requires many distinct neighbourhoods

[PaymentCeiling](PaymentCeiling.md) bounds copies certified by marginal
payments. What if one uses **all actual conditional deficits**, changes
the rows, and even adds edges between copies? There is an obstruction
in the output graph alone. No hypotheses about the payment, witnesses,
or extremal tie-breaks are needed for it.

Write $\ell=\log C$ and $h=\log\ell$. Let $G$ be four-clique-free
of safe rank at most $C$, with $n\ge a C^2/\ell$ for fixed $a>0$.
Safety excludes bare edges and triangles of $G$. For every fixed
$\eta,\epsilon>0$ and all sufficiently large $C$,

> Covering the open neighbourhoods of any $\eta n$ vertices by
> Hamming balls of radius $C^{1-\epsilon}$ requires
> $\Omega_{a,\eta,\epsilon}(n/h)$ centres.

The centres are arbitrary subsets of the vertex set. In particular
one can choose that many actual vertices with pairwise neighbourhood
symmetric differences larger than the radius, by maximal packing.
The result uses the internal [mixed conflict bound](MixedConflicts.md).
With the independence preprint input of
[OriginalColours, §3](OriginalColours.md) the number improves to
$\Omega_{a,\eta,\epsilon}(n)$.

We also give a quantitative bound below. At the clearing scale of
PaymentCeiling it costs at least $n C^{1-o(1)}$ edge edits to turn
**any** blow-up on the surviving labels into an output of Ramsey
order, even without the preprint. The output may choose completely
new triangle supports.

## 1. A finite sampling lemma for blocks

Every neighbourhood is safe, since it is triangle-free and its
internal edges have a tip. Hence $\Delta(G)\le C$. Take $m$ disjoint
blocks of $t$ vertices each, safe in $G$. On the blocks form a graph
$Q$ joining two when **all** $t^2$ contacts are present. It is
four-clique-free by taking representatives, and
$\Delta(Q)\le C/t$. Let $E$ count the unordered pairs of blocks
having some but not all contacts.

Put $p=\min(1,m/(16E))$, with $p=1$ if $E=0$. There is an induced
subgraph $J$ of $Q$ on $N\ge pm/2$ blocks satisfying
$$
         e(J)\le 2p^2m C/t,\qquad \alpha(J)\le C/t.               \tag{1}
$$
For $pm<2$ take one block (we use $1\le t\le C$ and $m>0$).
Otherwise sample blocks independently with probability $p$. Subtract
from the sampled population the sampled partial-pair count and
$t/(4pC)$ times the sampled full-pair count. The expectation is
at least $pm-pm/16-pm/8=13pm/16$. Fix an outcome attaining
at least this bound. Delete one endpoint per remaining partial
pair. For the surviving $L$ blocks and $Z$ full pairs,
$
                  Z\le (4pC/t)(L-13pm/16).
$
Trim uniformly to $\lceil pm/2\rceil$ blocks. This is at most
$L$ and at most $pm$. Expected remaining edges are at most
$Z(pm/L)^2\le (16/13)p^2m C/t$, by
$(L-13pm/16)/L^2\le4/(13pm)$. Take a result no worse
than the mean. An independent set lifts to the union of its
blocks, safe since there are no cross contacts. This proves (1).

## 2. Applying the independence bound at the sampled scale

Assume $mt\ge\eta n/2$ and $2\le t\le\ell$. Put $A=C/t$,
$d=N/A$, and $R=1+e(J)/(Nd)$. Then
$$
          d\ge \frac{pmt}{2C},\qquad
          R\le 1+\frac{8C^2}{mt^2}=O_{a,\eta}(1+\ell/t).           \tag{2}
$$
For these parameters,
$$
                 \log d\le O(R\log(2R)).                           \tag{3}
$$
Here and below an upper bound for $\log d$ is automatic when
$d\le1$. We include the scale check since the ratio $N/A$ need
not be a fixed power of $A$.

Use the pair-only proof of [MixedConflicts, §§2–3](MixedConflicts.md)
on $J$, all edges forbidden, with rank bound $A$. If (3) fails
along a sequence, $d\to\infty$ and
$R\log(2R)=o(\log d)$. The initial weighted cost divided by $N$
is $R-1$. The same pivots, weight updates and stops apply for
$\lceil8A\rceil$ steps. In detail, with the cost stop
$100e^{612}RN$ the pivot threshold is $K=O(R)$.
The expected final cost plus $N$ is at most $e^{612}RN$, so
the cost stop has probability at most $1/100$. The expected
final entropy is at most $9NK\log(4K)=o(N\log d)$, so the
entropy stop has probability $o(1)$. The removed pivot mass is
at most $9A\sqrt d=o(N)$. The compensated mass martingale
has variance $O(AK^4d^2)=o(N^2)$ by $R=O_{a,\eta}(\ell)$
and $A\ge C/\ell$. These are all the scale requirements of
that proof. With probability at least $0.9$ the full process
runs, giving expected independent set size greater than $A$ by
the half-probability choice at each active step. This contradicts
(1). With the preprint input, simply use that at least half the
vertices have degree at most $4Rd$ to obtain
$A\ge cN\log(2+4Rd)/(1+4Rd)$ when $d\ge1$. Thus $\log d=O(R)$
in that version.

## 3. A row estimate

Assign at least $\eta n$ vertices to at most $\eta n/(4t)$
arbitrary centres at distance at most $\rho$ from their open
neighbourhoods, where $0\le\rho\le C/\ell^4$. We show
$$
 \boxed{\quad
 \log\!\left(\frac{C}{\ell(1+t\rho)}\right)
   \le O_{a,\eta}\!\left((1+\ell/t)\log(2+\ell/t)\right).
 \quad}                                                           \tag{4}
$$
The logarithmic factor on the right can be omitted with the
preprint input.

Discard vertices of degree at most $2t\rho$. They number at most
$C(1+2t\rho)=o(n)$ by greedy independent selection. Split each
remaining class into blocks of size $t$, discarding the remainder.
At least $\eta n/2$ vertices remain. Within a block, every row
differs from the first row in at most $2\rho$ positions. Thus the
intersection of the $t$ neighbourhoods is nonempty. Every block
lies in a single neighbourhood and is safe, even when it has
internal edges.

For each partial pair the contact matrix is nonconstant, so some
column varies between rows or some row varies between columns.
A corresponding coordinate differs from the first vertex of its
block on one shore. Charge that difference. Different block pairs
charge distinct differences, so $E\le 2mt\rho$. In particular
$p\ge1/(1+32t\rho)$. Apply (1)–(3) with this lower bound on $p$.
This proves (4).

For $\rho=C^{1-\epsilon}$ the left side is at least
$\min(1,\epsilon)\ell-O(h)$. Taking $t=\lceil K h\rceil$
for a sufficiently large constant $K=K(a,\eta,\epsilon)$
contradicts (4). Here the constants in (2)–(4) are uniform
over $2\le t\le\ell$. With the preprint version one can take
$t$ sufficiently large and constant. This proves the opening
claim.

## 4. Consequence for recovery

Suppose the starting design on the desired output vertices has
at most $s$ distinct open neighbourhoods. This includes arbitrary
independent blow-ups of an $s$-vertex graph, with no requirement
that the design already be four-clique-free. If $s\le n/(8t)$,
then the number $D$ of edge toggles needed to reach $G$ satisfies
$$
                D\ \ge\ n C \exp\{-O_a(h+(1+\ell/t)
                                     \log(2+\ell/t))\}.            \tag{5}
$$
Indeed at least half the rows change at most $4D/n$ positions,
since the sum of row distances is $2D$. If that radius exceeds
$C/\ell^4$ the result follows directly. Otherwise (4) gives
(5), absorbing polynomial factors in $\ell$. The same bound
holds up to constants for total Hamming error from $s$ arbitrary
row templates even when the proposed rows are asymmetric.

At the [saturation scale](PaymentCeiling.md#3-even-a-free-choice-of-the-optimizer-can-fail)
the clearing leaves $O(n_0/q)$ labels, where $n_0=\Theta(C^2/\ell)$
is the original order and $q=\Theta(\sqrt\ell/h)$. A successful
direct output at cap $C-o(C)$ needs order $n=\Omega(n_0)$.
Use a sufficiently small constant times $q$ for $t$ in (5).
The necessary number of changes is at least
$$
                    n C\exp\{-O(\sqrt\ell\, h^2)\}
                    = n C^{1-o(1)} .
$$
In particular changing $O(C^{1-\epsilon})$ contacts per vertex
on average cannot rescue this construction for any fixed
$\epsilon>0$. The conclusion allows arbitrary copy multiplicities,
selective deletions and arbitrary new support witnesses. It also
applies after discarding $o(n)$ exceptional output vertices by
restricting to the others, since intrinsic rank cannot increase
on restriction.

For **exact** copies there is an elementary finite check using only
smaller-cap comparison at the least failure. In a graph of cap
at most $C$ partition the vertices by equality of open neighbourhoods.
For $j\ge2$ take one representative of every class of size at least
$j$. Every safe set intrinsic to those representatives lifts to
$j$ copies per point. Equal open neighbourhoods give independent
classes and uniform crossing adjacency. A forbidden clique upstairs
would project to an original forbidden clique on the representatives,
also forbidden intrinsically. Therefore
$$
                   n\le s+\sum_{j=2}^C
                         \min\{s,M(\lfloor C/j\rfloor)\}.
$$
For $s=o(C^2/\ell)$ this is $o(C^2/\ell)$ by splitting at any
fixed large $j_0$ and then using Ramsey growth on the tail
through $\sqrt C$ and $M(i)=O(i^2)$ thereafter. This also
explains why extra conditional deficit alone cannot save exact
copying from a saturated opening.

No universal saturation claim for a **prescribed** concentrated
maximum follows. A successful reduction might retain many original
rows or introduce genuinely different contacts. The comparison
remains open.

[Checks](row_diversity.py) verify the block projection, the partial
pair accounting, the finite sampling step and the exact-copy lift.
