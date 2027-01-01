# A single wiring against all simultaneous choices

The cut in [MatchedWiring](MatchedWiring.md) tested a single
bipartition at a time. Here one can force **almost every pair**
in a matched set to have a surviving common tip, under explicit
size or trace hypotheses. This works with overlaps and even
with old edges between the candidates. An alternative bound
uses owner lists, which can have size $\exp(t^{1/3})$ for $t$ owners.

There is a reason to work on individual candidates as well.
We realize arbitrary graphs of allowable new pairs between
lists and compute the exact gain on those hosts. On a connected
family, every triangle-free test on the owners passes and so
does every candidate wiring of any prescribed bounded chromatic
number. A triangle-free candidate wiring still gains unbounded
order. These are separate classes of tests.

## 1. The common order obligation

Use [MatchedWiring §1](MatchedWiring.md). In brief, $H$ has safe
rank at most $c$, where safety excludes bare edges and triangles.
The safe row $D$ bounds clear selections by $c-p$. They are
safe sets containing no isolate or edge of $H[D]$. The $t$
independent owners $X$ have packets obeying the coverage and
omission conditions there. The blocker region $B$ misses $D$,
the owners and all site rows. Write $L(c)$ for maximum order at
this cap among four-clique-free graphs.

Fix a deletion $Y$ of size $y<t$ and write $V=B-Y$, $n=|V|$,
$k=t-y$. A legal wiring adds edges on $V$ to $H-Y$ without
creating any triangle. The following consequences use just
one graph and one deletion.

* If no $k$-set in $V$ matchable to $k$ distinct owners along
  original edges is independent in the new edges, the output
  with $p+y+1$ sites has cap at most $c$. This gains one point
  over $|H|+p$.
* Otherwise an actual excess, if one exists, has old part $T$
  clear of size at least $c-p-y$, containing no added edge.
  Every projection of its active blockers admits a matching
  of size $k$ inside $T\cap V$. Also every old edge inside
  $T\cap V$ has a tip surviving in $H-Y$. Indeed a site cannot
  support it and the wiring creates no triangle.
* At $|H|=L(c)-p$ such an excess must exist for **every**
  legal wiring. The same reasoning applies with the frozen
  rule of the two-pivot opening of MatchedWiring at equality.

For the first two claims use the proof of (2)–(3) there:
with $m$ unused sites an excess requires a full site and has
old deficit $a=c-p-|T|$ with $a+m\le y$. Restoring the
unblocked owners via any projected minimum vertex cover
forces matching size at least $t-a-m$. No extremality is
needed for this implication.

## 2. Sampling conditional on no new triangle

Group candidate edges into disjoint nonempty bundles indexed
by $i$. Using a bundle installs all its edges. Require each
bundle alone legal. Record the inclusion-minimal sets $A$ of
bundles creating a new triangle. These have size two or three.
Select bundles independently with probabilities $0\le u_i<1$,
then condition on legality. For any set $J$ of bundle indices
define
$$
 W(J)=\sum_{i\in J}-\log(1-u_i)
       +\sum_{A:A\cap J\ne\varnothing}
           \log\left(1-\prod_{i\in A}u_i\right).
$$
A forbidden set meeting $J$ several times costs only once.
Then
$$
       \Pr(\text{no member of }J\text{ used}\mid\text{legal})
                       \le \exp(-W(J)).                           \tag{1}
$$

**Proof.** The forbidden sets disjoint from $J$ are unaffected
by missing $J$. The numerator of the conditional probability
is exactly the probability of missing $J$ times that of avoiding
these disjoint conflicts. For the denominator take the latter
probability times at least the product of the probabilities of
avoiding each remaining conflict. Indeed decreasing events in
independent bits are positively correlated. To see this for
two events condition on the last bit, use induction for the
conditional covariance, and note that the two conditional means
are both decreasing in that bit, so their covariance is
nonnegative. Iterate on intersections. All denominators are
positive by the empty choice. This proves (1).

For a set $P\subseteq V$ write $J(P)$ for the bundles containing
an edge internal to $P$. Given any finite family $\mathcal P$
and positive weights $\pi_P$ summing to at most one, a single
legal wiring satisfies
$$
 W(J(P))\le \log(1/\pi_P)
       \quad\text{for every }P\in\mathcal P
       \text{ independent in the added edges}.                   \tag{2}
$$
Indeed the total probability of missing any of the sets with
strictly larger price is less than one. Alternatively, if
$\sum_{P\in\mathcal P}\exp(-W(J(P)))<1$, all can be hit.
One may use all matchable $k$-sets, or an a priori family
containing a matched $k$-set of every possible excess. For
example take the union over all clear selections of deficit
at most $y$ avoiding $Y$ and all projected matches of size $k$
in those selections. The family is fixed before sampling.
One can also use $T\cap V$ itself for each such possible old
part, deduplicating identical traces. With all matchable
sets in (2), the bound applies to **every** matched $k$-set
of the same excess. One can equally apply the union bound to
distinct sets of indices $J(P)$, giving equal weight to each
distinct set. In that version the logarithm below counts
different edge requirements even if many choices realize each.

For a simple lower bound suppose $u_i\le1/2$ and
$$
         \sum_{A\ni i}\ \prod_{j\in A-\{i\}}u_j\le 1/4
                       \quad\text{for each }i .                  \tag{3}
$$
Then $W(J)\ge\frac12\sum_{i\in J}u_i$, by
$-\log(1-z)\le2z$ for $0\le z\le1/2$ on the conflicts.
No hypothesis (3) is needed in the exact price.

## 3. Almost complete support in one selection

Assume $|H|=L(c)-p$ and $n\ge k$ (otherwise §1 already gains).
Take all individually legal pairs on $V$ as singleton bundles.
Let $\Delta$ be the maximum degree of $(H-Y)[V]$.
A given pair occurs in at most $2\Delta$ two-bundle conflicts:
one of its ends must be adjacent to the third vertex by an old
edge. It occurs in at most $n$ three-bundle conflicts. Thus
$u=1/(16(\sqrt n+\Delta))$ satisfies (3).

Let $\mathcal P$ be the family of all matchable $k$-sets and
$N=|\mathcal P|$. It is nonempty by §1. Use (2) uniformly and
take an actual excess. In **every** projected match of size
$k$ in that old part, the matched points have at most
$$
                    32(\sqrt n+\Delta)\log N                    \tag{4}
$$
pairs without a common neighbour in $H-Y$. Indeed old edges
on these points still have a tip. All remaining unsupported
pairs are individually legal and each gives a distinct index
in $J(P)$. In particular the upper bound is at most
$32(\sqrt n+\Delta)k\log(en/k)$.

For $k=\Omega(t)$ this forces $(1-o(1))\binom k2$ supported
pairs whenever $(\sqrt n+\Delta)\log(en/k)=o(t)$, for instance
for independent $V$ of size $o(t^2/\log^2 t)$. The result
applies afresh after any deletion satisfying the hypotheses.
It does not give different tips for different pairs.

**Disjoint lists.** Suppose $V$ is independent and the surviving
lists $N_H(x)\cap V$ are disjoint. Ignore unlisted points.
Bundle all available pairs by the unordered pair of their
owners. A triangle needs three distinct lists, so each
bundle alone is legal, there are no two-bundle conflicts
and each bundle occurs in at most $t$ minimal conflicts.
Use $u=1/(2\sqrt t)$. Inside a matched set each pair
uses a different pair of owners, so (4) improves to
$$
                         4\sqrt t\log N .                         \tag{5}
$$
For lists of size at most $m$, $N\le\binom tk m^k$.
Thus for $k=\Omega(t)$ and $\log m=o(\sqrt t)$ the same
near-completeness follows with no polynomial list-size bound.

Conversely if every possible match has more unsupported
pairs than the applicable bound, the same sampling proof
constructs the gain in §1. When testing this converse
before a wiring exists, restrict $\mathcal P$ to matchable
sets containing no old edge bare in $H-Y$, so all their
unsupported pairs really are available. No possible excess
loses its matched sets by this restriction.

## 4. Exact realization of the candidate choices

Take $t\ge1$ owners with disjoint finite nonempty lists of
candidates. Let $A$ be **any** graph of allowable pairs
between lists. We realize it as follows, adapting
[MatchedWiring §4](MatchedWiring.md). Use all candidates as
$B$, with no internal edges. Each owner sees just its list.
For each pair from different lists outside $A$, put a private
common tip on the pair with a private leaf at that tip.
Give each candidate its own contact with a personal leaf.
Set $p=t$. Join a new vertex to one candidate and to $p+1$
fresh leaves. Take $D$ to consist of
the contacts and $p$ of the fresh leaves (called additional
leaves). The one remaining leaf is treated like the private
leaf of a tip. This new vertex witnesses no pair of candidates.

On each list separately put binary-tree switches as in
MatchedWiring: take a full binary tree on the candidates,
put a separate edge at each internal node, and join its ends
to the candidates in the respective children. No other
tree edges are used. This host is triangle-free. Precisely
the pairs in $A$ are individually available in $B$, since
pairs in one list have the owner tip and only the prescribed
pair tips see more than one list.

Let $b=|B|$, and let $f$ count the pair tips plus the one
new vertex carrying the additional leaves. The clear rank is
$2b+f$. Each list of size $m$ with its owner and switches
contributes at most $m$: with $j>0$ selected candidates
the owner is lost and $j-1$ switches lose both options, one
for each branching node of the subtree to the chosen leaves.
With no candidate use the owner and one end per switch.
The personal leaves contribute $b$ and the tip pairs $f$.
With $D$ allowed the contact-leaf pairs still give at most
$b$ and the extra leaves give at most $p$, so the cap is
$c=2b+f+p$. Both bounds are attained. In particular choose
one arbitrary candidate on each of any desired subcollection
of lists and the owners on the remaining lists, compatible
switch ends, all personal leaves and all $f$ tip leaves,
adding the extra leaves only for the full cap.

Use one packet $\{x\}$ per owner and fill with full rows.
A wiring with no new triangle on $B$ and no deletions is
precisely a triangle-free subgraph $Q\subseteq A$. Define
$\lambda(Q)$ as the largest number of different lists
represented by a $Q$-independent set. Then the **exact**
number of sites possible with these packets and full rows is
$$
                              p+t-\lambda(Q).                    \tag{6}
$$
Sufficiency follows from MatchedWiring since a matching uses
distinct lists. For necessity choose a maximum partial
transversal and the clear optimum just described. It can
use every full site and the packets of all represented owners,
missing only $t-\lambda(Q)$ sites. This proves (6) even though
the maximizing partial transversal may change with the wiring.
The construction concerns a prescribed opening below extremal
order, not the order needed to realize arbitrary choices in a
first failure.

## 5. Two classes of tests that can both miss the gain

Fix any integer $r\ge2$. Take a finite triangle-free graph $K$
of chromatic number $r+1$, minimal under edge removal. For
completeness such graphs exist by the elementary doubling
construction. Starting at an edge, retain a graph of chromatic
number $s$, add independent copies of its vertices seeing
the respective old open neighbourhoods and one apex seeing
all copies. This is triangle-free and $(s+1)$-colourable.
In an $s$-colouring every old vertex of the apex colour could
be recoloured with its copy's colour, eliminating that colour
on the old graph, impossible. At the desired chromatic number
remove redundant edges. Every single edge deletion now allows
an $r$-colouring, necessarily giving its ends the same colour.

Build the following lists and allowable graph $A$ for one block.

* A pivot list has choices $0,1$. Two auxiliary lists have
  choices $a_0,a_1$ and $b_0,b_1$. Use allowable edges
  $0a_0,0b_0,a_1b_1$.
* Each $v\in V(K)$ has an escape choice $e_v$ and choices
  $(v,i)$ for $1\le i\le r$. Use edges $1e_v$ and, for
  every $vw\in E(K)$, all $(v,i)(w,i)$.
* There are no further allowable edges.

This $A$ is triangle-free. With all allowable edges installed
there is no independent full transversal. Pivot $0$ forces
both subscript-one auxiliary choices, which conflict. Pivot
$1$ excludes all escapes and would require an $r$-colouring
of $K$. Omitting just the pivot permits a transversal of
the remaining lists, so exactly one is lost.

In contrast, suppose the graph of list pairs used by a wiring
is triangle-free. At least one of the three edges on the
pivot and auxiliary lists is missing. Take pivot $0$, all
escapes, and use the missing edge to satisfy the auxiliaries:
if $0a_0$ is missing use $a_0,b_1$, symmetrically for $0b_0$,
and if $a_1b_1$ is missing use both subscript-one choices.
This gives a full transversal.

Independently, suppose the candidate wiring has chromatic
number at most $r$. In some colour layer $i$ it omits an
edge corresponding to $vw\in E(K)$, since no entire layer
$K$ fits. Colour $K-vw$ with $r$ colours, permuting them
so $v,w$ both have colour $i$. Use the indicated choices,
pivot $1$ and both subscript-zero auxiliary choices. The
only potential same-colour conflict is precisely the omitted
edge. Again there is a full transversal.

Take $h$ disjoint blocks of allowable edges, realizing all
other cross-list pairs by tips as in §4. The physical host is
connected for $h\ge2$. Either restricted test gives zero gain
by (6). The full triangle-free wiring gains $h$ points at
unchanged cap. This includes all bipartite candidate cuts and
all triangle-free owner templates, tested separately. One
may let both $r$ and $h$ grow. The separation does not require
the estimates of §3 to succeed on the same example.

The remaining gap is structural. A single near-complete
common-tip pattern can survive the sampling test, and no
argument here excludes its realization at full order. Nor
does the construction guarantee a suitable opening in every
first failure.

[Checks](conditional_wiring.py) verify the conditional
probabilities, physical realization and the two restrictions
on small controls.
