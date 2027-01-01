# Many rows from the same pair of neighbourhoods

We give a choice between an actual order gain and a family of
maxima supported on almost every orientation of the surviving
contacts. Unlike [ExteriorGuards](ExteriorGuards.md) this uses no
uniqueness of the short path. The construction starts with
[IntersectionRows](IntersectionRows.md), keeps more live edges,
and tests single rows by actual maxima. Conditional sampling
is important. We only need good intersections on lists of two
or more rows.

For example suppose two unmarked vertices at distance three have
a matching of $m$ crossing edges as their entire crossing graph.
Let $h$ be the deficit through both at maximum order. For fixed
$0<\varepsilon<1$ and large $h$, if $m\le(3-\varepsilon)h$,
the following holds. Leave any $\ell=\min(m,\lfloor
(2-\varepsilon/3)h\rfloor)$ crossing edges and delete one
arbitrary endpoint of each other edge. Veto any further
$\lfloor\varepsilon h/4\rfloor$ vertices outside both closed
neighbourhoods (or fewer). For all but an exponentially small
fraction of the $2^\ell$ choices of one end per live edge,
there is an original maximum which

* avoids both pivots and every deletion and veto,
* meets their neighbourhoods only in the chosen ends,
* takes at least $h+2$ of those ends.

Moreover **each** middle vertex of a crossing path needs
at least $\min(h,3h-m)-o(h)$ two-edge paths to other
pivot neighbours, with distinct intermediates outside the
closed neighbourhoods and distinct destinations (§4).
All the choices concern the same graph. Maxima may differ.
The proof gives a finite test and a version with marked pivots
and repeated contacts.

## 1. The installation and its price

Use a four-clique-free graph $G$ of safe rank at most $c$,
where safety excludes triangles and edges in no triangle.
Write $k=L(c)-|G|$ with $L(c)$ the maximum order. This is
zero at maximum order and uses $L(c)=M(c)$ below the least
failing cap. Fix nonadjacent pivots $o,x$ and delete $D$ off
them containing every common neighbour. Include any other
vetoes in $D$. Write $U=N_G(o)-D$, $V=N_G(x)-D$. Suppose
every originally safe set through both avoiding $D$ has size
at most $c-h$.

Allow a fixed omission $O\subseteq U\cup V$ of size $b$.
Omitted points survive in the graph. Write $H=h-b$. In the
two remaining shores choose disjoint blocks $(A_i,B_i)$ with
$A_i\subseteq U-O$ and $B_i\subseteq V-O$ such that

1. every remaining crossing edge belongs to some $A_i\times B_i$,
2. no edge on either shore joins listed points in different blocks.

Unlisted points are allowed. For example use components on
crossing endpoints, including the within-shore edges on those
endpoints. For unmarked pivots these are simply the nontrivial
components of the crossing graph.

Each word $w$ omits $O$ and one entire side per block. Let
$C(w)$ denote just the variable omissions. The row consists
of all surviving neighbours outside the omissions. Join $ox$
and add one independent site per word, adjacent to its row.
The pivot edge is bare. Each row has anticomplete shores, each
contained in one triangle-free neighbourhood. All internal edges
already have a pivot tip, so no four-clique appears and no
originally bare edge gains a tip. Old parts of safe selections
are safe in $G$.

Call a word balanced if it omits at most $H$ variable points
on each shore. A witness for it is a safe $c$-set in $G$
missing $D,o,x$ that avoids every row isolate and contains no
edge of the row. A balanced word without a witness is useful.

Take $s=k+|D|+1$. If we can choose $s$ useful words satisfying
for each sublist $I$ of size $r\ge2$
$$
                 \left|\bigcap_{w\in I} C(w)\right|
                         \le H+1-r,                               \tag{1}
$$
the installed graph has rank at most $c$ and order $L(c)+1$.
The same rank proof works for any number of sites, giving net
order gain $s-|D|$ when $s$ denotes the number actually used.

**Proof.** For a selected sublist, restore the missing pivots
in the old part. At least one is missing. Drop selected points
of $O$ and the common variable omissions on the missing shores.
A selected originally bare neighbour must be omitted throughout,
since whenever retained it is isolated in the row. A selected
link edge must meet each omission. If it misses $O$, either just
one endpoint is listed or both are in the same block on the
same shore, so a common omitted endpoint suffices. There is no
conflict through both pivots. For $r\ge2$ the cost is at most
$h+1-r$, and the restored size is at most $c-h$. Thus the old
part has size at most $c-r$. For one site with one pivot missing
balance gives cost at most $h$, again enough. With both missing
an excess would require an old part of size $c$ witnessing that
word. This proves the claim.

## 2. Conditional sampling

Use any distribution on words. Write $p$ for the probability
of imbalance and $q_r$ for the probability that $r$ independent
draws violate (1). At order slack $k$ the probability of a
witnessed word is at least
$$
         1-p-\max_{2\le r\le s}
                 \left(s {s\choose r} q_r\right)^{1/r},           \tag{2}
$$
with empty maximum zero. Indeed if the useful mass $\delta$
exceeds this maximum, draw $s$ independent words conditioned on
usefulness. Each sublist failure has probability at most
$q_r/\delta^r$. The sum over sizes is less than one. This
contradicts §1. For one site any useful word suffices.
A witness is only necessary for a single-site excess, since
deletion can expose new bare edges.

**Adaptive exterior tests.** Before sampling, each word can
choose a further safe row in $G$ outside the original closed
neighbourhoods, missing $D$ and anticomplete to its main row.
Add it to that site's neighbours. All arguments persist, with
the witness required to pass its extra tests too. The extra
rows can overlap since the sites are independent. Thus (2)
even bounds the mass of words admitting a witness for **every**
such test, by prescribing one failing test wherever possible.
Witnesses need not coincide across different tests.

**Uniform estimate.** Choose the two sides independently and
fairly at each block. For fixed $0<\eta<1$, suppose
$$
 s\le(1-\eta)H,\qquad
 \sum_i |A_i|,\ \sum_i |B_i|\le(2-\eta)H,\qquad
 \max_i(|A_i|,|B_i|)\le B,\qquad 1\le B=o(H/\log H).
$$
Here the block size bound holds on both shores, allowing
unbounded block sizes. Then (2) is
$1-\exp(-\Omega_\eta(H/B))$ as $H$ grows.

Indeed each shore total has expectation at most $(1-\eta/2)H$.
For $r\ge2$ the common omission count is a sum of independent
block contributions in $[0,B]$ with mean at most
$(4-2\eta)H2^{-r}$. For completeness, a sum $Z$ of this kind
with mean $\mu$ satisfies
$$
 \Pr(Z\ge a)\le
 \exp(-(a\log(a/\mu)-a+\mu)/B)\qquad(a>\mu>0).
$$
Bound each exponential by its chord on $[0,B]$, multiply,
use $1+x\le e^x$ and optimize. Zero mean is trivial.
This gives $p\le2\exp(-\Omega_\eta(H/B))$. For bounded
$r\ge2$ the mean is at most $(1-\eta/2)H$ while the threshold
is $H+2-r$. For all $r$ above a sufficiently large constant
depending only on $\eta$, the threshold is at least $\eta H$
and its ratio to the mean is at least $\eta 2^r/4$.
Together these give $q_r\le\exp(-\Omega_\eta(rH/B))$.
The binomial and $s$ factors in (2) cost only $O(\log H)$
in the logarithm after taking roots.

## 3. Matching contacts and actual exterior cores

For the opening assertion take $O$ empty and singleton sides.
Then $s\le(1-5\varepsilon/12)h+2$
when $m>\ell$, and $s\le1+\varepsilon h/4$ otherwise.
Thus the uniform estimate applies, for example with
$\eta=\varepsilon/4$. A witness avoids the entire row by
unmarkedness. Dropping its selected neighbours and restoring
both pivots proves the lower bound $h+2$.

There is a further restriction on how these witnesses can be
reused. Write $W$ for everything outside the two original
closed neighbourhoods. Given a witness $T$, put $K=T\cap W$.
The set of matching indices used by $T$ is determined by $K$
alone. It consists of exactly those indices for which some
endpoint can safely join $K$ in the **original graph**.
In fact an unused such endpoint could be added to $T$, as it
has no edge to selected endpoints at other indices. This
contradicts maximality even for an endpoint deleted in the
installation. This argument only uses independence within
each pivot neighbourhood and the matching condition across.

Consequently, for the same exterior veto and $m\ge\ell\ge h+2$
there must be at least
$$
                       \frac{\binom m{h+2}}{\binom\ell{h+2}}        \tag{3}
$$
distinct cores, provided the witness probability is positive
for each live set. A core with $a\ge h+2$ used indices can
only work when all survive, a fraction
$\binom\ell a/\binom m a$ of the choices. Independently, on
each fixed live set there are at least
$(1-\exp(-\Omega_\varepsilon(h)))2^{h+2}$ distinct selected
endpoint patterns in the opening regime, since a pattern of
size $a$ fixes $a$ bits. The two counts need not multiply.

## 4. An exterior matching forced at every middle vertex

Keep the unmarked pivots and matching crossing graph. The
middle vertices themselves can be marked. Fix a crossing end
$p$ with mate $q$. Write $Q=(N(o)\cup N(x))-\{p,q\}$.
Consider the bipartite graph of all edges between
$W\cap N(p)$ and $Q$. For any vertex cover $Z$ let $a$ count
the other matching edges with at least one end in $Z$.

Fix $0<\eta<1$ and set $l=\lfloor(2-\eta)h\rfloor$.
Put $b_p=1$ if $pq$ is marked and $0$ otherwise.
At maximum order and sufficiently large $h$ one must have
$$
        1+b_p+|Z|+\max(0,m-1-a-l)+1>(1-\eta)h.                   \tag{4}
$$
Indeed delete $p$ and $Z$, also $q$ if $b_p=1$,
and break any further matching edges
needed to leave at most $l$, one endpoint apiece. This uses
exactly the displayed bill before the final $+1$ for the order
gain. If $q$ survives it is retained in every row as an
unlisted neighbour. Give the site the additional row
$$
                  (N(p)\cap W)-Z .
$$
This row is safe in $G$ because it lies in a link. It misses
all edges to the surviving $Q$ by the cover. It cannot see
a surviving $q$, since then $pq$ would be marked.

A witness cannot take $q$ since it is deleted or isolated
in the row. It misses both pivots and $p$.
All other neighbours of $p$ lie in $W$, by the matching and
the unmarked pivots. Every originally bare neighbour there
is excluded by the site, and no pair forming a triangle with
$p$ can be selected there. Hence the witness can add $p$
in $G$, impossible. Thus if (4) fails, the uniform estimate
gives an output of order $L(c)+1$ at cap $c$.

Taking $|Z|$ equal to the matching number $\mu$ by bipartite
matching-cover duality and dropping $a$ gives, in either case,
$$
      \mu\ \ge\ \min\{(1-\eta)h,(3-2\eta)h-m\}-O(1).
$$
As $\eta$ is arbitrary this gives the stated asymptotic
bound. For each fixed $p$ the paths may repeat only $p$.
No assertion of disjointness across different $p$ is needed.
This rules out a whole class of sparse exterior attachments
even if the unaugmented rows all have witnesses.

## 5. A strict gain beyond the uniform intersection count

Take two pivots connected by $m$ internally disjoint paths of
length three. Keep $h+1$ of them ordinary. Extend the middle
edge of each remaining path to a separate pentagon on fresh
points (the two middle points are part of the pentagon).
There are no other edges. For $m\ge2h+2$ the earlier uniform
intersection test with independent sites, using this fixed
deficit and only common omissions, cannot gain. Indeed with
more than $h$ deletions a gain needs at least $h+2$ sites,
while the one-missing charge allows at most $h+1$. With at
most $h$ deletions at least $h+2$ disjoint crossing edges
remain, exceeding the single-row two-missing allowance of
$h+1$ omissions. This comparison concerns that count only.

Without pivots the rank is $a=h+1+2(m-h-1)$. Either pivot
alone still allows this many interior points, and through
both one loses exactly the $h+1$ ordinary contributions.
Thus the cap is $c=a+1$, the deficit through both is $h$,
and no witness missing both exists. For every fixed
$0<\varepsilon<1$ and all sufficiently large $h$, throughout
$2h+2\le m\le(3-\varepsilon)h$ the sampling theorem constructs
a strict order gain at unchanged cap. One can delete just
$m-\ell$ endpoints on extended paths, leaving all ordinary
paths intact. This is a below-order control.

### When every balanced word actually fails without the exterior test

Use the same range of $m$, now with $n=h+2$ ordinary paths.
Add two independent groups of candidates, one candidate per
ordinary path per group. A left candidate sees just the left
middle vertex of its path among the old vertices, and a right
candidate sees the right one. On each group separately install
the binary-tree switches of [ExteriorGuards §3](ExteriorGuards.md),
using the candidates as leaves. The construction stays triangle-free.

Each group with its switches contributes $n-1$ plus one if any
candidate is available. Indeed choosing $s>0$ candidates loses
both options on exactly $s-1$ switch edges. Write
$a=n+2(m-n)+2n$, the sum of the individual interior and group
bounds. With neither pivot, a mixed choice of one middle point
per ordinary path attains $a$. With one pivot the interiors and
groups together lose at least one, since taking all $n$ ordinary
contributions on one shore blocks an entire group. With both
pivots the ordinary paths lose $n$ and both groups attain their
full values. Hence $c=a$ and the joint deficit is $h$.

Delete one endpoint on each of $m-\ell$ extended paths, retaining
all ordinary paths. This number is positive in the stated range.
Every balanced word now lifts to an actual excess with its site.
Select the omitted ordinary endpoints, necessarily mixed, both
group optima and two interior points away from the middle edge
in every pentagon. This maximum avoids the row, the deletion
and both pivots.

Fix one deleted pentagon endpoint $p$. Its one neighbour in $W$
is anticomplete to every row. Adding that point to **each**
row eliminates every single-site excess by §4. Thus the same
deletion admits a strict gain for large $h$ although **no**
balanced word before this addition could be used even once.
The old cap is still attained by a single pivot, the opposite
ordinary endpoints, the corresponding group optima and the
same pentagon choices. This control is also below failure order.

The remaining obstruction is simultaneous supply of the
witnesses, or concentration in crossing blocks too large for
the estimate. The argument does not force a useful pivot pair
in every first failure. [Checks](random_intersections.py)
test the probability formula, selected-row bound and surgery.
