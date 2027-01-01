# Shared decision trees cannot all break even at Ramsey order

The tree in [SupportScales, §5](SupportScales.md) charges exactly
$s-1$ supports for $s$ users of one payment. This equality **does
not survive** a positive density of such trees in one graph at Ramsey
order. We allow arbitrary reuse of the labels between trees, including
putting a common label below conflicting earlier decisions. No
randomness of the input trees is assumed.

The mechanism is a common random orientation of the nominations.
A query already made by another tree can pay for a split in both
trees. A difficulty is that the two paths reaching a label can
depend on the same earlier decisions. Sections 2 and 3 give a
distribution-free lower bound for the number of shared queries.

## 1. The payment theorem

Keep [SupportScales (1)](SupportScales.md). In a four-clique-free graph
of safe rank $C$, fix a maximum $R$ and a disjoint safe $T$ of
deficit $d$. Safety excludes bare edges and triangles. Write $p(Y)$
for the minimum omissions from $R$ to admit $Y\subseteq T$, and
$H_T=\max_Y(p(Y)-|Y|-d)$. With the cleaning $Z$ and valid local
choices of [SharedCompletion](SharedCompletion.md), put
$$
             D=H_T+2d+|Z|\le 5H_T+6d .
$$
For any independent set of users we can count one point per distinct
payment and one per distinct support clearing the disagreements of
their ordinary omissions with one another's records. The number of
users minus that cost is at most $D$. This is a single completion
back into $R$, with all witnesses frozen in the original graph.

Consider any collection of full binary trees with distinct users as
leaves, disjoint across trees. Each tree consists of independent
users in the original graph, with at most one common payment point
covering all their initial payments. Internal nodes query labels
from one alphabet of size $L\le K C$ for a fixed $K$. Each label
occurs **at most once per tree**. A leaf requests bit zero or one
at each label on its path according to the branch taken. Assume

* for any set of users, all their disagreements can be cleared
  at cost at most the number of labels requested in both directions,
  in addition to the initial payments,
* users requesting the **same** bit of the same label are nonadjacent.

For example the labels can be the nominated pairs of the tree
construction, where each user sees the requested endpoint by a
bare edge. Sharing such a neighbour precludes adjacency. The first
condition requires accounting also for any records outside the trees.
It holds for common nominations when all ordinary disagreements occur
across opposite requests on the named edges.

Write $l=\log_2 C$. For tree $i$ let $m_i=2^{h_i}$ where $h_i$ is
its minimum leaf depth. Suppose every leaf has depth at most $Kl$,
$h_i\ge \epsilon l$ for fixed $\epsilon>0$, and
$$
                    \sum_i m_i\ge \epsilon C^2/l .                 \tag{1}
$$
Then for sufficiently large $C$,
$$
                  \boxed{5H_T+6d\ge D=\Omega(C/l^2).}             \tag{2}
$$
In particular take a positive density of users at $n>M(C)$,
where $M$ is triangle-free Ramsey order, in complete balanced trees
with $O(C)$ trees. Discard trees of fewer than $\sqrt C$ users.
This loses $O(C^{3/2})=o(n)$ by [Ramsey growth](RankLoss.md).
Each tree has at most $C$ users by independence, so all the depth
and mass requirements follow. The statement also works with a
bounded difference between maximum and minimum depths per tree.

## 2. Independent paths in a block

Consider $t$ full trees down to depth $w$ with labels as above.
Stop just after $w$ queries. Suppose $tw^2\ge64L$. Independently
draw a fair path in each tree. Join two trees if the paths share a
label. The expected maximum matching size is at least $t/896$.

**A second moment for two paths.** For any subset of common labels
let $B$ count its hits on both paths. We claim
$$
                        \mathbb E B^2\le7\mathbb E B .            \tag{3}
$$
Two jointly hit labels must be comparable in each tree. For labels
in the same order, condition on hitting the earlier label in both.
The expected number of common strict descendants hit is at most
one. Indeed the two lists of descendant probabilities have squared
sums at most $\sum_{j\ge1}2^j 2^{-2j}=1$, so use Cauchy. For reversed
order charge the pair to the label from which the downward distance
to the other is at least the upward distance in the other tree.
Break ties arbitrarily. Given a hit of the charged label, an ancestor
at distance $j$ in the upward tree is unique, and its probability
in the downward tree is at most $2^{-j}$. Here either tree may
be the upward one. Thus the two directions contribute
at most two together. This bounds the expected unordered pairs by
$3\mathbb E B$ and proves (3).

**Keeping a matching.** Give each path option its probability as
capacity. Between intersecting options of distinct trees assign
nonnegative masses greedily up to the product of the two option
probabilities, respecting both endpoint capacities. Let $A$ be the
total edge mass of any maximal assignment. If $A<t/4$ the unsaturated
options have total probability mass at least $t/2$. All edges between
them are filled to their product limit.

In each tree keep a label if at least a quarter of its visiting
probability is on unsaturated paths. Write $a_{if}$ for the mass
of unsaturated paths visiting kept label $f$ in tree $i$, zero
otherwise. We have
$$
  \sum_{if}a_{if}\ge tw/4,\qquad
  \sum_{if}a_{if}^2\le 2t .
$$
Indeed discarding labels costs at most $tw/4$ and the full squared
visit mass per tree is at most $\sum_{j\ge0}2^{-j}=2$.
For each pair of trees use (3) on labels kept in both. Put
$M_{ij}=\sum_f a_{if}a_{jf}$. Then $\mathbb E B\le16M_{ij}$
and the expectation of $B$ restricted to both paths unsaturated
is $M_{ij}$. Cauchy gives probability at least $M_{ij}/112$ that
both paths are unsaturated and intersect (trivial for zero mass).
Thus
$$
 A\ge\frac1{112}\sum_{i<j}M_{ij}
   \ge\frac1{112}\left(\frac{t^2w^2}{32L}-t\right)\ge t/112 .
$$
This also holds in the case $A\ge t/4$.

Given the independent paths, mark each available edge independently
with probability its mass divided by four times its product limit.
Conditional on one marked pair and its two options, the expected
number of other marks touching either endpoint is at most $1/2$
by the capacities and independence of the other trees. Isolated
marks therefore give expected matching size at least $A/8$.
This step prevents a large pair count concentrated at a few trees
from acting as a matching.

## 3. One orientation for every tree

Now give each label just **one** fair independent bit shared by
all trees. With $t$ trees and a common initial depth $h$, put
$w=\lceil8\sqrt{L/t}\rceil$. Expose the paths in consecutive
blocks of $w$ queries per tree, in a fixed order within blocks.
Call a query repeated when that label has already been exposed,
including in earlier blocks. In each complete block, conditionally
on all past exposure, the expected number of repeats is at least
$t/896$.

Indeed at the start of the block take fresh independent private
bit strings for the trees. On a first query of a label use the next
private bit at that position as its common answer. On a repeat use
the stored answer. This gives exactly the common orientation law.
For comparison let every tree run on its private string throughout
this block from the same starting node. Any tree making no actual
repeat in the block follows that private path. Two such trees cannot
have intersecting private paths. Thus trees making repeats cover
the independent intersection graph. Apply section 2. Already revealed
bits in the new subtrees cause no problem since consulting one
counts immediately as a repeat.

Consequently the expected repeat count is at least
$t\lfloor h/w\rfloor/896$. After the exposure, at every label pair
off the trees actually querying it, in any order. These pairs of
queries number at least half the repeats since
$\lfloor a/2\rfloor\ge(a-1)/2$ for a positive load $a$.
A tree can participate at many different labels at this stage.

## 4. Turning paired queries into simultaneous savings

Retain tree $i$ independently with probability $m_i/C$, legitimate
since it has at least $m_i$ independent users. The expected count
is at least $\epsilon C/l$ by (1), and its variance is at most
its mean. With probability tending to one there are $t=\Omega(C/l)$
retained trees. Use section 3 at $h=\lfloor\epsilon l\rfloor$.
Here $w=O(\sqrt l)$, giving $\Omega(C/\sqrt l)$ expected paired
queries unconditionally. Extend the shared orientation to all labels.

Independently activate each label with probability $p=1/l$. For a
paired query at $f$, take in each of its two trees the ordinary
orientation leaf and the leaf reached by reversing **only** $f$.
Keep this quartet as a candidate when $f$ is active and no other
label on any of its four paths is active. Conditional on the trees
and orientation this has probability at least
$p(1-p)^{4Kl}=\Omega(1/l)$. We obtain $\Omega(C/l^{3/2})$ expected
candidates.

No tree occurs twice among candidates. Its ordinary path would
have to contain two different active labels, or it would have been
paired twice at the same label. Within any collection of candidates
the only possible opposite requests are at their own active labels.
Hence each quartet of four users costs at most two initial payments
and one additional support, even taking all disagreements together.

**Original edges.** For an upper bound allow every retained leaf
whose requests agree with the orientation except possibly at active
labels. Each candidate user qualifies. An original edge $xy$ runs
between distinct trees $i,j$. If their leaf paths share $s$ labels
then all $s$ bits are opposite by hypothesis. With depths $a,b$,
the probability both qualify is
$$
      \frac{m_i m_j}{C^2}\,p^s
                \left(\frac{1+p}{2}\right)^{a+b-2s}
           \le \frac{e^{2K}}{C^2}(4p)^s .                       \tag{4}
$$
This uses $a\ge h_i,b\ge h_j$. There are $O(C^3/l)$ original
edges on the users. For completeness the count follows even
without a global order estimate: there are at most $2LC$ leaf
incidences with labels since each bit class is independent of
size at most $C$, and every leaf uses at least $\epsilon l$
labels. Now use the degree bound $C$ from neighbourhood safety.

Thus $O(C/l)$ edges are expected among candidate users. Internal
edges of a quartet necessarily share its active label, so only
$O(C/l^2)$ are expected internally. Discard quartets containing
such edges. This loses $o(C/l^{3/2})$ in expectation.

Make a graph on the remaining $V$ quartets by original adjacency,
with $E$ edges. Its independence number is at least $V^2/(V+2E)$
by random ordering, taken as zero for an empty graph. By Cauchy
the expectation is at least
$$
          \frac{(\mathbb E V)^2}{\mathbb E V+2\mathbb E E}
                        =\Omega(C/l^2),
$$
using monotonicity in the numerator variable $\mathbb E V$.
Take such a collection in one outcome. The users are independent
together, and each quartet saves at least one in the common
completion. This proves (2).

### How much non-bare overlap is allowed?

The same proof works if same-bit adjacency is allowed but controlled.
For an original edge write $u$ for the number of shared equal bits
and $s$ for the number of shared opposite bits. In (4) replace
$(4p)^s$ by $2^u(4p)^s$, since a common equal request needs only
one success. It suffices that
$$
 \sum_{xy}2^u(4/l)^s=O(C^3/l),\qquad
 \sum_{xy:s>0}2^u(4/l)^s+\frac2l\sum_{xy:s=0}u2^u
                       =o(C^3/l^{3/2}).
$$
Here each tree must still consist of independent users. If $s=0$
an internal edge requires at least one of the $u$ equal labels
to be active. Conditional on both leaves qualifying, each such
label is active with probability $2p/(1+p)$, giving the extra term.

### Bounded reuse inside a tree

Conclusion (2) also holds if any label occurs at most a fixed
$B_0$ times per tree and never twice on a path. In section 2 the
squared sum of label visit probabilities is now at most $2B_0$,
by Cauchy within each label. In (3) condition on the actual two
visited occurrences of the charged label. The common descendants
cost at most $B_0$ by the same squared sum argument on strict
descendants. In the reversed case the ancestor has at most $B_0$
possible downward partners at distance at least $j$, each costing
at most $2^{-j}$. Thus replace seven by $1+6B_0$. With
$tw^2\ge64B_0 L$ the matching estimate is still $\Omega_{B_0}(t)$.
Section 3 uses the correspondingly enlarged block length. A repeated
query on the common run still comes from a different tree, and a
flipped path cannot query its split again. All order estimates
therefore persist.

## 5. A direct cap contradiction for free choices

There is also an application without the payment machinery. Suppose
outside the users we have $C-e$ disjoint pairs such that every
choice of one vertex per pair is originally safe. Take any sublist
as the labels, with bits denoting which endpoint to **avoid**.
Keep the tree size and independence conditions of section 1, but
replace its first bullet and the initial payments by this rule.

* For each tree reserve at most one exceptional pair. Every original
  forbidden clique contained in one user and the union of the pairs,
  and containing that user, meets either its tree's exceptional pair
  or an endpoint the user requests to avoid.

Then $e=\Omega(C/l^2)$. Indeed the proof through the independent
quartets uses only the path, size and adjacency assumptions. With
$q$ retained quartets, omit the exceptional pairs of their trees
and the labels requested in both directions. This costs at most
$3q$ pairs. Choose one vertex from every other pair respecting all
requests. The result is safe together with the $4q$ users, since
any new forbidden clique must meet exactly one user. Hence
$C\ge C-e+q$. This rules out the proposed structure outright
when $e=o(C/l^2)$, using the original cap alone. A free family
of this size is an additional hypothesis.

## 6. Scope

This excludes a dense assembly of the earlier break-even trees
with small $H_T+d$, even when the label reuse and the original
edges are adversarial under the stated hypotheses. More generally
the proof needs only the stated common payment rule and path
representation. The disjoint query matching is over occurrences,
and all later tests use one common orientation.

We do not know that an arbitrary resistant nomination system admits
these trees. For example the two branches can have unbounded reuse of later labels
within one tree, and a user may pay several unrelated points. Also
the gain here is comparative. It does not assert that the supports
can be deleted from the graph while preserving the intrinsic cap.
Outside the free-choice case a further conversion such as [DeficitRoutes](DeficitRoutes.md) would
need its own hypotheses checked.

[Checks](shared_queries.py) test the moments, coupling, activation
and the common payment accounting.
