# Prescribing owners in a matched maximum

[MatchedMaxima](MatchedMaxima.md) pays for many missing groups
without choosing which. Here the template is chosen **after**
inspecting the maxima passing the row. A conditional Ramsey
bound forces prescribed omissions and simultaneous positive
requirements in one maximum. The hypothesis concerns only
maxima avoiding a specified set of owners.

The result also gives an order gain if that joint witness
is impossible. Section 5 shows a limitation. Even for a
projection consisting of disjoint edges, every template can
fail until arbitrarily many matching choices change together.
We compute the exact number on one family.

## 1. Which maxima must the template hit?

Use the disjoint links of [MatchedMaxima §1](MatchedMaxima.md).
An independent pool consists of twin groups $A_i$ of weights
$w_i$ with disjoint neighbourhoods $L_i$ in a four-clique-free
graph $G$ of safe cap $c$. Safety excludes bare edges and
triangles. On the links use any allowed projection $F$ of the
forbidden cliques and isolation constraints, and take any
maximum independent set $J$ of $F$. The optional anticomplete
safe extension $Z$ there is allowed. A passing maximum is an
original safe $c$-set missing all isolates and containing no
edge of the row $J\cup Z$. Its trace is the set of indices
represented in it. It contains those groups in full. Let
$\mathcal H$ be the distinct traces, including the empty
trace if it occurs.

For any triangle-free graph $Q$ on the indices add all contacts
between groups along its edges and one new vertex on the row.
The new group edges are bare and the row supplies no tip to
an old bare edge. As proved in MatchedMaxima this gains one
vertex at unchanged cap **exactly when** every trace contains
an edge of $Q$. An excess corresponds precisely to a passing
maximum with independent trace. This test involves no
near-maxima. Write $L(c)$ for the largest order at this cap.
At order $L(c)$ every choice of $Q$ has a surviving trace.

## 2. A rooted Ramsey test

Partition the indices into $D,B$ with $D$ nonempty. The
indices of $D$ are the ones we wish to represent. Choose
$s\ge1$ and set
$$
 m=M(s),\qquad \delta=M(s)-M(s-1)-1,
$$
where $M(s)$ is the largest triangle-free order at independence
cap $s$, with $M(0)=0$. Suppose

* $|B|\le m-1$,
* every trace disjoint from $D$ has size strictly above $s$.

Fix **any** $U\subseteq B$ with $|U|\le\delta$. At maximum
order some passing maximum with trace $I$ satisfies
$$
 I\cap D\ne\varnothing,\qquad I\cap U=\varnothing,\qquad
                      |I\cap B|\le s-1 .                          \tag{1}
$$
If the witness is impossible the following construction gains
one vertex. In particular one can test the second hypothesis
again with a different $D$ for each row.

**Proof.** In a triangle-free extremizer of order $m$ choose a
root $v$. Its non-neighbours other than itself have independence
number at most $s-1$, hence order at most $M(s-1)$. So the
root has at least $\delta$ neighbours. Inject $B$ off the
root, putting $U$ among those neighbours. Map every index of
$D$ to the root. Pull back adjacency to get $Q$. It is
triangle-free. An independent trace missing the root would
contradict the second hypothesis. A trace using it misses $U$
and its remaining images together with $v$ are independent,
proving (1). One may use the actual root degree in place of
$\delta$, or any triangle-free graph on $B$ hitting the traces
disjoint from $D$ with an independent neighbourhood for the
new root. In the latter version replace $s-1$ by the
independence number outside that neighbourhood.

In particular if every trace has size at least $h>s$, then
$$
                         |I\cap D|\ge h-s+1.                        \tag{2}
$$
This applies for arbitrary $|D|$, with arbitrary simultaneous
$U$ in the stated range. For example, with $m+1$ indices
and minimum trace size $s+1$, **every pair** belongs to a
passing maximum avoiding any prescribed $\delta$ other indices.
This does not follow just from finding one small trace.
There is no restriction on the graph cap $c$ in this example.

More generally prescribe disjoint nonempty blocks $D_j$ and
put all remaining indices in singleton blocks. Assign distinct
vertices of a triangle-free independence-$s$ graph to the
blocks. For the surviving $I$ put $r_j=|I\cap D_j|$. Then
$$
          \sum_j (r_j-1)_+\ge |I|-s
$$
and all used blocks have pairwise nonadjacent images. This
follows by subtracting the number of images from the trace
size. It allows several requirements to be imposed together.

## 3. Paying for these same omissions

Choose a surviving maximum $T$ maximizing $|I|$ for the
template of §2. For any index set $H$ write $w(H)=\sum_{i\in H}w_i$
and let $d(H)$ be $c$ minus the largest safe size through
all groups of $H$ in $G$. For each missing $i$ take an
inclusion-minimal transversal $C_i$ of its actual blockers
within $(T\cap L_i)-J$. These are bare neighbour singletons
and selected edges of its link. The row ensures the indicated
domain hits them. For **every** $K$ disjoint from $I$,
$$
       \sum_{i\in K}|C_i|\ge w(K)+d(I\cup K).                      \tag{3}
$$
Indeed dropping those points permits inserting all of $K$
while keeping $I$. The same inequality holds with actual
minimum transversal numbers allowing the full selected links.
Each missing index undominated by $I$ in $Q$ costs at least
$w_i+1$ by the extremal choice, since a tight swap would
increase $|I|$ while preserving compatibility.

One maximum matching of $F$ saturates all $C_i$ simultaneously
by [MatchedMaxima §2](MatchedMaxima.md). Thus the prescribed
$U$ in (1) pays (3) by distinct matched points, each with
a private blocker. One edge may carry two points only when
marked. In particular for any $K\subseteq U$ we must have
$$
 \sum_{i\in K}|L_i-J|\ge
 w(K)+\min_{i\in D}d(K\cup\{i\}).
$$
The stronger version takes the minimum over subsets of $D$
of size $h-s+1$ under (2), by monotonicity of $d$. These
screens use the same original graph. The choices of $T$
for different templates need not agree.

## 4. Separate neighbourhoods and a funded test

Here is a second use of the conditional hypothesis. Keep $D$
independent in the template. On $B$ take **any** triangle-free
graph $F_0$ hitting every trace disjoint from $D$. For example,
when these traces have size above $s$ one can now take up to
$M(s)$ indices in $B$. Let $\mathcal R$ consist of the traces
$I$ with $I\cap B$ independent in $F_0$.

There is a gain on this row extending $F_0$ with $D$ independent
if and only if one can assign each $I\in\mathcal R$ to some
$i\in I\cap D$ and choose a representative in $I\cap B$ so
that the representatives assigned to each $i$ form an independent
set of $F_0$. Repetitions are free. Indeed the only remaining
edges for hitting $I$ are between these two parts. For each
$i$ the entire set of its neighbours in $B$ must be independent,
and this suffices because there are no edges in $D$. Install the
representatives as the neighbourhoods to get the gain in §1.

For a sufficient numerical test choose distributions $\mu_i$
on independent sets of $F_0$ and put
$$
 q_i(S)=\Pr_{U\sim\mu_i}(U\cap S=\varnothing).
$$
Then a gain follows from
$$
 \sum_{I\in\mathcal R}\prod_{i\in I\cap D}q_i(I\cap B)<1.         \tag{4}
$$
Sample the neighbourhoods independently across $D$ and count
the expected number of surviving distinct traces. For instance
with $F_0$ induced from a triangle-free extremizer of order
$m=M(s)$, choose each neighbourhood as the neighbours in $B$
of a uniform vertex of the whole extremizer. For nonempty $S$
the miss probability is exactly one minus the relative size
of its open neighbourhood union in that extremizer, at most
$1-\delta/m$. If every residual trace meets $B$ and uses at
least $r$ points of $D$, then maximum order requires
$|\mathcal R|(1-\delta/m)^r\ge1$. The exact test (4) can
use very different distributions per owner.

As a separate deterministic option take a common neighbourhood
of up to $s$ prescribed indices of $B$ by mapping them into
a maximum independent set of the extremizer. It has size $s$
by maximal order. This permits $|B|\le M(s)$ and guarantees
$|I\cap B|\le s$ instead of $s-1$ in (1).

Separate choices can be necessary. Take any triangle-free
graph $F_0$ with an edge and no isolates, with one private
index $i_x\in D$ per vertex $x\in B$. Use as traces all its
edges and all $\{i_x,x\}$. Any successful template must contain
all those edges. A shared neighbourhood would have to contain
all of $B$, creating a triangle. Private neighbourhoods
$\{x\}$ succeed at once. The next construction realizes these
as actual maxima on one fixed row, with no assumptions about
which representative choices are jointly attainable.

## 5. How much must the row change?

Here is a realization of **arbitrary nonempty families**
$\mathcal E$ of subsets of $p\ge2$ indices. They need not
be uniform. Fix an integer $t\ge1$. We build a triangle-free
graph with singleton owners $a_i$ and disjoint links whose
projection is a perfect matching. For each $i$ make $t$
options, each consisting of two points $x$ adjacent to
$a_i$. Give every $x$ its own mate $y$, adjacent to $x$
and to $a_{i+1}$ (cyclic indices). Add two private leaves to
each $y$. Thus no maximum uses $y$ since its two leaves
could replace it. The only edges among the links are the
matched pairs $xy$, all bare. Start with $J$ all $y$.

Add one filler $f_i$ per index. For every $E\in\mathcal E$
and every choice of one option at each $i\notin E$ make a
selector index $j$. Its allowed points are the $f_i$ with
$i\in E$ and both points of each chosen option. Write $n$
for the number of selector indices. Use width $q>2pt+2p$.
At each index make three independent groups $U_j,V_j,P_j$
of size $q$. Match $U_j$ to $V_j$, join $P_j$ completely
to $V_j$ and all $U_k$ with $k\ne j$, and join $P_j$ to all
**disallowed** fillers and $x$ points. There are no further
edges. The controlled points are independent, so this is
triangle-free.

The selector part pays at most $nq$ unless exactly one
selector group is used. With none use the matching bound.
With two or more, all $U$ are absent and one $V$ group is
lost per active selector. A single active group pays at
most $nq+q$, attained by taking that group, the corresponding
$U$ and all other $V$ groups. Since the owners, fillers and
$x$ points together number less than $q$, every maximum uses
one active selector group. Given it, each index in $E$
contributes the owner and filler, and every other index
contributes its two allowed points instead of its owner.
These choices are forced at equality. Thus the cap is
$$
                   4pt+nq+q+2p,
$$
and the passing traces on $J$ are exactly $\mathcal E$.

Every maximum independent row of this projection takes one
end per matched pair. Call choosing $x$ instead of $y$ a flip.
With $Z$ empty, let $D$ consist of the indices for which
every option has a flipped point. A trace $E$ still has a
passing realization exactly when $D\subseteq E$. In fact
for each missing owner one may independently choose any
untouched option. Consequently the minimum number of flips
needed for some template to succeed is exactly
$$
 t\min\{|D|:\text{some triangle-free graph hits all }
                         E\in\mathcal E\text{ containing }D\}.     \tag{5}
$
The minimum is over index sets, and hitting means containing
a graph edge. Each activated index costs at least $t$ flips,
attained by flipping once in each option.

Take $s\ge1$, $p=M(s)+1$ and all $(s+1)$-subsets. No
triangle-free template hits all of them by definition of
$M(s)$. After activating one index the star centred there
hits every survivor. Thus exactly $t$ flips are necessary
and sufficient, with no restriction on simultaneous template
changes. Taking also every singleton and the empty set in
the family raises the exact cost to $2t$, by forcing two
indices and using their edge.

These controls are below maximum order. Adding a single site
seeing all selector vertices in the $P_j$ groups gains order
since that independent row hits every maximum. Formula (5)
concerns changes among maximum projection rows with no extra
list. It does not price unrestricted repairs.

[Checks](rooted_templates.py) verify the template conclusions
and the physical realization. The unresolved case is a
first failure supplying the required conditional maxima
across all row choices, possibly with very small traces.
