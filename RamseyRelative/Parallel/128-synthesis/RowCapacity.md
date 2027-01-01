# The capacity of disjoint rows at one label

There is no need to coordinate the blocker lists of different
labels when testing rows **on the traces themselves**.
There is also no need for disjointness of all rows in a partition.
Only rows at adjacent sites have to be disjoint. This distinction
can change a bounded recovery factor to an arbitrarily large one,
even on actual openings approaching Ramsey order.

For a fixed menu the correct asymptotic multiplier for the
construction below is the fractional chromatic number of the
graph joining **disjoint** rows. The order of quantifiers matters.
We give finite bounds and do not assume uniform convergence for
growing menus. Section 4 realizes arbitrary finite triangle-free
graphs as the controlling graphs of actual exterior selections.
On these examples even allowing all other rows in the same
neighbourhood does not improve the asymptotic multiplier.

## 1. Charging only the labels that fail

Use the [PacketTraces](PacketTraces.md) hypothesis. The cleared
four-clique-free graph $H$ of order $n-k$ has independent labels
$I$ of size $l$, exterior $V$, and
$$
 |S|+(p-1)|S\cap I|\le c=C-d\quad(S\text{ safe in }H)             \tag{1}
$$
for integers $p,d\ge1$. A trace $S\subseteq V$ avoids bare edges
and triangles of $H$, with deficit $j=c-|S|$. For a label $i$
write $\tau_i(S)$ for the transversal number of its bare neighbour
singletons in $S$ and its opposite triangle pairs in $S$.
Then
$$
                    \sum_i(p-\tau_i(S))_+\le j.                  \tag{2}
$$
Indeed delete a minimum cover for each positive summand, taking
their union, and insert all those labels together. Apply (1).
Sharing can only reduce the deletion. This is not a simultaneous
packing of the individual minimum covers into disjoint regions.

More generally allow any nonnegative charges $a_i(S)$ of sum
at most $j$ on each trace. The terms in (2) always work.
Fix positive integer allowances $b_i$ and consider traces with
$j<\sum_i b_i$. At label $i$ call a nonempty row $R\subseteq N_H(i)$
successful if, whenever $a_i(S)<b_i$, the trace $S$ contains
an isolate of $H[R]$ or both ends of an edge of $H[R]$.
For (2) the test is just on traces with $\tau_i(S)>p-b_i$.
In particular any row containing a whole blocker in each such
trace works. One can ignore a label by giving it no sites.

For each label separately use a triangle-free graph $Q_i$ of
independence at most $b_i$. Give its sites successful rows,
disjoint on adjacent sites. Remove $I$, keep all exterior edges,
install the $Q_i$ without edges between graphs, and attach
each site to its row. This gives cap at most $C-d$ at loss
$$
                         k+l-\sum_i |Q_i|.                       \tag{3}
$$
Each row is triangle-free and gives no original bare edge a tip,
since it lies in a neighbourhood. Site edges are bare and there
is no four-clique. A safe selection therefore meets the exterior
in a trace, even if edges lost tips on removing labels and
regained tips on adding sites. The row test is exact for the
crossing conflicts since contacts to row isolates are bare.
Every label contributing sites has $a_i(S)\ge b_i$ in the tested
range. Thus at most $j$ sites are selected in total, also immediate
outside that range. This argument uses no point capacities across
labels. The fractional packing in PacketTraces is still useful
for transferring a certificate to traces that omit some of its
points.

For $M(c)$ the maximum triangle-free order at independence at
most $c$, loss below $\Delta_d(C)=M(C)-M(C-d)$ suffices at
$n>M(C)$ by smaller-cap comparison.

## 2. A formula for one menu

Fix any finite menu of nonempty successful rows. Let $D$ be
its disjointness graph. For integer $b\ge1$ let $F_D(b)$ be
the largest order of a triangle-free graph of independence at
most $b$ with a homomorphism to $D$. This is precisely the
number of sites available under the rule in §1. Define
$$
 \rho(D)=\max\left\{\sum_R w_R:\quad w_R\ge0,\quad
             \sum_{R\in A}w_R\le1
             \quad(A\text{ a pairwise intersecting subfamily})\right\}.
$$
This is the dual LP for the fractional chromatic number of $D$.
The empty menu has value zero. For a fixed nonempty graph,
$$
 \boxed{\qquad F_D(b)\le b\rho(D),\qquad
             \lim_{b\to\infty}F_D(b)/b=\rho(D).\qquad}           \tag{4}
$$
The upper bound uses the site multiplicities divided by $b$,
since every independent set of $D$ pulls back to an independent
set. If $D$ is triangle-free there is an exact finite formula.
Maximize the sum of **integer** multiplicities under the same
independent set constraints with right side $b$. Complete adjacency
over the edges of $D$ attains this bound. In particular a feasible
weight vector with $s$ positive entries gives at least
$b\sum w_R-s$ sites by rounding down. With a clique of $h$ rows
one only gets an $h$-colour model. Even a graph with clique
number two can have arbitrarily large $\rho$, since a triangle-free
Ramsey graph at $t$ has $\rho\ge M(t)/t$ by uniform weights.

### Finite lower bound allowing triangles in the menu

For any feasible weights $w$ and $0<\epsilon<1$, put
$m_R=\lfloor(1-\epsilon)b w_R\rfloor$ and $N=\sum m_R$.
Draw edges independently at rate $z\le1$ between the indicated
fibres of adjacent rows. No independent set of the menu carries
more than $(1-\epsilon)b$ positions. In any $b+1$ positions
the potential edges therefore have vertex cover number at least
$\epsilon b$. In fact there are quadratically many potential
edges for fixed support. Remove positions of every type present
fewer than $\epsilon b/(2s)$ times within the set, where $s$
is the support size. Two remaining types must be adjacent.
Thus if
$$
       2^N\exp(-z(\epsilon b/(2s))^2)<1/2,                       \tag{5}
$$
there is a sample with no independent $(b+1)$-set and at most
$2\binom N3 z^3$ triangles, by a union bound and Markov.
Removing one point per triangle proves the finite lower bound
$F_D(b)\ge N-2\binom N3 z^3$. At fixed support and fixed
$\epsilon$, take $z=K/b$ with $K$ a sufficiently large constant.
The loss from triangles is bounded independently of $b$.
Now take optimal weights and let $\epsilon$ decrease after
passing to the limit. This proves (4).

## 3. A consequence in one first failure

For example let $k+l\le Apl$ for a fixed $A\ge1$, and $p\to\infty$.
Take (2) and $b_i=\lfloor p/2\rfloor$ throughout. For any fixed
$\eta>0$ and $s$, fewer than $\eta l$ labels can have a menu on
at most $s$ successful rows with $\rho>4A/\eta$ for sufficiently
large $p$. Otherwise use just those labels. The lower bound (4)
is uniform over the finitely many graphs on at most $s$ types,
and (3) is negative. The same conclusion applies after an
additional common deletion charged in $k$ if (1) is retained.

Equivalently for every such small menu at almost all labels,
there is a distribution on pairwise intersecting subfamilies
containing each row with probability at least $\eta/(4A)$
(here the exceptional fraction is below $\eta$). This follows
by normalizing the dual cover LP. The distribution may depend
on the menu. One cannot simply assert a common distribution
on the full, growing family. For triangle-free menus the finite
integer formula instead tests arbitrarily many types directly.

### A common deletion and a dual price on points

There is a direct alternative when successful rows intersect.
Keep **one fixed** triangle-free graph $Q$ of order $m$,
independence at most $t$ and edge count $e>0$. At each label
draw a successful row independently at every vertex of $Q$
from a distribution $\mu_i$, all draws independent across labels
as well. Let $x_{iv}$ be the probability of including exterior
point $v$. Use $r_i=\lfloor b_i/t\rfloor$ copies of this same
assignment at label $i$ (omit labels with zero copies).
Delete each exterior point occurring at both ends of any edge
in any assignment. The expected physical cost is exactly
$$
 Z=\sum_{v\in V}\left(1-\prod_i P_Q(x_{iv})\right),\qquad
 P_Q(x)=\sum_{J\text{ independent in }Q}x^{|J|}(1-x)^{m-|J|}.
$$
At a fixed point, its sites in one assignment must be independent
for it to survive. Copies introduce no further events. Even if
two points' charges are correlated, the mean adds. Some assignment
attains loss at most
$$
                     k+l+Z-m\sum_i r_i.                         \tag{6}
$$
Indeed the restricted row still rejects every previously rejected
trace avoiding the deletion. Its witness isolate is still isolated
or its witnessing edge still present, since the trace contains the
witness. The charges in §1 are tested on the original traces.
The output creates no new tip on an originally bare edge.

For every mask $Y\subseteq V$ one has
$$
 Z\le |Y|+e\sum_i\sum_{v\notin Y}x_{iv}^2.
$$
The optimized right side has a useful order of quantifiers. For
each label minimize the outside squared norm over distributions,
and denote the minimizing marginal vector outside $Y$ by $y_i$.
For every successful row $R$ at $i$,
$$
                    \sum_{v\in R-Y}y_{iv}\ge\|y_i\|_2^2.
$$
This is the one-sided derivative towards the indicator of $R-Y$.
Conversely, if a nonnegative vector $w$ of norm at most one
prices every such row at least $a$, every marginal vector has
norm at least $a$ by averaging and Cauchy-Schwarz. Normalizing
$y_i$ when nonzero proves the exact dual (use zero otherwise).
Thus if (6) never pays in a first failure, **for every common mask**
$$
 \sum_i\left(\max_{w\ge0,\ \|w\|_2\le1}
              \min_{R\text{ successful at }i}
                     \sum_{v\in R-Y}w_v\right)^2
 \ \ge\ \frac{\Delta_d(C)-k-l+m\sum_i r_i-|Y|}{e}.               \tag{7}
$$
Here each label gets its own price vector, but the same mask.
Use labels with nonempty menus, for instance full neighbourhoods
under (2) with $b_i\le p$ whenever needed and nonempty.
If a label has no neighbours there are no tested traces at its
positive threshold under (2), so it can instead be given empty
rows and zero point price in this deletion test.

For $k+l\le Apl$, $b_i=\lfloor p/2\rfloor$, take $Q$ fixed
with $m/t>8A$. For large $p$, every mask of size at most $Apl$
still leaves total squared price $\Omega_A(pl)$. By using only
a prescribed fraction of labels and increasing $m/t$ accordingly,
one gets squared price $\Omega_{A,\eta}(p)$ individually outside
at most $\eta l$ labels for each mask. Indeed otherwise take
$\lceil\eta l\rceil$ low-price labels, use $m/t>8A/\eta$, and
contradict (7) for a sufficiently small constant in the threshold.
This conclusion does not require the same exceptional labels
for different masks.

## 4. Realization on actual selections

Fix any finite nonempty triangle-free graph $D$. We give a
family where even arbitrary successful rows in the allowed
neighbourhoods can do no better than its integer formula.
A private construction implements the trace conditions. Its size
may be very large. No search over subsets is required for the
general proof.

**Symbols.** Give each $v\in V(D)$ one private symbol and give
each unordered nonedge a symbol shared by its two ends. Let $R_v$
be the symbols of $v$. The disjointness graph of these sets is
$D$. A subset of symbols hitting every transversal of the $R_v$
must contain an entire $R_v$, since otherwise its complement
is a transversal.

Replace each symbol by a class of $2p$ points and let $U$ be
the union, $m=|U|$. Write $R_v^*$ for the corresponding union
of whole classes. The desired family of traces on $U$ consists
of the following sets $T$.

* Take any transversal of the $R_v$.
* In every symbol of that transversal take any $p$ points of
  its class, taking no points of the other classes.

Every $T$ meets every $R_v^*$ in at least $p$ points. Conversely
if $W\subseteq U$ meets every $T$, then for some $v$ it takes
**more than half of each class** of $R_v$. Indeed the symbols
on which $W$ takes more than half must hit every transversal,
or one can choose a disjoint $T$.

**Implementing the traces.** Start with an auxiliary graph on
independent $U$ and a separate independent group of $m-|T|$
vertices per $T$. Join this group completely to $U-T$. Also
use an empty option with $m-p$ vertices seeing all of $U$.
Make different groups completely adjacent. An independent set
uses at most one group. Its order is at most $m$, attained with
each $T$, and at most $m-p$ when avoiding any $R_v^*$.
For the latter assertion, a nonempty option loses at least $p$
points of its permitted $T$, the empty option already has the
smaller bound, and $U$ alone loses a whole class.

Replace **every** auxiliary edge by a private path of length
three. This gives a triangle-free graph $P$, with $U$ still
independent. If the auxiliary graph had $e$ edges, the rank is
$P_0=m+e$ and the rank avoiding any $R_v^*$ is at most $P_0-p$.
In fact, fixing the set $X$ of selected old vertices permits
exactly $e-e(X)$ internal path vertices at maximum, where $e(X)$
counts auxiliary edges within $X$. Dropping an endpoint per such
edge gives an auxiliary independent set of size at least
$|X|-e(X)$, preserving any avoidance. Each prescribed $T$ is the
exact intersection with $U$ of a maximum, by extending its old
independent set along the paths. Avoiding all of $U$ permits
$P_0-p$ points by the empty option.

**Embedding the opening.** Use $l$ labels with separate copies
$P_i$ and join label $i$ to its copy of $U$. Take a triangle-free
Ramsey extremizer at $b$ with a maximum independent set $A_0$
and a disjoint independent set $A_1$ of size $\lfloor b/2\rfloor$.
The second exists for large $b$ since $M(\lfloor b/2\rfloor)
\le M(b)/2$. Join every label to $A_1$. Add a seed $x$ seeing
only $3pl$ vertices of $A_1$, where $3pl\le |A_1|$.
All labels and $x$ are independent. There are no other contacts.

The graph is triangle-free with
$$
                 C=b+lP_0+1,\qquad k=1+3pl.
$$
Indeed the displayed cap is attained with $A_0,x$ and all private
maxima. A selected label costs at least $p$ points from its private
maximum. Open $x$ by deleting its closed neighbourhood. This gives
(1) with $d=1$. For a trace $S$ use
$a_i(S)=P_0-|S\cap P_i|$, whose sum is at most its deficit.
With allowance $p$ every $R_v^*$ is a successful row at its label.
All contacts to these independent rows are bare.

**Exact optimality at this opening.** Allow arbitrary triangle-free
graphs of sites, each site attached to any subset of one label's
remaining neighbourhood, adjacent rows disjoint. Even edges
between different labels' sites are allowed. Do not impose the
charges or the independence allowances in advance. There is
no further deletion. To maintain cap $C-1$ the following are
necessary.

1. Every site assigned to $i$ must meet every prescribed $T$
   in its private $U$. Otherwise use $A_0$ and private maxima
   including the one with exactly that $T$, and add the site.
   No surviving contact in $A_1$ can prevent this excess.
2. The sites assigned to $i$ have independence at most $p$.
   Take $A_0$, private maxima elsewhere and the empty option
   at $i$. This leaves exactly $p$ units of slack with no
   contact to those sites.

These tests use independent sets of the output, hence suffice
as necessary tests even without any assumption on new tips.
By the majority property in step 1 each site can be mapped to
a vertex $v$ of $D$. Two sites of this label assigned intersecting
symbol sets share an actual point, so they cannot be adjacent.
This gives a homomorphism to $D$ at each label. By step 2 and
the construction above the **exact** maximum site count is
$$
                           l F_D(p).                            \tag{8}
$$
The upper bound permits extra contacts in $A_1$ but the lower
bound needs none.

Take $D$ with $\rho(D)>4$, for instance a sufficiently large
triangle-free Ramsey extremizer. Equations (4) and (8) give
negative loss for large $p$. Yet no three rows passing even
the maximum-trace test can be disjoint at a label, since $D$
has no triangle. If the site graph at each label is bipartite,
as with a disjoint union of templates each using one partition
into successful disjoint rows, it has at most $2p$ sites there
by step 2. Even using different such partitions on different
copies cannot pay at the parameters below.

**Choice of scale.** For each growing $p$, construct the private
graph first. Take $N$ so large that $\sqrt{\log N}\ge pP_0$
and put $l=\lfloor N/(P_0\sqrt{\log N})\rfloor$, $f=lP_0+1$.
For a common $C$ in $[N,2N]$ we have
$\Delta_1(C)=O(N/\log N)=o(pl)$ and
$\Delta_f(C)=O(fN/\log N)$ by telescoping both differences over
the interval and taking four times each mean. Set $b=C-f$.
Then $3pl\le\lfloor b/2\rfloor$ for large $p$ and
$M(b)/M(C)\to1$. Bipartite loss is at least $k+l-2pl> \Delta_1(C)$.
The original order is below $M(C)$ in the winning example
since the larger output is triangle-free at cap $C-1$.

The construction demonstrates a separation of rules at one
opening, not proximity to a first failure in its other properties.
For example removing the private graphs and labels leaves a
large cheap cap drop. No upper bound on the size of a useful
menu or lower bound on its multiplier is proved for an arbitrary
first failure. [Checks](row_capacity.py) verify the trace
implementation, disjointness and weighted capacity on small
controls. The general proof is on paper.
