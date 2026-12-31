# Exact direct routing and a refund on every nonempty cut

The loss of one route per label in [MovingBases](MovingBases.md) disappears. In the same sample at maximum order **every label gets all $h$ starts**, with all internal points and terminals distinct across both roles. This holds even after independent adversarial pruning at each occurrence of each label. Within a single active selection all its labels can also start in full at once.

The proof separates a local fact about one neighbourhood from a global fact about which selections occur together. The latter works even with arbitrary lists of terminals and gives a more direct recovery test. No compatibility between independently obtained extremizers is needed.

## 1. A local matching on each occurrence

Use a four-clique-free graph $G$ of order $n$ and intrinsic safe cap $C$. Let $I$ be $m$ singleton labels with request $h$ each. For every maximal safe $S$ put $A=S\cap I$, $d=C-|S|$, and call it active if $h|A|>d$. Suppose $|A|\le a$. We work at zero initial deletion cost.

As in MovingBases, each label $i$ owns a disjoint pool outside $I$ with $r$ disjoint blockers, each a bare neighbour or a pair completing an original triangle at $i$. For $i\in A$ choose one omitted point per blocker, forming $R_i\subseteq N(i)-S$. Project each original forbidden clique crossing between the union of the $R_i$ and $S-A$ onto any pair across it. Restrict the resulting bipartite graph to $R_i$ and $S-A$.

**Its matching number is at least $r-|A|-d$.** Let $X\subseteq R_i$, $Y\subseteq S-A$ cover the projected pairs there. The set
$$
                   (R_i-X)\ \cup\ ((S-A)-Y)
$$
is safe. Indeed $N(i)$ is safe because an internal edge has tip $i$ and an internal triangle would complete a four-clique. A mixed conflict inside the displayed union had to project to a pair here and would miss the cover. Comparing with $C$ gives the bound by bipartite matching duality. This holds for every simultaneous projection, and even for projections made separately on each label's own list.

In particular if $r\gg (h+1)a$, one may select $h$ direct routes for **every** label present in this $S$, greedily avoiding terminals used by earlier labels. The $R_i$ are disjoint and outside $S$. The same proof applies to any safe $S$ without maximality. For the disjoint conditional witnesses of [MovingBases, Section 5](MovingBases.md#5-full-starts-inside-one-witness-repeated-disjointly), the surviving lists have size at least $3r/4$. Thus every participating label gets full starts there as well, using undeleted contacts and the same successive clearing argument.

## 2. Many hits pay for a smaller deletion

Here the graph need only be four-clique-free. Let $B\subseteq I$ be nonempty. Suppose $Z\subseteq V(G)-I$ and each active $S$ meeting $B$ satisfies
$$
                 |S\cap Z|\ge h|S\cap B|-d+s                         \tag{1}
$$
for a nonnegative integer $s\le |Z|$. Restore **any** $s$ points of $Z$ to the survivor list, delete the others and give just the labels of $B$ another $h$ copies each. All other labels stay. The resulting graph has cap at most $C$ and order
$$
                        n+h|B|-|Z|+s .                               \tag{2}
$$
Indeed an output-safe set projects into an original maximal safe $S$ and loses at least $|S\cap Z|-s$ points there. Inactive sets and those missing $B$ fit without any payment. The blow-up by independent twins is four-clique-free and cannot restore a triangle tip to a pair originally bare. Thus maximum order requires $|Z|\ge h|B|+s$. If no active selection meets $B$, take $Z=\varnothing$ and $s=0$ to gain order.

In particular let every active occurrence $(S,i)$ be given **arbitrary** lists of at least $t$ distinct terminals in $S-I$, with $t\ge ha$. Taking $Z$ to be the union of the lists for labels in $B$ gives a refund $s=t-ha$ whenever there is an occurrence. At maximum order every label has an occurrence. This proves additive expansion by $t-ha$ on every nonempty set of labels, independent of the contact projection. It is possible to test (1) directly even without any pools.

## 3. A flow with distinct terminals at each label

For each occurrence take any matching from Section 1. Prune it arbitrarily, retaining at least $t$ pairs at every occurrence. Only the following data are used from now on.

* Each pair $(x,y)$ at $(S,i)$ has $y\in S-I$, $x\notin S\cup I$. The point $x$ determines its label. The two sides are distinct within each pair.
* Each occurrence has $t$ disjoint pairs or more. Different occurrences may share pairs.

Pool all pairs, retaining one witness per record. For integers $q,D>0$ make the network
$$
   \mathrm{source}\ \longrightarrow\ i\ \longrightarrow\ x\
      \longrightarrow\ (i,y)\ \longrightarrow\ y\
      \longrightarrow\ \mathrm{sink}
$$
with respective capacities $D,1,mD+1,1,q$. The middle arcs use only recorded pairs. The nodes for physical contacts and physical terminals are still separate. The unit capacity **per label and terminal** is crucial for rounding.

Suppose $s=t-D-ha\ge0$ and
$$
                         m(D-qh)\le qs .                            \tag{3}
$$
At maximum order the flow saturates all $mD$ units. Otherwise a minimum cut gives a profitable output.

**Proof.** Let $Z$ be its source-side terminals. For each source-side label count cut arcs from that label to its points and from its pair nodes $(i,y)$ to terminals. Keep in $B$ only source-side labels paying fewer than $D$ such units. The cut costs at least
$$
                         D(m-|B|)+q|Z|.
$$
A deficient cut has $B\ne\varnothing$. For each occurrence in $B$, at most $D$ of its matching edges can be lost on those two types of arcs combined. All other edges have their terminal in $Z$ since no middle arc crosses. Hence $|Z\cap S|\ge t-D$ on every active $S$ meeting $B$, giving (1). If there is no occurrence use the vacuous gain of Section 2. Otherwise deficiency and (3) give $|Z|<D|B|/q\le h|B|+s$ (for $D<qh$ the last inequality is immediate). Apply (2).

## 4. Exactly separating the physical roles

Each label now has $D$ pairs, with no repeated $y$ within a label and no repeated $x$ anywhere. Each terminal has at most $q$ users. Colour each physical point red independently with probability $p$, keeping a pair if its $x$ is red and its $y$ is not. At one label the expected retained count is $p(1-p)D$. Changing one colour affects at most two pairs there, since it can appear once in each role. There are at most $2D$ relevant colours. Consequently the probability of retaining fewer than $p(1-2p)D$ pairs is at most $\exp(-p^4D/4)$. Indeed exposing the colours successively gives martingale differences of conditional range length at most two. The conditional exponential moment at parameter $\lambda$ is at most $\exp(\lambda^2/2)$ by the bounded-variable exponential bound, giving the displayed tail after optimization.

At each terminal the number with red first point is dominated by a binomial of parameters $q,p$ since those points are distinct. Thus for $0<p<1/2$, if
$$
 m\exp(-p^4D/4)+n\exp(-p^3q/3)<1,\qquad
                     (1-2p)D\ge(1+p)qh,                            \tag{4}
$$
some colouring has at least $p(1-2p)D$ pairs per label and at most $(1+p)pq$ per terminal. Giving each retained pair weight $1/((1+p)pq)$ and scaling down at each label gives a fractional matching of $h$ units per label. Bipartite flow integrality gives the exact integer assignment. All $x$ and $y$ are now globally distinct. There are no artificial contacts in the matching.

## 5. Uniform parameters at Ramsey order

Use the sample of MovingBases at a hypothetical least failing cap and maximum order, in any fixed positive-density region. With $g=\log C/\log\log C$ its parameters are
$$
 m=\lceil Cg^{1/8}\rceil,\quad h=\lfloor g^{1/8}\rfloor,\quad
 a=O(C\log g/\sqrt g),\quad r=\Omega(C/(g^{1/8}(\log\log C)^2)).
$$
In particular $(h+1)a=o(r)$. The proof here needs the disjoint blockers and the sample bound alone from that construction, without its induced-rank test on unions of pools. The sample uses the classical Ramsey growth bound cited there.

Allow arbitrary pruning to $t=\lfloor r/2\rfloor$ at each occurrence. Put
$$
 q=\lfloor t/(4h)\rfloor,\qquad p=q^{-1/6},\qquad
 D=\lceil(1+6p)qh\rceil .
$$
Then $D\le t/2$, $s\ge t/3$ eventually, and $m(D-qh)/q\le m(6ph+1/q)=o(t)$ since $q=C^{1-o(1)}$. Both exponentials in (4) beat every inverse polynomial in $C$, and $(1-2p)(1+6p)\ge1+p$ for small $p$. Thus (3) and (4) hold. This proves exact full routing.

**Repeated use.** Keep the original projections fixed. Even for $\lfloor r/(8h)\rfloor$ successive rounds one can forbid, at each label, all physical points it used in either role in earlier rounds, in either role now. Each previous round rules out at most $2h$ pairs in each occurrence's matching. Section 1 therefore still leaves at least $t$ eligible pairs. Within a round physical disjointness is global. Between rounds the assertion is per label.

## 6. A linear refund with no gain from paying every terminal

For $u\ge6$ use $u$ disjoint pentagons as labels, $m=5u$, $a=2u$, $h=1$. Give each label $i$ a private pool of $m$ neighbours $x_{ij}$, $1\le j\le m$, and give all pools the same $m$ terminals $Y=\{y_j\}$. Join every pool point to every terminal. For every pair of pool points add one private three-edge path joining them. These are all the edges. This graph is triangle-free.

Write $L$ for the number of private paths. Their interiors contribute at most $L-\binom z2$ if $z$ pool points are selected, with equality possible for every fixed endpoint choice. When $z>0$ all terminals disappear and $z-\binom z2\le1$. Thus the cap is $L+a+m$, attained without pool points. A selection with pool points has deficit at least $m-1>a$ and cannot be active. Every maximal active selection contains all terminals.

At each occurrence keep the matching $x_{ij}y_j$ at its label. These are projected bare edges. With $t=m,q=2,D=3$ the refund in Section 3 is $3u-3$ and (3) holds. The flow is deficient since the terminal capacity is only $2m$. Paying all terminals while doubling all labels breaks even. Applying (1) to the whole label set with the exact refund $m-a$ instead allows deletion of **any $a$ terminals**, gaining $m-a=3u$ vertices. Indeed the doubled pentagons contribute at most $2a$, with at most $m-a$ terminals when no pool point occurs, and the other case contributes at most $L+2a+1$. The resulting cap is exactly the old one. These controls are below Ramsey order and test the recovery, not asymptotic resistance.

**Limit.** The expansion of Section 2 already follows from ordinary copying at maximum order. More precisely any deficient cut here produces a winning copy-and-delete move, and a graph resistant to all such moves already has the full routing conclusion under the finite hypotheses. Seeking a contradiction just from the earlier rounding loss would therefore be misleading. A remaining target is to find sets satisfying (1) cheaply from the structure of active selections, or to exploit additional information about the cliques beyond their projected pairs. No general existence of a winning payment has been proved.

[Checks](full_starts.py) test the local projection, the refund, the two types of cut charge and physical separation.
