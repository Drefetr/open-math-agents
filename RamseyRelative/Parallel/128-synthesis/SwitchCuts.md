# Paying once for a shared switch

In [AlternativeTips](AlternativeTips.md) a common opponent can
invalidate two alternatives. Here we can leave even a clique of
incompatibilities off the return graph. After the exterior selection
is known, omit both representatives of a switch at cost one.
All conflicts routed through that switch are then cleared. There
is an exact path price, including the option to withdraw requests.

## 1. Three safe sets in one graph

Let $G$ be four-clique-free with safe cap $C$. Safety excludes
the original triangles and edges without a common neighbour.
Take disjoint originally safe $T,P,J$ of sizes $m,p,r$, with
$p\le m$. Pair $P$ injectively into $T$, without any adjacency
requirement. Write $t_i$ for the zero option at index $i$ and
$p_i$ for the one option where present. A vacant index takes
neither. The aim is to keep as many of $J$ as possible together
with at most one option per index.

Project every forbidden clique in their union to **one pair from
different sets** among $T,P,J$. Such a pair exists by safety.
Make a directed network with one unit-capacity vertex per index
and two unit-capacity vertices $z^+,z^-$ per $z\in J$. Feed
all plus copies from the source and send all minus copies to
the sink. Add the following arcs, all of unlimited capacity.

| Projected pair | Arc |
|---|---|
| $p_i,t_j$ | $i\to j$ |
| $z,t_j$ | $z^+\to j$ |
| $z,p_i$ | $i\to z^-$ |
| missing one option at $i$ | $i\to\mathrm{sink}$ |

Ignore loops. A projected pair is an actual edge, even if
its third witness is not ultimately retained. Let $\lambda$ be
the maximum number of paths disjoint except at source and sink.
A terminal can occur once at each end of this packing.

**Exact formula.** Allow a preliminary withdrawal $W\subseteq J$ at unit cost per terminal and project on $J-W$. Then
$$
 \max_{\text{safe, at most one per index}} |R|
      =m+r-\min_{W,\pi}(|W|+\lambda_\pi(J-W)),                                \tag{1}
$$
where $R\subseteq T\cup P\cup J$. A single projection already
certifies the lower bound $m+r-\lambda_\pi(J)$ for $W=\varnothing$ in polynomial time.

Indeed split the unit vertices into entry and exit, with capacity
one between them. Integral flow and minimum cut give a cut of
$\lambda$ vertices (capacity $2r+m+1$ suffices elsewhere).
Vacate cut indices and discard each terminal with either copy
cut. For surviving indices take one exactly at those reachable
from the source in the remaining network, and zero elsewhere.
No missing option is reached. All retained terminals force the
required choices, and no implication fails. Thus no projected
pair survives. Losing a terminal twice in the cut costs only one
physical point.

For the reverse inequality take an optimum $R$ and withdraw exactly
$J-R$. Project each remaining clique to a missing point and any
point of a different set. Vacate the indices missed by $R$.
The surviving choices separate source from sink since every
projected pair was avoided. Conversely the cut construction
applies after any withdrawal. Preliminary withdrawals matter because
a terminal may force both signs, and cutting its two copies can
overcharge. In fact if $k$ is the optimum price in (1), then
$$
        k\le\min_\pi\lambda_\pi(J)\le 2k.                       \tag{2}
$$
For the upper bound restore the withdrawn terminals and project
each restored clique to a withdrawn terminal and a switch. Cut both
copies of each restored terminal in addition to the old cut.
For sharpness use the bare path
$z_1,p_1,t_1,z,p_2,t_2,z_2$. Take the three $z$'s as terminals.
There are two disjoint network paths, one ending and the other
starting at copies of $z$. Withdrawing just $z$ suffices.

## 2. The order test and short paths

At a least failing cap take $n=|G|>M(C)$, where $M(j)$ is
triangle-free Ramsey order at independence number at most $j$,
with $M(0)=0$. Open $P$ and an optional disjoint $Y$ for a
positive total cost $B=p+|Y|\le M(C)$. Let $T$ be an intrinsic
maximum of $H=G-(P\cup Y)$, still requiring $p\le m$.
Write $d=C-m$ and $h=\min\{j:M(j)\ge B\}$. Then
$$
                    d<h.
$$
Otherwise smaller-cap comparison on $H$ and disjoint union give
$n\le M(C-h)+M(h)\le M(C)$. This uses no extremizer identification.

For any $U\subseteq V(H)-T$ every intrinsically safe $J$ of
$G[U]$ is originally safe. In **every** projection with no
withdrawals,
$$
             \lambda\ge |J|-d\ge |J|-h+1.                      \tag{3}
$$
This applies even if witnesses or projections change with $J$.
In particular, if every such selection admits a price at most
$k$ in (1), and $h+k-1<C$, then
$$
                       |U|\le M(h+k-1).                        \tag{4}
$$
Indeed its intrinsic rank is at most $h+k-1$. A violation
pays the actual opening by forcing $m\le C-h$. One can instead
use any known lower bound on the rank of $G[U]$ exceeding
$h+k-1$, with no comparison on $U$.

For instance if one can arrange that every path uses at least
$L$ indices, use $k=\lfloor m/L\rfloor$. More generally one
can first remove $a$ indices and withdraw $w$ terminals to
arrange this, giving $k=w+a+\lfloor(m-a)/L\rfloor$.
Only the maximum **simultaneous** cost matters.

There is also an unconditional concentration conclusion. In a
maximum packing at most $m-\lambda$ paths use two or more
indices. If $r=C-e$, at least
$$
                     2\lambda-m\ge m-2e                         \tag{5}
$$
paths use just one. At least $p-2e$ run between two terminal
copies via a genuine pair. Their initial terminals are distinct,
as are their final terminals. If pairs are originally bare the
two terminals on each such path are different, since a common
neighbour would support the pair. For general pairs a repeated
terminal witnesses a real triangle. One may insist that **all**
triangles meeting both shores project across those shores, so
none supplies a terminal arc.

In particular take $U=V(H)-T$ and its intrinsic maximum. Then
$e\le\max\{j\le C:M(j)<B+m\}$, since for $e>0$ smaller-cap
comparison gives $M(C)<B+m+M(C-e)$. For $B=O(C)$ the exception
in (5) is $O(\sqrt{C\log(C+2)})$ by [Ramsey growth](RankLoss.md).
This is a statement about one actual selection for every pairing
and projection. For small $p$ the paired part can be vacuous.

## 3. Dispersed opponents, shared costs

For integers $q\ge2,L\ge1$ use two shores of $N=2^q$ exterior
vertices indexed by binary words. Put in the complete bipartite
graph between shores. Give each shore its own $q$ chains of
$L$ switches. Within each chain use bare edges $t_i p_i$ and
$p_i t_{i+1}$. A word with bit one sees $t_1$ in that chain,
and a word with bit zero sees $p_L$. There are no other chain
contacts. These edges are bare, including for $L=1$.

To make $T$ an actual intrinsic maximum after opening, give each
word $z$ a private $f_z$ and make $zf_z$ a triangle with the
gate of its shore. Give each gate two private leaves. Take $P$
to be the one options and the two gates, $T$ the zero options,
private points and leaves. One may pad $P$ with unused gates
having two private leaves each. Match gates to one of their
leaves. The only triangles are the gate triangles. In $H=G-P$
the private edges become bare, so $T$ is an intrinsic maximum.

Take $U$ to consist of the words. Every nonempty safe selection
there lies on just one shore. Project gate triangles to the gate
and the private point. Each varying bit creates paths along
its entire chain, and cutting one index per varying bit suffices.
Gates may always stay off. Thus the price is at most $q$ on
every selection, even though any two different words on a shore
are incompatible with a full chain assignment. For that whole
shore there are $q$ disjoint paths, using the unit words as
starts and their complements as ends. On the other shore the
necessary chain cuts are disjoint. A common set of vacancies
admitting every selection without withdrawals costs $2q$.

The cap is exactly $|T|+N-q$. A maximum omits gates in favour of
their leaves. Each switch contributes at most one point. If the
chosen words vary on $j$ bits, at least $j$ switches are vacant,
so the gain is at most $2^j-j\le N-q$. The whole shore attains
equality. In the fixed full-switch model every pair of words
would need to be excluded, including cross-shore pairs. A graph
on those words enforcing all these exclusions by intrinsic safety
could retain at most two, since three pairwise bare edges are
impossible. The adaptive cut allows all $2N$ candidates.
For $L=1$ and large $q$ padding to $B=M(N-q)$ makes the drop
pay exactly the opening bill. These graphs are below first-failure
order and the separation concerns common vacancies and full
switches. A single optimal selection can of course be fixed in
hindsight.

The missing step is to force low simultaneous cost on a region
of sufficient rank in a first failure. Long propagation alone
cannot explain resistance on a near-maximum region by (5).
[Checks](switch_cuts.py) compare the formula with direct
optimization and test both shores.
