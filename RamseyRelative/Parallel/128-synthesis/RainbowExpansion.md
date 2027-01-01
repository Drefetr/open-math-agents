# Expansion forced by rainbow triangles and remaining tips

[TipConflicts](TipConflicts.md) left a possible concentration of
many user triangles on the same few edges. We can charge a single
edge for **all** triangles assigned to it. Moreover the resulting
contacts must cross every partition into parts of order at most
$C^{2-\beta}$, for any fixed $\beta>0$. Only triangles on three
different parts are needed. Mixed contacts admit a separate
allowance at every user, even after the partition is known.

The key is to separate each part into large independent classes and
a remainder. On the classes one random choice per part suffices.
On the remainders four-clique exclusion bounds the number of times
an edge can be used within any one part.

## 1. The partition theorem

Use one four-clique-free graph $G$ of safe rank $C$, freezing all
original bare edges and triangles. Fix the maximum $R$, disjoint
safe $T$ of deficit $d$, cleaning $Z$, and common nomination records
of [TipConflicts §§1–2](TipConflicts.md). Put
$$
 H_T=\max_{Y\subseteq T}(p_R(Y)-|Y|-d),\quad
 l=\log C,\qquad t=\log l,\qquad g=l/t,
$$
where $p_R(Y)$ is the minimum number omitted from $R$ to admit $Y$.
Users have ordinary omissions $U_x,D_x$ on $R-Z,T$, paid lists
$P_x$ on $R-Z$ and partial binary words prescribing the side omitted
on each disputed nomination. As there, a common value means a common
neighbour. A heavy edge is an original edge between users with
compatible words agreeing at more than $a$ bits, for a fixed integer
$a\ge1$. The potential remaining tips have lists
$$
 L_z=\{x:xz\in E(G),\ z\notin Z\cup U_x\cup D_x\cup P_x\},
                  \qquad z\in (R-Z)\cup T .
$$
Take $b=\Theta(C^2/l)$ users with total word length $o(bl)$ and
$\sum |P_x|=o(bg)$. This is the same scale as a positive fraction
at least failure. Assume $H_T+d=o(C/t)$.

Fix any $0<\beta,\sigma<1$. For sufficiently large $C$ do **all**
of the following, making the choices jointly in any way.

1. Take any subset of at least $\eta b$ users for fixed $\eta>0$.
   Partition it into parts of size at most $C^{2-\beta}$.
2. Allow each user to withdraw up to $\lfloor\beta g/16\rfloor$
   of its list memberships. Keep only the remaining memberships
   for the following counts.
3. In each remaining list keep the heavy edges crossing parts.
   Repeatedly remove vertices of degree less than $C^{1-\sigma}$
   in that list, with their edges.
4. Take the all-heavy triangles with three different parts
   (rainbow triangles). Repeatedly remove an edge belonging to
   fewer than $C^{1-\sigma}$ current triangles with all triangles
   using that edge. Stop when all edges still used meet the bound.
   Assign each surviving triangle to any one of its edges.

Form $J$ from the union of the final list edges and assigned
edges, counting repetitions only once. Then
$$
                     \boxed{|E(J)|> b C^{1-\sigma}.}                \tag{1}
$$
The individual withdrawals are an allowance in the **test**.
They need not correspond to free deletions in the completion.
The proof below pays for them by one joint lottery.

For example, if every user has at most $\beta g/16$ memberships,
withdraw them all. On every such partition **any edge cover of the
surviving rainbow triangles** (a set of edges hitting every triangle)
needs more than $b C^{1-\sigma}$ edges. Also there are more than
$b C^{2-2\sigma}/3$ such triangles by the edge multiplicities.
In general at least one of the two edge sources supplies more than
half the displayed bill. The source can depend on the partition.

## 2. The two pieces of each part

Suppose (1) fails along a sequence. Trim $o(b)$ users to make
word lengths uniformly $o(l)$ and paid lists uniformly $o(g)$.
Each of at most $2C$ lists has size at most $C$ by the safe
neighbourhood bound. Trim users of more than $K l$ memberships
in the **original** lists, taking $K$ fixed large enough to lose
at most $\eta b/4$. Keep the witnesses of steps 3–4 as they were,
including their deletion orders. We only restrict the obligations
to the remaining pool. In particular we do not require that the
minimum degrees persist under restriction.

In each trimmed part repeatedly take an original independent
class of size at least $h=\lceil C^{1-\beta/2}\rceil$ until none
exists. There are at most $C^{1-\beta/2}$ classes per part.
Take the larger of the following two pools globally, of order
$N=\Omega_\eta(b)$.

* **Classes.** Use all class members. Later, independently in each
  part with $q$ classes, choose a uniform class, multiplying its
  weights by $q$ and zeroing the rest of the part. No two adjacent
  users inside a part survive. Products on edges or triangles
  crossing distinct parts preserve expectation when all their
  vertices are in different parts. The entropy charge is at most
  $(1-\beta/2)Nl$.
* **Remainders.** Use all leftover vertices. For any original edge
  its common neighbours are independent by four-clique exclusion.
  Hence fewer than $h$ of these lie in any one remaining part.
  This applies also to edges between a user and a base point.

Here is the resulting accounting on the chosen pool. In the classes
case we can omit obligations containing an internal edge, since the
class draw will settle them. In the remainders case the internal
edges of the lists cost only $O(blh)$ pairs: for an occurrence
$x\in L_z$ the users in its part adjacent to it in the list are
common neighbours of $xz$. There are $O(bl)$ occurrences.
Every nonrainbow triangle has some edge with the third point in
a part of one of its endpoints. Thus at most $2h$ such third
points per edge suffice to count them, giving $O(bCh)$ triangles.
This includes triangles meeting exactly two parts.

Put $\xi=\min(\beta/2,\sigma)$. Start a graph of controlled pairs
with all nonheavy edges, the list internal edges just charged,
all crossing edges removed in step 3, and $J$, restricted to the
chosen pool. Outside the nonheavy edges this costs
$$
           O(blh+blC^{1-\sigma}+bC^{1-\sigma})
                    =O(blC^{1-\xi})                               \tag{2}
$$
pairs. In step 3 charge a deletion to the occurrence removed.
Every relevant user triangle still uncovered is all-heavy and
either nonrainbow or removed in step 4. There are at most
$$
                 O(bCh+bC^{2-\sigma})=O(bC^{2-\xi})                \tag{3}
$$
such triples, charging step 4 to at most $bC/2$ original edges.
If a surviving triangle is in the chosen pool then so is its
assigned edge, regardless of the restriction. An uncovered list
conflict must now have at least one withdrawn end.

## 3. Paying the withdrawals

We detail the moment bounds to make clear where (2) and (3) can be
used together. The completion inequality of [TipConflicts §2](TipConflicts.md)
for a compatible set $X$ avoiding user triangles and bare pairs is
$$
             |X|\le H_T+2d+|Z|+|Q|+|B|                            \tag{4}
$$
if $Q$ authorizes every $P_x$ in it and $X$ avoids all edges in
original lists except those indexed by $B$. Indeed take the completion
first and omit the tips in $B$ afterwards. The withdrawn occurrences
are **still in these original lists**.

Orient all bits independently and fairly. Give a user of word
length $m$ weight $2^m$ on full agreement and zero otherwise.
Expected individual weights are one. The sum of expected $w\log w$
is $o(Nl)$, using zero at zero. Expected pair potential (sum of
endpoint products on controlled edges) is $O_a(bC)$: nonheavy
edges cost at most $2^a$ each and (2) costs $C^{o(1)}$ per edge.
Expected potential on the uncovered triples in (3) is at most
$bC^{2-\xi+o(1)}$. Perform the class draw if applicable. Its
entropy charge follows from the mean-one property, and neither
potential increases in expectation.

Process all paid points by [TipConflicts §4](TipConflicts.md),
with $r=t^2,L=Ct^2,s=\lceil lt^4\rceil$. This part of the proof
only needs conditional mean preservation, expected authorizations
$o(C/t)$, and expected entropy increase $o(Nl)$. The pair potential
increases in expectation by at most $(L/s)\sum |P_x|=O(bC)$.
Each triple product inflates by at most $C^{o(1)}$ in expectation
since the uniform paid-list trim bounds its number of joint updates
by $o(g)$, each of factor at most $2t^2$. These estimates do not
require small starting weights.

For each tip process the original list on the chosen pool. Its hard
members are precisely the withdrawn occurrences. If their current
weight $W>L$, put the tip in $B$ and do nothing else. Otherwise
add every original hard-hard edge to the controlled graph and
unlist triples containing one. With probability $1-1/l$ keep only
nonhard list members, rescaled by inverse probability. Otherwise
keep only from the hard members. Peel independent open neighbourhoods
of weight above $W/s$ in their triangle-free graph and take the
remainder with probability $1/2$ or each peeled class with probability
$1/(2s)$, allowing an empty result. Divide retained weights by
joint probability, zero other list members and leave nonmembers
unchanged. Lists without hard members can be skipped.

No hard-to-nonhard pair survives such a low-load step. The
conditional expected new potential on **all** hard-hard pairs is
at most $lW^2/s\le lLW/s$, since only the remainder contributes.
Other controlled pairs and remaining triples inflate by at most
$(1-1/l)^{-1}$ at a joint update. A triple meets the list in at most
two vertices and the hard-hard case was removed. As in TipConflicts,
discount each product by $1-1/l$ per processed list containing at
least two of its vertices. These discounts are bounded below by a
positive constant by the $Kl$ trim. The discounted expected triple
potential never increases, and the added pair bills total at most
$(lL/s)N\beta g/16=O(bC)$. Thus the same two orders of potential
hold at termination.

Expected high-load payments are at most $N\beta g/(16L)=o(C/t)$.
The hard log multiplier is at most $\log(2ls)$, and the nonhard
log multiplier is $O(1/l)$ on retention. Consequently the total
expected entropy is at most
$$
 N[(1-\beta/2)l+(\beta g/16)\log(2ls)+o(l)]
                 \le (1-3\beta/8+o(1))Nl.
$$

Put $\gamma=\xi/4$, $M=C^{1-\gamma}$. Zero weights exceeding $M$.
Expected remaining mass is $\Omega_\beta(N)$ since expected lost
mass is at most (expected entropy plus $N/e$) divided by $\log M$.
Sample independently given the weights at probabilities $w/M$.
Keep all sampled controlled pairs and one edge per remaining
sampled triple. Expected order is $\Theta_\beta(b/M)$ and expected
edge count is
$$
            O_a(bC/M^2)+bC^{2-\xi+o(1)}/M^3=O_a(bC/M^2).
$$
Every independent set satisfies (4). Indeed the sampled words
agree, bare edges are nonheavy, and all user triangles are hit
or impossible. A list pair at an unpaid tip was controlled or
cannot survive, including pairs with a withdrawn end.

The final comparison of [TipConflicts §5](TipConflicts.md) now
applies. On outcomes of order $V\ge C^{1+\gamma/2}$,
[MixedConflicts §1](MixedConflicts.md) gives edge count times
$A=\max(\lceil\sqrt C\rceil,\min(C,H_T+2d+|Z|+|Q|+|B|))$ at least
$\Omega_\gamma((l/t)V^2)$. Cauchy gives $\mathbb E A=\Omega(C/t)$,
since smaller orders contribute $o(b/M)$ to the expectation.
This contradicts the payment assumptions and $|Z|\le4(H_T+d)$.
The argument does not use an external independence preprint.

## 4. Expansion on almost the entire pool

Fix $0<\beta,\sigma<1$. Withdraw memberships once within the
allowance, and assign an edge to **every** all-heavy triangle
before choosing a partition. Form $F$ from those edges and all
heavy edges in the remaining lists. Then all but $o(b)$ users
are covered by disjoint induced subgraphs of $F$, each of order
greater than $C^{2-\beta}$, each satisfying
$$
       e_F(A,B)> C^{1-\sigma}\min(|A|,|B|)
$$
on every nontrivial bipartition of that subgraph.

Indeed split any piece larger than $C^{2-\beta}$ along a violating
cut whenever one exists. The total crossing cost is at most
$b C^{1-\sigma}\log_2 b$ by charging the smaller side each time.
If the union of small terminal pieces has positive density along
a subsequence, apply §1 there with the same $\beta$ and exponent
$\sigma/2$, using these pieces as parts. Restrict the withdrawals
and the fixed assignments. All edges counted by (1) are crossing
edges of $F$ already charged in the splitting. This is impossible.
The induced subgraphs can depend on the choices. No assertion of
one partition working for all assignments is made.

Thus concentration in small separated regions cannot sustain
the obstruction. Dense connected regions with costly cuts remain
possible in this argument. The record budgets are hypotheses and
the conclusion still concerns comparative payment, not an order
increase or a proof of the Ramsey comparison. See
[finite checks](rainbow_expansion.py) for the reduction.
