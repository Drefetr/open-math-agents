# A strict gap for the orientation weights of arbitrary requests

A tree representation is unnecessary for the shared-query argument.
Each user can prescribe an arbitrary partial binary word. It can
overlap other words, leave orientations uncovered and reuse labels
without a branching order. If the classes have enough weight, a
common restriction gives a saving of order **$C/\log C$**, improving
the scale in [SharedQueries](SharedQueries.md).

The premise is a sum of individual probabilities with a cutoff.
It asks for no joint feasibility. Large overlaps give immediate
savings. Otherwise the same sum controls holes. On freeing a small
fraction of the labels, most of the relevant classes then become
exact partitions on a bounded number of bits. Their total cell count
exceeds the number of free labels. This forces either savings inside
classes or savings between classes, with all final users compatible
in the original graph.

## 1. A finite optimization and its asymptotic bound

Use a graph of maximum degree at most $C$ on users in disjoint
classes $B_i$, each independent of size at most $C$. In a
four-clique-free graph of safe rank $C$ these bounds hold for
independent classes since every neighbourhood is safe. As usual
safety excludes original bare edges and triangles.

There are at most $KC$ binary labels for fixed $K$. Each user $x$
prescribes one value on each label in a set $S_x$. Assume users
prescribing a common value at any common label are nonadjacent.
This holds, for instance, if that value requests the omission of
one particular bare neighbour. Define
$$
 \Gamma=\max_{X\ {\rm independent}}\big(
 |X|-\#\{i:B_i\cap X\ne\varnothing\}
      -\#\{f:\text{both values of } f\text{ occur in } X\}\big).
$$
All counts are unions. For the [prescribed completion](SupportScales.md)
with at most one payment per class and disagreements cleared by the
oppositely requested labels, we have
$$
       \Gamma\le H_T+2d+|Z|\le5H_T+6d.                            \tag{1}
$$
Here $R$ is a maximum, $T$ a disjoint safe set of deficit $d$,
$H_T$ the largest excess of the omission cost on $R$ over $|Y|+d$
for $Y\subseteq T$, and $Z$ the greedy cleaning. Inequality (1)
requires the actual local covers and records there. It does not
follow from the words alone.

Give the labels independent random values, both probabilities at
least a fixed $\beta>0$. Write $w_x$ for the probability that a
random orientation satisfies the whole word of $x$. Take any
$C^{-1/2}\le\rho_i\le1$ and use natural logarithms. Put
$$
 M_*=\sum_i\rho_i,\qquad
 W_*=\sum_i\sum_{x\in B_i}\min(\rho_i w_x,1/C).
$$
We can drop classes before choosing the weights.

**Theorem.** For fixed $\eta>0,K,\beta$ there exist constants
$\delta,c>0$ such that for sufficiently large $C$,
$$
 \boxed{\quad M_*\ge\eta C/\log C,\quad W_*\ge(1-\delta)M_*
                  \quad\Longrightarrow\quad \Gamma\ge c M_* .\quad}       \tag{2}
$$
There is no assumption that the words in a class form a partition.
No bound on their lengths or on label multiplicities is needed.
The proof uses constants depending only on the three fixed parameters.

**At Ramsey order.** For classes of sizes $m_i\ge\sqrt C$ take
$\rho_i=m_i/C$. A pool of $b=\Omega(C^2/\log C)$ users then has
$M_*=b/C$. This includes positive density at order greater than the
triangle-free Ramsey order by [Ramsey growth](RankLoss.md), after
discarding smaller classes if there are $O(C)$ classes. With fair
bits the test is simply
$$
            \frac1b\sum_i\sum_{x\in B_i}
                     \min(1,m_i2^{-|S_x|})\ge 1-\delta .          \tag{3}
$$
Thus resistance with $\Gamma=o(C/\log C)$ forces a positive
fraction of users to prescribe **more** than $\log_2 m_i$ bits,
even if the other users have arbitrary overlaps. Indeed a fraction
at least $\delta/2$ must have $m_i w_x<1-\delta/2$. The strict
gap applies separately to every dense subpool. For the full trees
of SharedQueries take $\rho_i=2^{h_i}/C$ with $h_i$ the minimum
depth. The fair word weights sum to one per tree with no clipping
when $2^{h_i}\ge\sqrt C$. With smaller minimum depth one may
instead discard such trees when there are $O(C)$ of them and
the remaining mass hypothesis still holds.

## 2. Independent thinning and two ways to win immediately

Use $l=\log C$. We prove (2) by contradiction along a sequence
with $W_*\ge(1-o(1))M_*$ and $\Gamma=o(M_*)$. This sequence would
exist if no uniform constants worked, by taking $\delta,c$ tending
to zero and $C$ arbitrarily large.

Independently retain each class with probability $\rho_i$ and,
within it, each user by an independent coin chosen so its total
probability of retention and orientation agreement is
$\min(\rho_i w_x,1/C)$. The coins are independent of the orientation.
We can further thin to make the total of these probabilities
$\min(W_*,M_*)$.

We will use this elementary extraction repeatedly. From disjoint
groups of users, using disjoint classes between groups, suppose
every subcollection saves at least one per group in the objective
of $\Gamma$ before testing graph edges. Drop groups with internal
edges. If the remaining count is $V$ and at most $E$ graph edges
join them, random ordering on the groups and Cauchy give
$$
                 \Gamma\ge
        \frac{(\mathbb E V)^2}{\mathbb E V+2\mathbb E E}.          \tag{4}
$$
Indeed the graph on the groups has independence at least
$V^2/(V+2E)$, using zero when empty. In particular for
$\mathbb E E=O(M_*)$ resistance implies $\mathbb E V=o(M_*)$.
Several groups in the same class are also allowed when their
savings add, since a class is charged only once.

Under a full orientation, pair off agreeing retained users within
each class. Any subcollection saves at least one per pair. On an
original edge the users belong to distinct classes and either
prescribe opposite values or have disjoint lists. Thus the joint
probability is bounded by the product. If the individual probabilities
are at most $2/C$ with sum $O(M_*)$, the degree bound gives
$O(M_*)$ expected edges. By (4) the expected number of agreeing
users beyond the first per retained class is $o(M_*)$ (at most
twice the pair count).

Consequently the chosen probabilities total $(1+o(1))M_*$ and
only $o(M_*)$ of this total can come from words of length below
$a l$, where $a=1/(3\log(1/\beta))$. Indeed for those users
$\rho_i w_x\ge C^{-1/2}C^{-1/3}$, so we could double their
thinned probabilities while staying below $2/C$ and within the
available probabilities. Any nonnegligible increase would force
many pairs. Also words of length above $A l$ for
$A=3/(-\log(1-\beta))$ contribute at most $M_* C^{-2}$ because
each class has at most $C$ users. Drop both tails.

For the remaining retained classes and users, let $N_i$ count
words agreeing with a full orientation, counting zero for dropped
classes. In sums marked with a prime include only retained classes.
The preceding argument and the surviving total give
$$
          \mathbb E\sum_i' |N_i-1|=o(M_*).                         \tag{5}
$$
Indeed the positive deviations are bounded by the pairs, and the
expected sum before subtracting one per class is $M_*-o(M_*)$.

## 3. Free enough labels to force sharing

Independently free each label with probability $p=\lambda/l$,
and orient all other labels as before. Here $\lambda$ is a large
**fixed** constant. A live user is retained and agrees on every
fixed label. For an individual word with bit probabilities $b_f$,
its former probability of full agreement and retention is multiplied
by
$$
                    \prod_{f\in S_x}(1+p(1/b_f-1)).
$$
This lies between $\exp(a\beta\lambda/2)$ and
$J=\exp(A\lambda/\beta)$ for large $C$. Choose $\lambda$ so the
lower bound exceeds $10+4K\lambda/\eta$. Write $t_i$ for live
counts. We have
$$
 \mathbb E\sum_i' t_i\ge(9+4K\lambda/\eta)M_*,
 \qquad \mathbb E\#\{\text{free labels}\}\le K\lambda M_*/\eta .  \tag{6}
$$

**Original edges.** Individual live probabilities are at most
$J/C$ and sum to $O(M_*)$. At an edge all shared bits must be
free. Compared with the product of live probabilities, each
shared bit contributes a factor at most $p/\beta^2$. Thus the
expected edge count among live users is $O(M_*)$, and among
those sharing at least one label it is $o(M_*)$.

**Exact partitions in the restriction.** We show that all but
$o(M_*)$ expected live users lie in retained classes whose live
words partition the entire free cube. A partition here means
exactly one word agrees at each completion. For technical clarity
we only need the following fixed-error version: we may keep bounded
classes of this kind while losing at most $M_*$ expected users.

Conditional on a user being live, its free indicators on its
requested labels are independent with probabilities at most
$p/\beta$. Let $B$ be a large fixed integer. The expected number
$U$ of live users requesting more than $B$ free labels is at most
$$
     \mathbb E U\le J M_* (e A\lambda/(\beta B))^B .                \tag{7}
$$
This follows by a union bound on $B$ free labels. In a retained
class let $e_i$ be the conditional mean of $|N_i-1|$ on completing
the free bits independently, given the restriction and retention.
Its sum has expectation $o(M_*)$ by (5). Each live word requesting
at most $B$ free labels has conditional mass at least $\beta^B$,
so there are at most $\beta^{-B}(1+e_i)$ such words in that class.
Drop all classes containing a longer live word. The expected loss
is at most $(1+\beta^{-B})\mathbb E U+o(M_*)$, arbitrarily small
relative to $M_*$ by choosing $B$ sufficiently large.

Of those left, drop classes with $e_i>1$ at expected cost
$o(M_*)$. Each remaining class has at most $P=\lceil2\beta^{-B}\rceil$
words. If it is not an exact partition, the defect occurs on an
assignment to at most $BP$ free bits, so $e_i\ge\beta^{BP}$.
Dropping these costs $o(M_*)$ as well. This proves the fixed-error
claim, and taking an arbitrarily small fixed error proves the
assertion about nonpartitions. The constants can be very small.
The argument uses no uniformity in a growing $B$.

## 4. From partitions to independent groups

For each kept class let $F_i$ be the free labels occurring in
its live words. If $|F_i|<t_i-1$, taking all its live users saves
at least one, even when paying for every label in $F_i$. Use
each such class as a separate group.

On the other kept classes, join two when $F_i,F_j$ intersect
and take any maximal matching. Unmatched classes have disjoint
label sets. Their total live count is at most the retained class
count plus the number of free labels. By (6) and the fixed-error
bound the first groups and matched pairs together contain
$\Omega(M_*)$ expected users. Since each uses at most $2P$
users there are $\Omega(M_*)$ expected groups and pairs.

**Shared-bit lemma.** Two exact partitions using a common bit
have a completion at which the two selected words share some
requested bit. In fact evaluate the two partitions first on
independent random completions, then on a single common one.
For any two words with disjoint requested sets, their joint
probability is identical in both experiments. Summing over
such pairs, the probability of intersection is identical too.
It is positive in the independent experiment since both use
the common bit. This proof permits inconsistent assignments
between the two words witnessing the original overlap.

In each matched pair separately take such a completion and a
shared requested bit $f$. Reverse just $f$. Both selected words
must change, and each new word must also request $f$, since
otherwise it already held at the first completion. These four
distinct users request opposite values only on $f$ **within**
the group. Different pairs, however, must use the same completion
to justify a simultaneous saving.

Accordingly draw **one** fresh completion of the free bits for
all pairs. Each pair has probability at least $\beta^{2BP}$ of
seeing an intersection since it depends on at most $2BP$ bits.
Keep the successful pairs and use the four users obtained by the
single flip for each. All requests outside the group's flipped
bit agree with the same completion. Within any subcollection
of these quartets and the earlier whole-class groups, pay all
free labels of the whole-class groups and the one flipped label
of each quartet. This covers every disagreement, including those
between different groups. Each quartet costs at most three
against four users.

There are still $\Omega(M_*)$ expected groups. Whole-class groups
have no internal edges. Every internal edge of a quartet shares
the flipped label, so section 3 bounds the expected number of
groups spoiled internally by $o(M_*)$. All remaining graph edges
cost $O(M_*)$ in expectation. Apply (4) for the contradiction.
This proves (2).

## 5. Only surviving conflicts need an edge bill

There is a version allowing same-value adjacency. For an edge
$xy$ put $u_{xy}$ equal to the number of common labels requested
with equal values. Replace the nonadjacency assumption by
$$
         \sum_{xy\ {\rm edge}} (1+u_{xy})\beta^{-u_{xy}}
                          \le K' C^2 M_*                          \tag{7a}
$$
for fixed $K'$, allowing the constants in (2) to depend on $K'$.
In particular a uniform bound on agreements per edge suffices
when the number of users is $O(C M_*)$.

Indeed each equal label inflates joint probabilities relative to
products by at most $1/\beta$ both before and after freeing.
Individual probabilities are $O(1/C)$, so the edge bounds needed
in (4) persist. For internal edges of quartets we need a vanishing
bound. An edge with an opposite request still gains the factor
$p/\beta^2$. Otherwise an internal edge must share a free label
of equal value, since both users request the bit being flipped.
Conditional on both users being live, each such label is free with
probability at most $p/\beta$. A union bound over the $u_{xy}$
choices gives $O(pM_*)$ expected internal edges using (7a).
In this version replace the stronger estimate on all edges sharing
a label in section 3 by this estimate on internal edges.

**Which graph to use in (1).** For the actual completion one may
use a smaller graph on users than the entire original induced graph.
Keep every bare user edge. For a user edge $xy$ keep it also if
it has a common tip in $R\cup T$ outside
$$
       Z\cup U_x\cup U_y\cup D_x\cup D_y\cup P_x\cup P_y ,
$$
where $U,D,P$ denote ordinary omissions on the two shores and
paid points as in SharedCompletion. Finally, for every triangle
of users keep **one** of its edges. These choices may minimize
(7a). Use original independent classes as before.

To verify (1) with this graph, clear all ordinary disagreements
among the chosen users by moving their charged $R'$ points
from ordinary omissions to payments as in SupportScales (1).
Complete $T-\bigcup D_x$ into $R$. The return bound on the
ordinary omissions is unchanged since it involves only records
and the completion. All points in the displayed union are absent
from the final insertion, including ordinary omissions moved to
payments. A forbidden clique with one user is blocked by its
local cover, one with two users would force a kept edge, and one
with three would contain a projected edge. Thus the same counting
proof applies. In particular many shared omitted tips alone
do not require an exponential charge.

## 6. What the gap buys

For instance, arbitrary exact partitions into equal-length words
have $m_i=2^{|S_x|}$, so (3) holds with equality at one, with no
read-once requirement. Even the partition hypothesis is dispensable.
For classes of size $2^h$ all users could repeat the same word
of length $h$. They still pass (3), now by the overlap case of
section 2. Both examples require the graph and payment hypotheses
to give (1).

For the [free pairs application](SharedQueries.md#5-a-direct-cap-contradiction-for-free-choices),
one gets $e\ge\Gamma$ directly. If there are $C-e$ disjoint
freely interchangeable pairs outside the users, reserve at most
one exceptional pair per class. Require every forbidden clique
using one user and otherwise just pair vertices to meet its
exception or a requested endpoint. On an independent $X$ omit
the exceptional pairs for used classes and the pairs requested
both ways. Choose one unrequested endpoint on every remaining
pair. These choices join $X$ safely and give the bound by counting.
Under (2) this rules out $e=o(C/\log C)$.

For general prescribed completion, small $H_T+d$ forces a strict
shortfall in the clipped weight test for **every** allowed product
distribution. This leaves systems with genuinely longer or more
uneven requests, heavy agreement on surviving conflicts, or several payments per
class. We have not shown that a first failure supplies a passing
assignment, nor that a large comparative payment automatically
increases the order at the same cap.

[Checks](orientation_gap.py) test the restriction, joint laws,
partition lemma and simultaneous accounting.
