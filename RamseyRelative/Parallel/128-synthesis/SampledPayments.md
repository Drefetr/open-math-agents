# A common copy sample against a prescribed maximum

Fix the recipient maximum $R$ **before** choosing the inserting
sets. A small comparative payment need not imply a cheap exchange
for an arbitrary group of users. We use a single graph construction
to force many groups for which it does. Two different kinds of
payment must then coexist inside each group.

The argument uses the internal [mixed conflict estimate](MixedConflicts.md),
with its rank parameter changed for each proposed deletion. No
independence estimate from a preprint is used.

## 1. The order alternative

Work in one four-clique-free graph $G$ of safe rank $C$, order
$n\ge M(C)$, where $M$ is triangle-free Ramsey order. Safety
excludes original triangles and bare edges unless another host
is named. Fix any maximum $R$. Write $p(Y)$ for the least
number of points to remove from $R$ to admit an originally
safe $Y$ disjoint from it. Put
$$
             g=\log C/\log\log C,\qquad L=\exp(cg^{1/4}),\qquad L_*=\exp(c\sqrt g)
$$
for a sufficiently small fixed $c>0$. The claims are for
sufficiently large $C$. Fix any constant positive-density pool
of outsiders. There is a sample $X$ of $m=\lceil CL\rceil$
members of the pool with the following guarantee.

For **every** further deletion $B$ outside $R$, start with
the available labels $X-B$. Whenever the remaining menu $I$
has more than $C+|B|$ labels, one of the following occurs.

* Deleting $R\cup B$ and doubling all labels of $I$ by independent
  twins gains order at cap $C$.
* There is an intrinsically safe $T$ of $G-(R\cup B)$ with
  $Y=T\cap I$, $s=|Y|>d=C-|T|$, and
  $p(Y)-s-d>s$ and $p(Y)>3s$.
* There is an intrinsic selection as above with $s>d$, $p(Y)\le 3s$ and the structure
  in §2. In particular
  $$
                       \Omega(g)\le s<C/L_*.                        \tag{1}
  $$

In the last case remove $Y$ from the **menu only** and repeat.
Thus at maximum order, unless the second alternative occurs,
disjoint groups of the third type cover all but at most $C+|B|$
available labels. The selections themselves need not be disjoint.
The same sample works even if $B$ depends on the sample. At $B$
empty this covers a $1-o(1)$ fraction of it.

Indeed the doubled graph is four-clique-free, and a safe set
projects to an intrinsically safe set since triangles lift and
bare edges have no possible new tip. An excess gives $s>d$.
If $p(Y)>3s$ we obtain the second alternative. In a maximum-order
graph the first alternative is impossible. All comparisons here
are inside the one graph. A large payment against $R$ remains
a comparison, without an automatic gain.

## 2. What an inexpensive group must look like

In fact the following applies to **every** nonempty safe
$Y\subseteq X$ with $p(Y)\le3s$, $s=|Y|$. Fix any $A\subseteq R$
of size at most $3s$ with $(R-A)\cup Y$ safe. Let
$$
  H=\{v\in R: |N_G(v)\cap Y|\ge g^{5/6}\},\qquad P=A-H .
$$
Then simultaneously

1. All but $O(s/g^{1/6})$ members of $Y$ have $\Omega(g)$
   disjoint original blockers on $R$ meeting $H\cap A$, per member.
   Thus each of those users has $\Omega(g)$ distinct neighbours
   in $H\cap A$.
2. Even after paying **all** of $H$, fewer than $s/3$ of the
   users can remain together with $R-H$. In fact this holds
   for every deletion $D\subseteq R$ contained in the neighbourhood of any at most $s/g^{4/5}$
   members of $X$.
3. There are more than $s/3$ original crossing forbidden cliques
   in $(R-H)\cup Y$ with pairwise disjoint **user parts**.
   Each has a point of $P$. Assign each such clique any one of
   its points of $P$. More than $s/(3g^{5/6})$ different points
   are used. One can also keep more than $s/(6g^{5/6})$ cliques
   disjoint on their entire vertex sets.

For the first assertion use the [exterior blocker lemma](ExteriorPacking.md#2-how-many-outsiders-have-the-lists)
to take the sample from outsiders with $u=\lfloor c_0g\rfloor$
disjoint blockers on $R$ each, dropping also outsiders with
more than $K\log C$ neighbours in $R$. Here $c_0>0$ is sufficiently
small and $K$ sufficiently large. The first exclusion costs
$o(n)$ and the second at most $C^2/(K\log C)$ by the degree
bound. We used $n=\Omega(C^2/\log C)$ as in that lemma.
A fixed positive fraction remains. Every one of the $u$ blockers
must meet $A$, proving $s\ge u/3$. Across users at most
$3s g^{5/6}$ of these incidences need use $P$. This proves 1.

To see why 2 applies to $H$, sample
$\lceil 3s\log g/g^{5/6}\rceil$ users with replacement.
A point of $H$ is missed with probability at most $g^{-3}$.
Add one user per missed point in an outcome with at most
$Ks\log C/g^3$ misses, since $|H|\le Ks\log C$. The total is at most $s/g^{4/5}$ for large $C$,
using $s\ge u/3$. This only certifies a short description of
the deletion. It does not replace any user in $Y$.

For 3 project all remaining conflicts onto $Y$. Their transversal
number exceeds $2s/3$ by 2. A maximal packing of disjoint
projections has more than $s/3$ members since each uses at most
two users. Each actual witness meets $P$ by compatibility with
$R-A$, and any point there sees fewer than $g^{5/6}$ users.
Every point of $R-H$ has the same low load, including those
outside $A$. Greedily keeping one clique discards fewer than
$2g^{5/6}$ of the packed cliques including itself. This proves 3.

In particular, in a proposal using [shared payments](SharedCompletion.md)
one can put all neighbours of a few users into the common bill
for free in this test. The obstruction uses the remaining actual
cliques. These may be different from the initially chosen
nominations. Here sharing is measured within the group on
**one** selection, and by adjacency, not just disagreement in
the prescription.

## 3. Why the sample works

Write $U$ for the remaining positive-density pool in §2. Draw
$X$ uniformly without replacement from $U$. For $D\subseteq R$
consider the family
$$
               \mathcal I_D=\{Y\subseteq U:(R-D)\cup Y
                                      \text{ is safe}\}.
$$
Its rank is at most $|D|$. Delete the points not individually
admissible. On the remaining domain $V_D$ the family is described
by lists of pairs and triples which are cliques of $G$. These
include pairs forming a triangle with a retained point of $R$.
Every individually admissible outsider sees $D$ by maximality of
$R$, so $|V_D|\le C|D|$.

**Fixed deletion estimate.** Put $w=\sqrt g$. Use either of the two parameter pairs
$$
          (a,z)=(3s,w)\quad\text{or}\quad
          (\lceil s g^{2/9}\rceil,g^{1/4}).
$$
There are absolute
constants $\eta,\gamma>0$ such that for large $C$, all $1\le s\le C$
and each fixed $D$ with $|D|\le a$,
$$
 \Pr\big(\exists Y\subseteq X,\ Y\in\mathcal I_D,\
                   |Y|\ge s/3\big)\le \exp(-\gamma sz).            \tag{2}
$$
We take $c$ sufficiently small relative to $\eta,\gamma$.
We give the details since using rank $C$ for every $D$ here
would lose the small groups.

We can assume $V_D$ nonempty.
Reduce the candidate domain to order at most
$N_*=sC\exp(-\eta z)$ by a deterministic recording procedure
for each feasible set. If $a<C^{1/4}$ the domain is already
small. Indeed every independent subset belongs to $\mathcal I_D$
after the individual test. The elementary clique versus
independence recursion gives $|V_D|<\binom{a+3}3$, which suffices.

Otherwise $\log a/\log\log a=\Theta(g)$. At every candidate
order above $N_*$ we have order at least $a^{3/2}$, since
$a\le 2s g^{2/9}$ and $s\le C$. Use the pair and triangle
procedure of [MixedConflicts §4](MixedConflicts.md#4-one-sample-with-simultaneous-conditional-witnesses)
at **rank bound $a$**, on these projected lists. In a phase
starting at order $N_0$ it records $O(a/w)$ selected points
before at least halving the order or reaching $N_*$.

For completeness set $h=\lceil\kappa N_0w/a\rceil$ for sufficiently
small fixed $\kappa$. At order above half, either a listed pair
degree reaches $h$, or one can list $2N_0h^2$ constraint triples
of pair multiplicity at most $h$. Otherwise saturate a maximal
such triple collection and add all saturated pairs to the
constraint pairs. This uses at most $7N_0h$ pairs and leaves
at most $2N_0h^2$ uncovered triples, contradicting
[the mixed bound](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover)
at rank $a$. Adding pairs only decreases the feasible rank.
Use also an auxiliary graph of pairs excluded by earlier
recorded vertices. Inspect a high-degree vertex of either pair
graph first. If selected, record it and discard it with those
neighbours. Otherwise discard it alone. When both maximum
degrees are below $h$, at most $N_0h^2/2$ listed triples meet
an auxiliary edge. Inspect a vertex in at least $h^2$ remaining
triples. If selected, record it and add the opposite pairs to
the auxiliary graph. Discard the inspected vertex either way.
Each such addition inserts at least $h^2$ new edges while
keeping maximum degree below $2h$. At most $2N_0h$ insertions
are possible by counting at first endpoint deletion including
the final clearing. Thus at most $3N_0/h$ points are recorded.
Fix all tie breaks. The unordered record determines the last
domain by replay, resetting the auxiliary graph each phase.


The number of phases is at most $O(\eta z+\log g)$ since
$|V_D|\le aC$. Therefore the record size is at most
$O(a(\eta z+\log g)/w)\le s/32$, taking $\eta$ small first.
In the second regime $2/9+1/4<1/2$.

For a fixed record of size $i$ condition on its inclusion in
the sample. The other sample points are uniform off the record.
Putting $N=|U|$ and $q=\lceil s/4\rceil$, the failure probability
is at most
$$
 \sum_{i\le s/32}\binom{|V_D|}{i}(m/N)^i
                 \binom mq(2N_*/N)^q .
$$
Indeed at least $q$ unrecorded selected points must fall in the
final domain. The sum of the record factors has logarithm at
most $(s/32)(cz+O(\log g))+O(s)$ by
$m|V_D|/N=O(aL\log C)$ and the elementary binomial bound.
The last factor has logarithm at most
$q[-\eta z+cz+O(\log g)]$. This gives (2), for example with
$\gamma=\eta/10$ and $c<\eta/1000$.

In the first regime sum (2) over $s\ge C/L_*$ and all $D$ of
size at most $3s$. There are at most
$\exp(3s\log(eC/s)+O(s))$ choices per size parameter, so the
sum is $o(1)$. This proves the upper bound in (1).
In the second regime it suffices by monotonicity to pay the
entire $R$-neighbourhood of a list of at most $s/g^{4/5}$
users. Its size is at most $Ks\log C/g^{4/5}\le a$.
Even allowing the list to come from all of $U$, the log count
is $O(s\log C/g^{4/5})=o(sg^{1/4})$. Here $n=O(C^2)$ by
the degree bound and greedy independence. Summing (2) over
these lists and all $s\ge1$ again costs $o(1)$. This proves 2
on the very same sample. The two regime estimates use the
same constant $c$.

## 4. A graph-wide consequence and scope

At maximum order suppose no intrinsically safe $T$ in $G-R$
has $Y\subseteq T$ with $s=|Y|>C-|T|$ and $p(Y)>3s$.
Then **all but $o(n)$ outsiders can be partitioned into groups**
obeying (1) and §2, each with such an intrinsic $T$ witnessing
$s>C-|T|$. Here the short-list assertion in §2 need only
use lists from that group. Indeed take a maximal packing of
these groups. If a positive fraction were left along a sequence,
apply §1 to that fraction with $B$ empty. In fact require
$s=C-|T|+1$ in this packing. Trim any excess batch to this
size before keeping it. The hypothesis applies afresh to the
trimmed subset and §2 holds for every cheap subset of the sample.
The constants in (1)
and the heavy-load conclusion can be fixed independently of
the fraction. The blocker constant is absolute, and the fixed
degree cutoff multiplier $K$ affects only how large $C$ must
be in the sampling and short-description estimates.

There is also a restriction on **every** intrinsic selection
$T$ of $G-R$ with $d=C-|T|<C/2$. Each $x\in T$ has
$p(\{x\})\le3(d+1)$ by extending $x$ inside $T$ to $d+1$
points and using monotonicity. In particular the union of all
such selections with $3(d+1)<u$ has order $O(n/g)$ by the
exterior blocker lemma. Their deficits need not be small enough
to force this last restriction on the packed groups.

In particular, across these groups each bank point can be used
as a heavy point in at most $C/g^{5/6}$ groups, by disjointness
and the degree bound. Also the light witnesses with disjoint
user parts can be packed on **the whole graph** with disjoint
user parts in number at least $(n-o(n))/3$. A point can have
different loads in different groups. No global disjointness of
the bank parts or common choice of $T$ across groups follows.

The structural test applies to the active groups produced by
doubling, not to arbitrary unrelated near-maxima. For example,
if for a chosen sample every cheap group has a subset of at
least a third that fits after paying just its heavily used
points, alternative three is impossible. One must then obtain
a positive comparative payment as in alternative two or an
actual order gain. This does not yet convert alternative two
into an order gain, nor exclude the simultaneous presence of
the heavy contacts and the remaining light witnesses. The
exchange test of [TipExchanges](TipExchanges.md) would still
need to overcome those witnesses if using that return.

[Finite checks](sampled_payments.py) test the projections,
packing deductions, copy alternative and the recording procedure.
The uniform asymptotic estimates are paper proofs.
