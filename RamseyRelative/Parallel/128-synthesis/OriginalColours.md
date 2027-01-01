# Genuine two-colour obstructions or a large comparative payment

[ThreeSets](ThreeSets.md) found cycles in every specified projection.
A fixed cycle could disappear when one recoloured a triangle. Here the
conclusion concerns **all colourings of the original cliques**, with
no choice of projections. The alternative is a large payment in the
sense of [ProtectedPayment](ProtectedPayment.md), now against a
prescribed maximum, using only a sublinear number of inserted points.

Use one four-clique-free graph of safe rank $C$ at the least failure
of comparison, of order $n>M(C)$. Here $M(j)$ is the triangle-free
Ramsey order at independence number $j$. A safe set contains no
original bare edge or triangle. A two-colouring means a partition
into two safe sets, throughout with the original conflicts frozen.

## 1. The result

Fix **any** maximum $R$. Write $c_R(Y)$ for the minimum number of
omissions from $R$ permitting the safe insertion of $Y$, and for
$Y\subseteq V$ with $V$ safe and disjoint from $R$ put
$$
               P_R(V,Y)=c_R(Y)-|Y|-(C-|V|).
$$
This subtracts both deficits since $R$ has deficit zero.

Fix $\eta>0$ and any exterior pool of size at least $\eta n$.
Let $t=\lfloor\log C/(32\log\log C)\rfloor$. For sufficiently large
$C$ we can choose $X$ in the pool with $m=|X|=\lfloor L/t\rfloor$
and the following properties. The scale $L$ can be taken as

* $\lambda C/\log C$ with $X$ independent, using the elementary
  omission bound and classical Ramsey growth,
* $\lambda C/\log\log C$ with $X$ independent, using in addition
  the independence estimate in §3,
* $\lambda C$ without imposing independence on $X$, using that
  same estimate.

The positive constant $\lambda$ can depend on $\eta$ and the version.
In every case each $x\in X$ has $t$ blockers on $R$, **all disjoint**
across the list. Each blocker is a bare neighbour or the two other
points of an original triangle. Thus $c_R(Y)\ge t|Y|$ for every
safe $Y\subseteq X$.

For **every** base $F$ outside $R\cup X$ with
$|F|\ge 2C-L/8$, and every $X'\subseteq X$ of size at least $m/2$,
one of the following holds.

1. $F\cup X'$ is not two-colourable.
2. Each two-colouring supplies a class $V$ with
   $Y=V\cap X'$ satisfying $P_R(V,Y)\ge L/8$.

In particular we can start with two disjoint safe sets of total
order $2C-o(L)$, choose $X$ avoiding them, and then delete **any**
$L/16$ base points and up to half the labels. Without the payment
all these remainders are genuinely insoluble. The original two
base colours can be changed arbitrarily. The allowed base deletion
is larger than the whole label set by a factor tending to infinity.
The obstruction at a full deletion budget has order strictly below
$2C$.

For the linear version either $X$ is itself a sublinear insoluble
instance, or a larger colour class of $X$ gives a **safe** $X'$ of
size at least $m/2$ to which both conclusions apply. In fact if
$X$ has no safe subset of that size it is already insoluble. The
independent versions never need this distinction.

## 2. The finite argument

For any disjoint safe classes $V_i$ partitioning $F\cup X'$ as
above, put $Y_i=V_i\cap X'$. With $b$ classes the exact lower bound is
$$
 \boxed{\quad\sum_{i=1}^b P_R(V_i,Y_i)
         \ \ge\ t|X'|+|F|-bC.\quad}                              \tag{1}
$$
Indeed each insertion must hit its reserved disjoint blockers.
Summing the deficits cancels the inserted population exactly.
For two classes the right side is at least
$(L-t)/2-L/8\ge L/4$ for large $C$. This proves the dichotomy.
It also shows that allowing arbitrary extra deletions of $u$ base
points and $v$ labels reduces the bound by precisely $u+tv$ when
starting from all labels. No disjointness between the two optimal
omission sets is assumed.

The two starting sets can be successive intrinsic maxima after
removing $R$ and then the first set. Each is safe originally.
Any positive deficit $d$ satisfies
$M(d)\le M(C)-M(C-d)<2C$ by smaller-cap comparison and disjoint
union. Thus $d=O(\sqrt{C\log C})$ by
[Ramsey growth](RankLoss.md). Excluding these sets from a prescribed
pool only changes the density constant. Conversely one can choose
the labels first and then the two sets, replacing $2C$ by $2C+m$.

## 3. A stronger price for cheap admissions

Here is the input permitting linear total reservation. Write $N_j$
for the number of outsiders of a safe set $D$ of deficit $a$ that
can enter after at most $j$ omissions. We use
[Davies, Dhawan, Methuku, Nguyen and Seo, Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5)
in the form $\alpha(Q)\ge c\sum_v\log(d_Q(v)+2)/(d_Q(v)+1)$
for four-clique-free graphs, with an absolute $c>0$.
The two stronger scales depend on this preprint.

Uniformly for $j\ge1$ and large $C$,
$$
 \boxed{\qquad N_j\le K\frac{C}{\log C}
               \left(a+512j^2 C^{1-1/(2j)}\right).\qquad}         \tag{2}
$$
This trades some exponent in [OmissionRecords, §1](OmissionRecords.md)
for a logarithmic improvement on the deficit term.

Here are the details. Set $N=N_j$, $s=(16j)^2$ and
$p_0=2s C^{-1/(2j)}$. If $p_0\ge1$, the independence estimate
on the entire graph gives $n=O(C^2/\log C)$ since every neighbourhood
is safe and degrees are at most $C$. This suffices. Otherwise fix
one request per outsider, trimmed to neighbours, and start their
weights at one. Process each point of $D$ once. If the weight of
its users is $W$, omit it with probability
$$
                 p=\max(p_0,\min(1,W/(C\sqrt s))).
$$
For $p=1$ change no weights. Otherwise repeatedly remove from
the users the current neighbours of a user having remaining
neighbour weight greater than $W/s$. There are at most $s$ such
classes. They are independent since all users lie in one
triangle-free link. On omission choose the remainder with
probability $1/2$ or any particular removed class with probability
$1/(2s)$, choosing nobody with unused probability. On retention
choose nobody. Zero unchosen users and divide each chosen user's
weight by its full selection probability. Nonusers do not change.

Conditional means are preserved. Positive terminal weight certifies
every requested omission and is at most $(2s/p_0)^j=\sqrt C$.
Expected omissions are at most $Cp_0+N/(16C)$ since the sum of
expected $W$ is at most $jN$. For the sum of weight products on
ordered edges, edges with at most one user preserve expectation.
Only the remainder can contribute internal edges when $p<1$.
Its conditional expected contribution is at most
$2W^2/(sp)\le2CW/\sqrt s$. The expected terminal sum is therefore
at most $9CN/8$.

Independently sample given the weights, using probabilities
$w_v/\sqrt C$. The expected order is $N/\sqrt C$ and expected
sum of degrees at most $9N/8$. Hence in expectation at least
$N/(2\sqrt C)$ sampled vertices have degree at most $4\sqrt C$.
Applying the cited bound on each outcome gives expected independence
at least $c' N\log C/C$. Any such independent set can accompany the
retained part of $D$, since no conflict uses two independent
outsiders. Its size is at most $a$ plus the actual omissions.
Thus $c'N\log C/C\le a+Cp_0+N/(16C)$. Absorb the final term
for large $C$, proving (2).

## 4. Reserving the blockers

Greedily choose one label at a time, removing its $t$ disjoint
blockers from the available part $D$ of $R$. The resulting deficit
$a$ never exceeds $2L$. If a candidate has no $t$ disjoint
blockers left, the union of a maximal disjoint list of them
hits every blocker. So this candidate is one of the $N_{2t}$
cheap admissions on $D$. This argument recomputes the available
blockers on the reduced set, always using original conflicts.

For the elementary version use
$N_{2t}\le4C(a+512(2t)^2 C^{1-1/(2t)})$ from OmissionRecords.
For the other two use (2). In both formulas the error inside
parentheses is $o(C/\log C)$ by the choice of $t$.
Since $n=\Omega(C^2/\log C)$, in each version the cheap candidates
number less than $\eta n/3$ if $\lambda$ is small enough.
Exclude earlier labels as well. In the independent versions
also exclude their neighbours, costing at most
$m(C+1)=O(\lambda C^2/\log C)$ for the middle scale and less
for the first. At the linear scale only the labels themselves
are excluded. Thus a next choice always exists until the
prescribed list is complete.

## 5. What the obstruction buys

In the absence of payments of size $L/8$ against $R$, the
independent versions force **genuine** insoluble sets on a common
base with disjoint lists of labels. One can repeat the construction on disjoint
label pools from the remaining exterior while a fixed positive
density remains. Against the same base and $R$, every such list
continues to obstruct after its own choice of permitted deletions.
The reserved points in $R$ can be reused between lists. For the
linear version each list either supplies a small insoluble set
itself or yields the obstruction with safe labels.

There is also full vertex disjointness at a smaller count. With
$R$ fixed one can obtain $\Omega(L^2/(C\log C))$ disjoint
instances in the absence of the payment. Indeed continue choosing
two new base sets and labels outside all earlier instances until
a sufficiently small constant times $L^2/\log C$ points have been
used. The deficit calculation in §2, now with that entire removal
bill plus $3C$, bounds the two new deficits together by $L/16$.
The pool remains of positive density. Each round consumes at most
$3C$ points, and the instances exclude $R$. This statement is
about disjoint vertex sets carrying actual conflicts. It does not
need disjoint external tips for marked pairs, since a marked pair
is not a forbidden clique.

The branch with a large payment is open. Even on the other branch,
a small insoluble set need not lower the safe rank of the complement.
For example attach a private leaf to each point of a pentagon.
The pentagon is not two-colourable. Deleting it leaves the rank
unchanged at five, by the five pendant edges and the five leaves. One cannot count a profit from insolubility alone. In
particular (1) by itself does not make cloning profitable. The
number of reserved points of $R$ is at least $tm$, greater than
the $(t-1)m$ extra copies obtainable by giving each label weight
$t$ after deleting $R$, even before accounting for payment slack.

[Checks](original_colours.py) test (1) under recolouring and deletions
and the sampling ledger on small controls.
