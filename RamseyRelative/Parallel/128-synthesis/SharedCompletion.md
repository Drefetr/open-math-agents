# Sharing the cost of failed completion clauses

The [prescribed completion](PrescribedCompletion.md) can work even
when **every** outsider fails its local test. A point of the prescribed
maximum can be paid for just once across many failures. The issue is
that candidates sharing a payment may make incompatible requests
elsewhere. Sample an independent group **inside each payment class**
before selecting across classes. This removes the correlation loss
for every conflicting pair.

At Ramsey order, resistance at a fixed maximum requires a logarithmic
cost combining the number of points paid for and the cost of
coordinating their users. Section 4 separates the two completion tests
on an infinite family with an actual maximum and bounded second
deficit.

## 1. A joint price with exceptions

Use a four-clique-free graph of safe rank $C$, an arbitrary maximum
$R$, and a disjoint safe $T$ of deficit $d=C-|T|$. Safety excludes
original bare edges and triangles. As in PrescribedCompletion, put
$$
 p(Y)=C-\max\{|A|:A\subseteq R,\ A\cup Y\text{ safe}\},
 \qquad H_T=\max_{Y\subseteq T}(p(Y)-|Y|-d).
$$
Do the same greedy cleaning. While one $t\in T$ has two disjoint
blockers on the remaining part of $R$, remove their points. Blockers
are bare neighbours or opposite pairs of triangles. The removed set
$Z$ has size at most $4(H_T+d)$ by pricing the set of owners.
On $R'=R-Z$ every nonempty blocker family of a $t$ has a common
point by triangle-freeness of the link.

For any set $B$ of outsiders prescribe the following data per $x$.

* A paid set $P_x\subseteq R'\cap N(x)$, and ordinary omissions
  $U_x\subseteq (R'-P_x)\cap N(x)$ and $D_x\subseteq T\cap N(x)$.
  Together they hit all blockers of $x$ on $R'\cup T$.
* From each $r\in U_x$ having a blocker on $T$, record one whole
  such blocker. From each $t\in D_x$ having blockers on $R'$,
  record one common point of them. Their union $W_x$ must avoid
  $O_x=U_x\cup D_x$. It may meet $P_x$.

All choices are local. In particular a candidate can pay the $R'$
ends of all doubly omitted nominated edges in the earlier test.
When some omitted points have no blockers there is nothing to record.

Form $F$ on $B$ with original edges and all pairs $x,y$ with
$W_x\cap O_y\ne\varnothing$ in either direction. For $b=|B|$,
$$
                    2e(F)\le Cb+6C^3.                             \tag{1}
$$
Indeed $\sum_x |W_x|\le\sum_x(2|U_x|+|D_x|)\le3C^2$ and each
recorded target belongs to at most $C$ ordinary omission sets by
neighbourhood safety.

For **any** independent $X$ in $F$, take unions $P,U,D$ of the
corresponding lists, $Y=T-D$, and complete $Y$ with a largest
possible $A\subseteq R$. Then
$$
 \boxed{\quad p(Y)-|Y|-d\ \ge\ |X|-|P|-2d-|Z| .\quad}             \tag{2}
$$
Indeed $(A\cap U)\cup T$ is safe. A blocker on $T$ for a point of
$A\cap U$ would have a recorded instance inside $Y$, impossible.
A triangle using two points of $A\cap U$ and a $t\in T$ must have
$t\in D$, so the recorded common point belongs to $U$, also
impossible. Consequently $|A\cap U|\le d$. The set
$Y\cup(A-(Z\cup U\cup P))\cup X$ is safe by the local covers and
independence. Counting gives (2) even if one request pays a point
that another omits ordinarily.

## 2. Sampling shared payments

For each used $r$ let $B_r=\{x:r\in P_x\}$. Fix a distribution
on independent subsets of $F[B_r]$ with inclusion probabilities
$a_{rx}>0$ for its users. Choose activation probabilities
$0<\pi_r\le1$. Put
$$
 \theta_x=\prod_{r\in P_x}\pi_r a_{rx},\qquad
 J=\sum_{x\in B}\theta_x^{-1},\qquad L=\sum_r\pi_r .
$$
Empty products are one. Then for $b>0$
$$
 \boxed{\qquad \frac{b^2}{J+2e(F)}-L
          \ \le\ H_T+2d+|Z|\ \le\ 5H_T+6d .\qquad}                \tag{3}
$$

Independently for each $r$ activate it with probability $\pi_r$
and if active draw from its distribution. Keep $x$ if it belongs
to the draw for every required point. Its survival probability is
$\theta_x$. For **adjacent** $x,y$ in $F$ the joint probability
is at most $\theta_x\theta_y$. It is zero when they share a
payment, and exactly the product otherwise.

Give each survivor weight $w_x=1/\theta_x$ and all others zero.
Write $W=\sum_x w_x$ and
$Q=\sum_x w_x^2+2\sum_{xy\in F} w_xw_y$.
The survivors contain an independent set of size at least
$W^2/Q$ (zero if empty). Indeed give them independent exponential
clocks of rates $w_x$ and keep the earliest in each closed
neighbourhood, meaning every vertex beating all its neighbours.
The expected count is $\sum_x w_x/\sum_{y\in N_F[x]}w_y$
over positive weights. Apply Cauchy. Now $\mathbb E W=b$ and
$\mathbb E Q\le J+2e(F)$. A second Cauchy bound gives expected
independence at least the fraction in (3). The union of payments
for any retained set costs at most the number activated, of
expectation $L$. Apply (2) in the same outcome. This argument
allows unequal loads and many shared points on one pair of users.

## 3. Consequences at a least failure

Suppose $n>M(C)$ at the least failing cap, where $M$ is the
triangle-free Ramsey order, and $d=o(C/\log^2 C)$. Such a $T$
exists outside any given maximum by deleting it and applying
smaller-cap comparison as in
[PrescribedCompletion, §4](PrescribedCompletion.md).
Use natural logs and set $\pi_r=(\log C)^{-3}$. Define
$$
     I_x=3|P_x|\log\log C+\sum_{r\in P_x}\log(1/a_{rx}).
$$
If a fixed positive fraction of the graph has choices with
$$
                    I_x\le\log C-2\log\log C,                     \tag{4}
$$
then $H_T=\Omega(C/\log^2 C)$. In fact restrict to these choices
and restrict the distributions by intersection. Now
$J\le b C/\log^2 C$, $L\le C/\log^3 C$, and
$b=\Omega(C^2/\log C)$ by [Ramsey growth](RankLoss.md).
Use (1) and (3).

In particular suppose $H_T=o(C/\log^2 C)$. For **every** given
positive-density collection of local choices and distributions,
all but $o(n)$ violate (4). Thus the average cost is at least
$(1-o(1))\log C$. For example choose uniform colour classes in
proper colourings of each $F[B_r]$, giving $1/a_{rx}=\chi(F[B_r])$
with optimal colourings. Even fractional colourings work by
normalizing their weights and using the resulting lower bounds
on inclusion probabilities. If these numbers are at most
$(\log C)^A$ throughout for fixed $A\ge0$, almost every user
must pay at least
$$
                   (1-o(1))\frac{\log C}{(3+A)\log\log C}
$$
points. With at most a fixed $k\ge1$ paid points instead, almost
every user must touch a class of chromatic number at least
$C^{1/k-o(1)}$. These quantifiers concern one simultaneous system
of choices. They do not combine best individual probabilities
from different distributions.

There is an explicit alternative for users grouped by a **common
nominated edge**. Instead of tokens $r$, use tokens $rt$ each
paying its $R'$ end. Fix common nominations and give each user
the tokens of its doubly omitted edges. Remove their $R'$ ends
from its ordinary omissions. The proof still holds as each token
costs at most one, and $L\le3C/\log^3 C$. Users of one token
are independent in $G$ by four-clique-freeness. For each such
class $B_e$, orient every nomination $f$ by a random bit allowing
ordinary omission on just one shore. Take users satisfying all
these instructions for their ordinary omissions. This is an
independent set in $F[B_e]$, since opposite requests along the
same nomination cannot both pass. For each $f$ take probabilities
proportional to the two counts $u_{ef},v_{ef}$ of users requesting
its respective ends, skipping an unused bit. No user requests
both. The sum over the class of $\log(1/a_{ex})$ is exactly
$$
       \sum_f \big((u_{ef}+v_{ef})\log(u_{ef}+v_{ef})
                 -u_{ef}\log u_{ef}-v_{ef}\log v_{ef}\big),
$$
using independent bits and $0\log0=0$. Thus a small total
violation count must be accompanied by large entropy of **other**
disagreements inside the common tip classes. Assignments across
distinct tokens are sampled independently, even for the same bit.

## 4. A separation with every outsider failing

For each $m\ge1$ use $m$ independent outsiders $X$. Start with the
path $0,\ldots,7$, add chords $04,37$, and join every outsider to
all eight points. Put even indices in $R$ and odd ones in $T$.
For each path edge $i,i+1$ add a private tip in the shore of $i$
joined to both ends. For even $i$ add a second such tip. For
each tip in $T$ add a private leaf in $R$. There are no other
core edges. This gives fifteen core points in $R$ and seven in $T$.

Add $m$ disjoint modules, reusing local indices in each. Use
a triangle on $1,3,5$ with a private leaf at each vertex,
respectively $4,0,2$. Put $0,1,2$ in $R$ and $3,4,5$ in $T$.
Every outsider sees all three leaves of every module. There are
no further edges. The graph is four-clique-free. Both shores
are safe. The core contributes at most fifteen in any safe
selection. Each odd path index in the core has a disjoint
triangle with its predecessor and a private tip, and each
remaining $T$ point has a private bare leaf edge. These seven
disjoint conflicts suffice. Each module contributes at most
three by its pendant edges, or at most two with any outsider
since all leaves are then forbidden. Thus $R$ is maximum at
$C=15+3m$ and $d=8$.

No cleaning is needed. The path edges of the core are forced
nominations. For odd owners their two opposite pairs have the
unique common predecessor, and for positive even owners the sole
reverse pair contains the predecessor. Additional nominations
from tips or leaves do not change the link on the eight points.
Consequently the old test requires alternating omissions down
the path, impossible with the two chords. Each outsider fails.

Pay point $0$ for every outsider. Omit the four odd core points
and the leaf $4$ of every module on $T$. Ordinarily omit the
leaves $0,2$ of every module on $R$. These cover the outsider
links and the recorded targets avoid all ordinary omissions.
The three leaves record their respective parents. Thus $F$ is
empty and one common payment suffices for $X$. Formula (2)
yields a payment at least $m-17$. In fact $Y$ contains $3,5$
in every module, forcing both of their leaves and the remaining
triangle vertex. The three core tips in $Y$ force their leaves
as well, so $p(Y)-|Y|-d\ge m-8$.

This family has linear order in $C$ and lies below Ramsey order
asymptotically. It shows a real separation of the tests. Neither
the large simultaneous price nor the remaining disagreement
condition proves an affordable order reduction.

[Checks](shared_completion.py) exercise the sampling estimate,
the common return and the separation.
