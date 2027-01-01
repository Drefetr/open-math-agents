# Inactive reuse requires other switches

[SafeWitnesses](SafeWitnesses.md) bounds active reuse and the number of banks allowing inactive use. Within one safe bank, even **maximum** rows and exact prices for every subset cannot bound the load of an inactive fixed point by a constant. There is nevertheless a price for concentration. After thinning the requests, only switches inactive at **both** ends can make up a shortage of fixed witnesses. They must do so on every sublist, with a logarithmic incidence cost. A family of trees attains both costs on the unthinned list.

## 1. Setup

Use one four-clique-free graph of safe rank $C$, with original bare edges and triangles forbidden. A row contains the fixed part $B$ and one alternative of each disjoint adjacent pair $(a_i,b_i)$. Assume every row is safe. Write $T$ for their union. Fix one safe bank $W$ outside $T$ with at most $A$ contacts in $T$ per point of $W$. For safe $X\subseteq W$, write $c_F(X)$ for the fewest omissions admitting $X$ on row $F$. Assume equality of these prices across all rows for $|X|\le q$, where $q\ge 2A+2$. These hypotheses hold on the common exterior in SafeWitnesses.

For larger $X$ use an upper bound $E$ on the difference between any two row prices on subsets of $W$. Under the net payment bound $H$ of [FixedWitnesses](FixedWitnesses.md#1-the-family-and-a-common-exterior) one can take $E=2(d+d_R+H)$ where $d$ is the row deficit and $R$ the comparison set disjoint from $T\cup W$. If equality holds throughout $W$, take $E=0$.

Choose $p$ distinct request indices. For each choose an edge $x_i y_i$ inside $W$ making a triangle with $a_i$, ordered so that $b_i$ sees $x_i$ alone. This ordering follows by the safe pair test and four-clique-freeness. Put
$$
 L_i=N(b_i)\cap N(x_i)\cap T,\quad
 V_i=(W-N(b_i))\cup\{x_i\}.
$$
Let $Z_i$ consist of the points in $B\cap L_i$ with no blocker on $V_i$. A blocker is a bare neighbour or a pair forming a triangle. This is the entire fixed menu of [SafeWitnesses, Section 1](SafeWitnesses.md#1-a-whole-selection-test-from-small-groups), not a preassignment. Call a switch silent on $W$ if neither end has a link edge in $W$.

## 2. A simultaneous shortage inequality

There is a sublist $I$ of size at least $p/(4A^2+4A+1)$ with the following property. For any $J\subseteq I$ let $e(J)$ count silent switches outside $J$ having **both** alternatives in $\bigcup_{i\in J}L_i$. Then
$$
 |J|\le\left|\bigcup_{i\in J} Z_i\right|+e(J)+
 \begin{cases}0 &(2A+2)|J|\le q,\\ E &\text{otherwise}.\end{cases}       \tag{1}
$$
The denominator can be replaced by one if the interference graph below has no edges.

**Thinning.** For each $i$, draw arrows to other requests $h$ whose $b_h$ sees $x_i$ or $y_i$. Also prepare these certificates.

* For each point of $(B\cap L_i)-Z_i$ choose a blocker on $V_i$.
* For each nonsilent outside switch with an end in $L_i$, fix a single link edge in $W$ of one of its alternatives. Here outside means different from $i$, and the chosen edge and alternative for a given switch are the same for all requests.

There are at most $A$ certificates per request since $|L_i|\le A$. Draw arrows from $i$ to all other $h$ whose $b_h$ sees a certificate point. Outdegree is at most $2A+2A^2$. Take an independent set of the undirected graph of arrows using the average degree bound. This is $I$.

**Testing a sublist.** Start $X$ with all $x_i,y_i$ for $i\in J$, adding the chosen fixed-point blockers. So far each $b_i$ sees only $x_i$ in $X$. In each switch outside $J$ select an alternative outside $\bigcup_{i\in J} L_i$ whenever possible. If both ends lie in the union and the switch is nonsilent, select its certified alternative and add its certificate edge to $X$. The two ends must occur in lists of **different** requests, since each $L_i$ is independent. Hence neither certificate point sees any $b_h$ for $h\in J$. Indeed one of those two requests differs from $h$ and would have drawn the forbidden arrow. This argument deals with the possible self-contact that prevents using a single request to clear an active switch. For the remaining doubly hit silent switches choose either end.

The group $X$ is safe since all its points are in $W$, and $|X|\le(2A+2)|J|$. Keep the outside choices fixed and write $F_0$ for the common part without positions in $J$. Each $b_i$ still sees only $x_i$ from $X$. In particular no $x_i$ occurs for two requests of $J$. On the row using $a_i$ the price is $c_{F_0}(X)+|J|$. On the row using $b_i$, start with minimum omissions on $F_0$. All certified fixed and moving points have already been forced out. Drop the fixed menu union and the chosen ends of the $e(J)$ silent switches if still present. This suffices. Each $b_ix_i$ is marked and no other selected $b_h$ sees $x_i$. Any remaining mixed triangle would need a point of $L_i$ that was just excluded. Comparing the costs proves (1).

## 3. How many alternatives must participate?

Put $f=|\bigcup_{i\in I}Z_i|$. For each $i$ let $d_i$ count silent switches with an alternative in $L_i$. None of these switches is itself a request, since each request has an internal edge. Orient all silent switches by independent fair coins and retain requests whose listed alternatives were all avoided. For the retained set $J$ one has $e(J)=0$. Thus
$$
                 \sum_{i\in I}2^{-d_i}\le f+E.                      \tag{2}
$$
The right side improves to $f$ if $(2A+2)(f+1)\le q$, by testing just $f+1$ survivors. With right side $b$ this gives mean incidence at least $\log_2(|I|/b)$ by convexity. In particular, if every request has the **same sole fixed option** and four times $A+1$ points can be tested, the mean is at least $\log_2 |I|$. Moreover at least $|I|-1-E$ distinct silent switches must be hit on both sides by (1).

With no silent switches, (1) and Hall give an assignment of distinct fixed points for all but at most $\lfloor E\rfloor$ members of $I$. With silent switches, their total count adds to that allowance. These statements concern menu availability and do not assume privately chosen witnesses in advance.

### Counting across near-maximum banks

This converts shortage into a resource counted by [InternalWitnesses](InternalWitnesses.md). For $r$ disjoint safe banks in the common exterior, let $d'$ bound their deficits and $d$ be the row deficit. Put $G=348\binom r3(d+3d'+H)$ with $H$ as in that paper. Choose one orientation throughout. For each bank $k$ let $I_k$ be **any** arrow-free sublist as above, with menu union of size $f_k$. Then
$
      \sum_{k=1}^r (|I_k|-f_k-E)_+\le 2l+rG.                        \tag{3}
$
Indeed each silent switch contributes at most one to (1) in its bank. A switch silent in three banks makes its $a$-endpoint miss all three internal tests. There are at most $G$ such switches by applying the finite theorem to the common row and all triples. The others each contribute at most twice. For example, if $r$ grows, $G+E=o(l)$ and each sublist contains at least $\eta l$ requests for fixed $\eta>0$, all but $o(r)$ banks require at least $\eta l/2$ different fixed options. The same argument assigns distinct options within each bank, losing in total at most $rE+2l+rG$ requests by Hall. It gives no cross-bank distinctness. The current thinning bound need not give linear sublists when $A$ grows.

## 4. A maximum-row control with unbounded inactive load

Let $m=2^h$, $h\ge1$, and take a full binary tree with $m$ leaves all at depth $h$. For each leaf $i$ introduce $a_i,b_i,x_i,y_i,p_i,t_i,r_i$. Add one common point $z$. At each internal node $v$ introduce two alternatives $c_{v,0},c_{v,1}$. Write $c_v(i)$ for the alternative pointing down the branch containing leaf $i$ when $v$ is a strict ancestor of $i$.

Install precisely the edges of the following triangles and the indicated extra edges:
$$
  a_i b_i t_i,\quad a_i b_i x_i,\quad a_i x_i y_i,\quad
  a_i x_i p_i,\quad b_i x_i z,\quad
  b_i x_i c_v(i)\quad(v\text{ above }i).
$$
The extra edges are $r_i y_i$ and $c_{v,0}c_{v,1}$. They are bare since no leaf uses both branches at a node. The displayed triangles are exhaustive. Indeed away from $x_i$ only the local $a_i b_i t_i$ triangles remain, and in the neighbourhood of $x_i$ there is the edge $a_i b_i$ with leaves at its ends. In particular there is no four-clique.

The fixed part is $z$ and all $p_i,t_i,r_i$. Switches are the leaf pairs $a_i,b_i$ and all internal node pairs. Every row is safe and has size $5m$. The bank $W$ consists of all $x_i,y_i$ and is safe. Each request $a_i,b_i,x_i,y_i$ has the **same unique** fixed option $z$. Indeed $B\cap L_i=\{z\}$ and $z$ sees just the independent $x$-points in the bank. The only other members of $L_i$ are the $h$ alternatives $c_v(i)$. Hence the interference graph of Section 2 has no edges. The exterior contact bound is $A=h+4$.

**Tree assignment.** Given any nonempty set of leaves and one chosen alternative per internal node, assign all but one of these leaves to distinct selected alternatives on their paths pointing toward them. Work upwards. Each child subtree with selected leaves passes up one unassigned leaf. If both pass a leaf, assign the leaf from the chosen branch to this node and pass the other one upwards. If just one passes a leaf, pass it on. Give the last leaf to $z$.

**Exact prices.** For every $X\subseteq W$ the price on every row is $|X|$. The $y_i$ in $X$ force distinct $r_i$. Each $x_i$ with $a_i$ selected costs one on $\{a_i,p_i\}$. For the remaining $x_i$ use the tree assignment on their leaves. Each costs one on the pair consisting of $b_i$ and its assigned resource. All these charges are disjoint. Conversely drop the selected leaf alternative for each $x_i$ and $r_i$ for each $y_i$. This covers all conflicts.

**Actual cap.** Any safe selection takes at most one of $r_i,y_i$, at most two of $t_i,a_i,b_i$, and at most one alternative per internal node. Counting also $p_i$ and $z$ gives $5m$ before the $x_i$ are counted. Each selected $x_i$ pays for itself from this bound. If $a_i$ is present then $p_i$ is absent. If $a_i$ is absent and $b_i$ is absent the local triple has slack. For the remaining leaves with $b_i,x_i$ present, complete the partial choices at internal nodes arbitrarily and use the tree assignment. Each assigned resource must actually be absent, since otherwise it would complete a triangle. A missing assigned alternative at a node means that node was empty, as completion kept every original choice. This gives distinct units of slack. Thus the cap really is $5m$.

For every nonempty sublist $J$ the doubly hit silent switches are exactly the branching nodes of the tree restricted to those leaves, numbering $|J|-1$. Both (1) and (2) are tight with zero price discrepancy. Despite this, the control cannot be a first failure. Its order is $9m-1<2C\le M(C)$ by disjoint edges. The test bank also has deficit $3m$. The exact local equalities alone cannot exclude the mechanism. What remains open is whether the necessary silent switches can coexist with many disjoint near-maximum banks at Ramsey order.

[Checks](silent_switches.py) verify local conflicts, every orientation and every bank subset in the smallest branching example, and the two exact counting identities on deeper trees.
