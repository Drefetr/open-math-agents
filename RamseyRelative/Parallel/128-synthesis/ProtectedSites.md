# Protecting sites at a smaller Ramsey cap

[Two losses](DoubleLosses.md) gave a test on individual old selections. Here one assignment protects a set of sites against **all** selections. On this set only the repeats have to be priced. The best protected set also forces a simultaneous exchange into distinct protected rivals, with a fractional version that preserves actual pairs of losses.

## 1. A rank bound with one assignment

Use a [matched overlay](MatchedOverlay.md) on an old graph $R$ of order $n-k$. The old graph is four-clique-free, and safe means avoiding bare edges and triangles. There are $m$ sites with distinct labels $y_i$, carrying the induced label graph and a triangle-free template $Q$ with bare edges. All contacts to sampled labels are retained. Fix the payment $Z$ of old nonsampled points with multiple template edges among their users. At each remaining contested point $x$ there is just one template edge $il$ whose endpoints see it. Choose one to **lose** it, retaining all other contacts. At paid points fix any legal retention before testing. Test avoidance before physical deletion.

Fix a target cap $c\ge s(R)$, possibly smaller than $C$. At each site $i$ form a graph $H_i$ on its incident unpaid contested points. Require the following coverage property.

For every ownership assignment and every avoiding safe $(c+1)$-set $U\cup J$ with old part $U$ and site part $J$, require a record only if no proper subset of $J$ occurs as the site part of an avoiding safe $(c+1)$-set at the same assignment, and the set maximizes repeats $|U\cap y(J)|$ for its fixed $J$. At each $i\in J$ with $y_i\notin U$, some edge of $H_i$ must have both ends in $U$ lost at $i$.

Such graphs exist by the singleton exchange in [DoubleLosses](DoubleLosses.md#1-the-exchange). With zero losses insert the label and discard a site. With one loss replace that point by the label. Both are impossible under this convention. Thus one may take all pairs of incident points occurring in a common avoiding old safe $U$ with $c+1-|U|\le\alpha(Q)$ and label absent. One may instead choose just one pair of actual recorded losses per required occurrence. The graphs are fixed across assignments. They need not retain every pair.

A site is protected if no edge of $H_i$ has both ends lost there. For a set $A$ of simultaneously protected sites, put
$$
 P(A)=\max_{U\text{ safe in }R,\ U\cap Z=\varnothing}
            \bigl(|U|+\alpha(Q[\{i\in A:y_i\in U\}])\bigr).
$$
If $P(A)\le c$, the induced installation retaining $A$ and all unpaid old points has safe rank at most $c$. Indeed an intrinsic excess would already be safe before deletion. Take an avoiding excess using only sites of $A$, minimize its site count and maximize repeats. It meets the coverage convention since every subset of its sites is still in $A$. Each selected site must repeat, contradicting $P(A)\le c$. The assignment is chosen before $U$.

At [maximum order](DistanceRecovery.md) $n=L(C)$ at the least failing cap write $B_C=0$ and $B_c=n-M(c)$ for $c<C$. The order test is
$$
             \boxed{\quad P(A)\le c\quad\Longrightarrow\quad
                         |A|+B_c\le k+|Z|.\quad}                  \tag{1}
$$
The same construction in any host with $|A|>k+|Z|$ gains order at cap $c$. For smaller-cap use the pair graphs for that cap. No monotonicity of Ramsey jumps is needed.

**Cap-independent choice.** Include all incident pairs safe in $R$. These graphs work at every size since the two losses coexist in $U$. In this case the actual output rank is at most $P(A)$ even if $P(A)<s(R)$ because of the payment. Indeed run the avoiding-excess proof directly at $P(A)+1$. Every avoiding old part has size at most $P(A)$ by definition. In particular whenever $P(A)\le C$ one gets
$$
                     |A|+B_{P(A)}\le k+|Z|.
$$
In fact these pair graphs are complete since the two points have the label as a common neighbour. Thinning them requires additional information such as the depth restriction in the coverage check.

## 2. Finding a common protected set

At a prescribed set $A$, forbid each pair of losses specified by $H_i$ for $i\in A$. These are binary clauses in the ownership bits. Equivalently each edge $xx'$ of $H_i$ gives the two implications from losing either contact at $i$ to retaining the other. Thus feasibility is exactly the absence of a bit and its opposite in the same strongly connected component. Indeed mutual reachability makes either value impossible. Otherwise assign the later component of each complementary pair true in a topological ordering. Implications occur with their contrapositives, so no true literal implies a false one.

In the special case of complete pair graphs, protection on $A$ is equivalent to each component of the contested multigraph induced on $A$ having at most as many edges as vertices. Each internal point must be lost at one of its ends, at most one per vertex. Conversely on a tree assign losses to children. On a unicyclic component assign cycle losses cyclically and tree losses away from the cycle, including a cycle of two parallel edges. Boundary losses can all be put outside $A$.

## 3. Exchanges at a largest protected set

Now let $A$ be a **maximum cardinality** simultaneously protectable set, ignoring $P$ in this optimization. Keep a witnessing assignment within $A$, and direct every boundary loss to $D=V(Q)-A$. Assign remaining decisions arbitrarily. This still protects $A$.

For $i\in D$ let $\mathcal P_i$ consist of edges of $H_i$ whose two contacts are boundary losses at $i$. Each has two rival endpoints in $A$, possibly equal. For any independent $S\subseteq D$ and any $W\subseteq A$,
$$
 \left|\{i\in S:\text{ every pair in }\mathcal P_i
                 \text{ uses a rival in }W\}\right|\le |W|.          \tag{2}
$$
Indeed call the set on the left $T$. Protect $(A-W)\cup T$ by giving all losses between $T$ and the exterior of this new set to the exterior. Retain decisions within $A-W$ and keep losses between $A-W$ and $T$ at $T$. There are no internal decisions in $T$. Any remaining bad pair at $T$ would avoid $W$. Maximal cardinality proves (2). In particular every $\mathcal P_i$ is nonempty.

Two simultaneous consequences follow.

* Mark **either** contact of each pair in every $\mathcal P_i$. Sites of $S$ can be matched to distinct protected rivals using marked contacts. For any subset of $S$ take $W$ to be the union of its marked rivals and apply (2), then Hall. All these rivals avoid any independent site set containing $S$.
* There is a distribution on choices of **one whole pair per site** in $S$ such that each protected rival receives at most two contacts in expectation, counting multiplicity. To prove it, put arbitrary nonnegative prices $w_l$ on $A$. For each $i$ choose a pair minimizing the larger rival price $b_i$. Applying (2) to $W=\{l:w_l>t\}$ gives $|\{i:b_i>t\}|\le |W|$. Integrate over $t\ge0$. The total price of the chosen pairs is at most $2\sum_i b_i\le2\sum_l w_l$. If the convex hull of load vectors did not meet the box of loads at most two, its upward closure would exclude the constant vector two. Separation would give a nonnegative price vector contradicting this inequality.

When $H_i$ uses only recorded pairs, both losses of each pair have a common actual witness somewhere. The boundary choices make the losses themselves simultaneous. Neither the matching nor the fractional statement makes their old witnesses simultaneous.

## 4. Putting repeats and rivals in the same test

Suppose $P(A)\le c$ and write $p=m-k-|Z|+B_c>0$. For **every** deletion of fewer than $p$ sites of $D$, the one assignment above has an avoiding excess using the remaining sites, by order and intrinsic monotonicity. Choose one meeting the coverage convention. Write $I=J\cap A$, $S=J\cap D$. Then
$$
 I\subseteq \{i\in A:y_i\in U\},\qquad
 |S|=c+1-|U|-|I|\ge c+1-P(A).
$$
Every nonrepeat in $S$ has two losses on this very $U$. In addition all of $S$, including its repeats, obey (2) with rivals outside $I$. Define $h=c+1-P(A)$. Paying for $p-1$ sites of $D$ is possible by (1), so
$$
             |D|\ge p-1+h,\qquad
             |A|\le k+|Z|-B_c-(c-P(A)).                         \tag{3}
$$
At equality every $h$-subset of $D$ occurs as $S$ in this same assignment by paying for its complement. Hence $D$ is independent if $h\ge2$, and every such witness attains $P(A)$ with $U,I$. In that case the matching applies to all of $D$ at once. This extra margin uses the pair graphs at $c$ only. Rebuilding them at $P(A)$ may change the protected set.

## 5. Why the pair choice matters

In each of $s\ge2$ disjoint modules take two old labels, each seeing the same six independent points. Give each point a private neighbour and join the six private neighbours in three disjoint edges. There are no other old edges. The two sites of the module are adjacent. Take $C=c=7s-1$. Old rank is six per module by the six point-private pairs when no label is taken. Taking labels leaves at most five vertices, since at most three private neighbours can remain. Every maximum uses at least one point from each of the three pairs indexed by private edges.

An excess needs six old points and one site per module. The selected site must lose at least one point from each of the three pairs. Thus the complete bipartite graph between the first two pairs suffices as $H_i$ at each site. Put losses of the first pair at one site and of the second at the other. Both are protected, $P(A)\le6s$ by the module rank drop for repeats, and the cap holds. Complete pair graphs protect only one site per module. Losing all six points at a single site gives a real excess by taking all six old points. The example is below Ramsey order and tests the common choice of pairs.

[Checks](protected_sites.py) exercise both types of protection and the simultaneous exchange price. The general comparison still needs either enough protected sites with affordable repeats, or an argument excluding the residual families in Section 4.
