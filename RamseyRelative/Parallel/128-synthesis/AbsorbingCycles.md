# Absorbing the five-cycle links

The five-cycle exception in [SwitchEntropy](SwitchEntropy.md) can be removed. The pairing has to be built together with its switch blocks. Each time a small component contains an edge of a five-cycle, it can absorb that owner at the cost of at most one connection to another component. At termination the original cap bounds the number of small components still waiting for an owner.

## 1. Finite theorem

Take a cleared cut with safe maximum $S$ of size $C$ and an originally safe exterior selection $T$ of size $C-d$. All mixed conflicts are original triangles with two points of $S$. Let $A\subseteq S$, $|S-A|=q$, and set aside $b$ owners of $T$. For each remaining owner $y$ use the link $J_y=G[N(y)\cap A]$.

Assume each such link has a cover of size at most two or is a five-cycle with possible isolates. In particular this holds when every link has matching number at most two. Indeed a bipartite link satisfies the cover bound by König. An odd cycle in a triangle-free link of matching number at most two has length five, admits no chord and leaves no room for any further edge, even one meeting the cycle.

For any positive integers $L,H$ there are distinct pairs $i,t_i$ along actual edges, indexed by $I\subseteq A$ with $t_i$ among the remaining owners, and a partition of $I$ into blocks of size at most $H$ such that

* the block of each $i$ covers $J_{t_i}[I]$;
* the number of missing indices satisfies
$$
 \boxed{\quad C-|I|\ \le\ 2q+19d+19b+
             \frac{2C}{L+1}+\frac{2LC}{H+1} .\quad}              \tag{1}
$$

In particular **every simultaneous choice of whole blocks** between their base points and their owners is originally safe. The construction uses no Ramsey estimate. It applies to any numbers of five-cycles with arbitrary intersections.

## 2. Growing the pairing

Initially each point of $A$ forms one open component. In an open component all but one of the points have distinct assigned owners. The unpaired point can be moved to any specified point of that component by reassigning its existing owners. In a closed component all points are paired. Keep for each assigned owner a cover of its link in its component, with the assigned point a member of that cover and an actual neighbour.

While possible, take an open component $D$ of size at most $L$ and an unused owner with a cover $K$ of nonisolated link points meeting $D$ and with at most one point outside $D$. Use only nonempty covers. The allowed covers can be restricted to size at most two for ordinary links, and for a five-cycle to the two ends of an edge and the point opposite that edge. Move the unpaired point of $D$ to a member of $K\cap D$ and assign the owner there.

* If $K\subseteq D$, close $D$.
* Otherwise merge $D$ into the component containing the unique outside point $v$ of $K$. Keep that component's open or closed status.

For the second rule, if both components were open, an unpaired point can still be placed anywhere. To put it in the receiving component, move its unpaired point there before joining. To put it in $D$, pair the joining owner at $v$ instead, moving the receiving component's unpaired point to $v$ and leaving the desired point in $D$ free. These changes keep all recorded covers fixed. Thus the invariant holds by induction. Every step uses one more owner.

### Why few components stay open

Let $h$ count the final small open components, $g$ the larger open ones and $z$ the unused owners. Counting assigned owners gives
$$
 g\le C/(L+1),\qquad z=h+g+q-d-b.
$$
Select each small open component independently with probability $p$, taking their union $U$. An unused ordinary link has no edge inside $U$ since any two-point or smaller cover hitting such an edge would enable another step. An unused five-cycle has no edge inside a single small open component. Otherwise that edge and its opposite point enable a step. Hence its probability of having an edge inside $U$ is at most $5p^2$.

From the remaining owner set drop the assigned owners of the selected components and every unused owner whose link has an edge in $U$. All other assigned links have covers outside $U$. The surviving owners and $U$ are jointly safe. Each selected component contributes one point more than the assigned owners dropped there. Taking expectations in the cap inequality gives
$$
                     ph\le d+b+5p^2 z .                           \tag{2}
$$
At $p=1/10$ this gives $h\le 19(d+b)+g+q$. Before cutting large components the missing count is $q+h+g$. The cancellation of $h$ against the unused-owner count is why no a priori bound on five-cycle multiplicity is needed.

### Cutting the large components

Represent each final component as a tree of pieces of at most $2L$ points. Keep a component of size at most $L$ as one piece. When two such components first exceed $L$ on merging, keep their union as one piece. Thereafter only a small component can be attached to it, by a cover using just one outside point. Make each attachment a new piece joined to the piece containing that point. Closure introduces no further connection. Thus every recorded cover lies in one piece or across a tree edge, including after reassignments.

Root each tree. While its weight exceeds $H$, delete a deepest piece whose current subtree has more than $H$ points. Set aside the child subtrees, each now of weight at most $H$. Each deletion accounts for at least $H+1$ distinct points and costs at most $2L$ points. Remove those indices with their assigned owners. Also omit the unpaired points. Use the remaining tree components as blocks, ignoring omitted points. Each retained pair has its assigned index in its cover. All surviving points of that cover are therefore in the same block as the index. Restriction still covers the link on the retained set. This proves (1).

## 3. A version for arbitrary links

The merge rule and the cut need no matching bound. Allow any cover of nonisolated points meeting the chosen small component with at most one point outside it. For each unused owner $y$ let $\pi_y(p)$ be the probability its link has an edge inside $U$. This is determined by the graph on the small open components, putting a loop for an internal edge and a single edge for any number of links between a given pair of components. It is the probability that a Bernoulli $p$ subset spans an edge, counting loops.

For $0\le \theta<p\le 1$ set $E=\sum_y(\pi_y(p)-\theta)_+$ over unused owners. The same argument gives $ph\le d+b+\theta z+E$. Thus
$$
 C-|I|\le q+g+
 \frac{(1-\theta)(d+b)+\theta(g+q)+E}{p-\theta}
 +\frac{2LC}{H+1}.
$$
This prices only the unused owners on the **same final components**. For example if at most $u$ of their graphs have loops or more than $K$ distinct edges, with $K\ge1$, take $p=1/(2K)$ and $\theta=p/2$. All other probabilities are at most $Kp^2$, so $E\le u$ and
$$
 C-|I|\le 2q+2g+4K(d+b+u)+2LC/(H+1).
$$
Even a large matching between two components contributes only one edge here. Conversely failure of a small missing count under this test requires many unused owners with internal edges or broad incidence across component pairs. For an unused owner having an internal edge in $D$, its link outside $D$ cannot have a one-point cover. Otherwise all its nonisolated points inside $D$ together with that cover would enable a merge. In the triangle-free setting the outside link must therefore have two disjoint edges. They and the internal edge give three disjoint edges for this owner, without asserting disjointness across owners.

## 4. Consequence for three edges per owner

In a maximal allocation of three edges per owner, all $3m$ edges a single matching, use $q=6m$, $b=m$. The residual links satisfy the theorem. At $H=L^2$ it gives
$$
               s=C-|I|\le 19d+31m+4C/L .                         \tag{3}
$$
The previous bound could discard one owner for every residual five-cycle. Here the tradeoff is a larger maximum block size.

At the least failing cap suppose $|O-T|=\Omega(C^2/\log C)$, fix $0<\epsilon<1/2$, take $L=\lceil C^\epsilon\rceil$ and assume $d=o(C^{1-\epsilon})$. If $m\le C^{1-\epsilon}$ then $s=O(C^{1-\epsilon})$. For the resulting partition apply the [simultaneous price](SwitchEntropy.md#1-a-simultaneous-price-for-any-partition) with any admissible original conflict charges. On any candidate pool of size $\Omega(C^2/\log C)$ one of the following holds.

* A positive fraction collide. In particular there are $\Omega(C/\log C)$ disjoint index pairs $i,j$ in common blocks with $\Omega(C^{1-2\epsilon}/\log C)$ distinct candidates each seeing both $i$ and $t_j$. The lists can be taken disjoint. For each assigned candidate the terminal contact can be charged to an actual forbidden set when using the conflict rule.
* A collision-free subpool $P$ of positive relative size obeys $\sum_j H(a_j,b_j)\ge(2\epsilon-o(1))|P|\log C$ in the entropy notation of that paper. In particular it requires $\Omega(C^2)$ negative candidate–block incidences.

Indeed split according as at least half the pool collides or at least half survives. The collision count uses at most $CH$ possible pairs and at most $2C$ assignments per index. The other case uses $|P|/M(s)$ and the degree bound as in SwitchEntropy. Paths in the old functional graph are unnecessary. Membership in the same small block suffices.

Consequently the sparse-charge, few-collision criterion there forces $m=\Omega(C^{1-\epsilon})\gg d$ **without any five-cycle hypothesis**, provided the charges and collision bounds hold for the new blocks. For instance it suffices to have $o(C^2)$ candidate contacts to $T$ on the pool and off-diagonal codegrees $o(C^{1-2\epsilon}/\log C)$ there. The two remaining alternatives have not been excluded. This does not yet force an order gain.

[Checks](absorbing_cycles.py) exercise the merge, sampling, cutting and simultaneous switching statements. The proof is on paper.
