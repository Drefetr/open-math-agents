# Paying for the last tips of dense spines

[RepeatedOpening](RepeatedOpening.md) charged a stalled attempt against all possible spine edges. Here we can ignore even arbitrarily dense links if the last supporting tips cannot serve many **different** pivots. For one fixed opening a preliminary transversal can be chosen on triples of exterior vertices. The resulting repeated packing at Ramsey order only needs to exclude a specific mixed pattern of common neighbourhoods.

## 1. The finite screen

Use the notation and hypotheses of [RepeatedOpening §§1–2](RepeatedOpening.md#1-a-common-account-for-all-attempts). In particular $b$ blocks of at most $a$ vertices are anticomplete between blocks, $W$ is their union, $16\mid b$, $j=b/16$, $64aq\le b$, and the price for a drop of $j$ is $B_j=n-M(C-j)$. Safety excludes triangles and bare edges. Use original neighbourhoods throughout, writing
$$
                m(x,z)=|N_G(x)\cap N_G(z)|.
$$
Take a threshold $L$ for which each $z$ outside $W$ has at most $t$ pivots $x\in W$ with $m(x,z)>L$, where $a^2qt\le b/64$. Call all other pairs weak. Let $A$ be **any** list of allowed incidences $(x,uv)$ with $x\in W$ tipping an exterior edge $uv$ in the original graph. Put all other such incidences on an exception list. Let $e_0$ count the union of the distinct spine edges of exceptions and the incidental edges $E_2$ from paths between two members of one block.

For each weak pair $x,z$ and $(x,uv)\in A$ with $z$ also tipping $uv$, record the exterior triple $\{z,u,v\}$ with label $x$ and centre $z$. For fixed $z$ take collections of
$$
                        f=\left\lceil b/(64a^2q)\right\rceil
$$
such triples with mutually disjoint edges $uv$ and labels in distinct blocks. Call each collection a fan. Its support consists of its centre and all its edge endpoints. We may require the endpoints together to be originally safe. Use all these fans, or just those satisfying this extra test.

Choose a common deletion $Y$ outside $W$. Let $e_Y$ count distinct spine edges in fans disjoint from $Y$. Then the repeated packing conclusion follows if
$$
 |W|+|Y|+R(C+a^2q)
       +a^2(q-1)\left\lfloor16(e_0+e_Y)/b\right\rfloor < B_j.       \tag{1}
$$
In particular any transversal of the fan supports sets $e_Y=0$. One can simply delete the centres if few vertices qualify. The test can also use the smaller $e_0$ obtained by dropping spine edges meeting $Y$ or already bare after opening and deleting $Y$.

**Proof.** Start with $W,Y$ deleted. In a stalled attempt the matching lemma gives $b/8$ disjoint edges from distinct unused blocks on a single intrinsic selection. All current tips of each edge lie in the same set $D$ of at most $a^2(q-1)$ used tips. Classify each matched edge according to the actual blockers. Charge incidental edges and exceptional direct incidences to $e_0$. For every remaining direct incidence choose any current tip $z$. At most $|D|t\le b/64$ assignments are nonweak because labels are distinct. Discard them. Discard also all remaining assignments at centres with fewer than $f$ remaining assignments, losing at most $|D|(f-1)\le b/64$. Every assignment left belongs to a fan disjoint from $Y$. Its endpoints lie in the selection, so the optional safety test passes.

Consequently at least $b/16$ edges per stall are charged to $e_0+e_Y$. Deleting $D$ makes them permanently bare or later absent. No later intrinsic selection can contain any charged edge in full. Thus (1) pays all stalls and $R$ successful rounds. Failure to find the next selection would give the smaller-cap contradiction. As before we get $q$ whole blocks per round with physically disjoint full supports across the run, and at least $b/2$ blocks each assigned in $\lfloor Rq/b\rfloor$ or more rounds. When this last floor vanishes the assertion about repetitions is vacuous.

## 2. What the same opening can enforce at Ramsey order

Assume a least failure and fix a region $V_0$ of at least $\delta n$ vertices, with $\delta>0$ and $a$ fixed. Put $l=\log C$ and take any integer $2\le q\le C^{1/4}$. We choose one independent $W\subseteq V_0$ and one partition as in [RepeatedOpening §3](RepeatedOpening.md#3-the-path-cost-for-a-fixed-partition), with
$$
  |W|=ab=\Theta(C/l),\quad |E_2|=O(C^2),\quad
  R=\lfloor c C/l^3\rfloor,\quad S=\lfloor c' C^2/(q l^3)\rfloor .
$$
Constants can depend on $\delta,a$. Choose $c,c'$ small enough that
$$
 |W|+R(C+a^2q)+S a^2(q-1)< B_j/2 .
$$
Indeed $B_j>M(j)=\Omega(C^2/l^3)$ by disjoint union and Ramsey growth. Set
$$
 L=K ql,\qquad H=C/(q^2 l^7),\qquad d=\xi C/(q l^3),
$$
with $K$ sufficiently large and $\xi>0$ sufficiently small. For large $C$, $H/L\to\infty$ uniformly. In $A$ keep exactly the incidences $(x,uv)$ with at least $d$ original tips of $uv$ and with at least half its tips $y$ satisfying $m(x,y)>H$. The count may include $x$.

The single opening can be chosen with all the following properties.

* The bound on nonweak labels in §1 holds, and every vertex has at most $\lceil10\log n\rceil$ neighbours in $W$.
* $e_0\le Sb/128$.
* For each centre with a fan, at least $\gamma n/q$ different $x\in V_0$ have $m(x,z)\le L$ and share some edge $uv$ as tips with $z$ satisfying the two tests for $A$ at $x$. Here $\gamma>0$ is fixed. In this ambient test do not require the endpoints to avoid the sample.

To verify this, sample in $V_0$ at rate $\rho=\lambda/C$ and thin as in RepeatedOpening. For any $z$, $\sum_x m(x,z)\le C^2$ by counting two-step walks. Thus the mean number of sampled nonweak partners is at most $\lambda C/L$. Take $K$ large relative to the constant in $b=\Theta(C/l)$. The binomial tail above $b/(64a^2q)$ is exponentially small in $b/q$, even after summing over $z$. Likewise we can impose at most $O(C/H)$ sampled partners with $m(x,y)>H$ at every $y$, since the mean is at most $\lambda C/H$ and $C/H\ge l^7$. The neighbourhood bound follows by the same tail estimate with mean at most $\lambda$. For the third assertion the ambient set is fixed before sampling. If it has size below $\gamma n/q$, choosing $\gamma$ small gives the same tail bound for sampling $f$ members. A fan needs that many different labels.

There are at most $nC/2$ edges. Those with fewer than $d$ tips supply at most $\rho n C d/2$ expected sampled incidences. For the remaining exceptions count ordered pairs of tips sharing a spine but with $m(x,y)\le H$. Over the entire graph their count with multiplicity of spines is at most
$$
        \sum_{x,y:\ m(x,y)\le H}\binom{m(x,y)}2
          \le H n C^2/2 .
$$
Each remaining exceptional incidence has at least $d/2$ such partners. Thus the expected number of sampled exceptions is at most
$$
       \rho n C d/2+\rho HnC^2/d
          =O(\xi C^3/(q l^4))+O(C^3/(\xi q l^5)).
$$
Since $Sb=\Theta(C^3/(q l^4))$, choose $\xi$ small first and then $C$ large. Markov's inequality with room for the independent-set thinning and path estimate gives the claimed $e_0$ bound, since $C^2=o(Sb)$. Explicitly one can make the probability of exceeding $Sb/256$ in sampled exceptions less than $1/8$, bound the sampled path count at eight times its mean and use small $\lambda$ so the expected induced edge count is less than one eighth of the permitted thinning loss. Trim to a predetermined multiple of $16a$ of order $\delta n\rho/8$, then choose the partition by averaging. All label upper bounds survive thinning.

## 3. An earlier payment is compulsory

If a transversal of the mixed fans costs at most $B_j/4$, (1) applies. Even without a transversal, run the procedure with $Y=\varnothing$ until $R$ successes or $S$ stalls. If the latter occurs, at most $16 e_0/b\le S/8$ stalls can use $b/16$ or more exceptional or incidental matching edges. At every other stall at least $b/32$ assignments survive both discards in §1. In particular at least one fan centre is paid at each such stall, with these centres different across stalls.

For **each** retained assignment $x,uv,z$, the last tip $z$ satisfies $m(x,z)\le L$. Yet at least $d/2$ original tips $y$ satisfy $m(x,y)>H$. At most $\lceil10\log n\rceil$ of them are in $W$ and at most $a^2q$ in the current $D$. Since $q\le C^{1/4}$, at least $d/4$ such tips were deleted strictly earlier outside the opening. This uses the same physical history for all assignments. Earlier tips may repeat. A graph with large links but uniformly similar common neighbourhoods of tips on each spine cannot realize this switch if no spine admits both tests.

**One earlier tip must support a dense set of later charges at one pivot.** Indeed count incidences between retained assignments and all their earlier tips satisfying $m(x,y)>H$. The total is $\Omega(Sbd)=\Omega(C^4/(q^2 l^7))$. Each earlier tip accounts for at most $C^2$ incidences since the charged spines are distinct edges in its neighbourhood. There are at most $O(C^2/l^3)$ earlier paid vertices in total. Discard vertices accounting for fewer than a sufficiently small constant times $C^2/(q l^4)$ incidences each. We still have
$$
                     \Omega(C^2/(q^2 l^7))
$$
different earlier tips. For each such $y$ the extra sampled partner bound in §2 leaves only $O(q^2 l^7)$ possible pivots. Thus for some single $x=x(y)$ at least
$$
                     \Omega(C^2/(q^3 l^{11}))
$$
different edges of $G[N(x)\cap N(y)]$ are charged **after** paying $y$. Each comes from a different selection since matching labels use distinct blocks. Their assigned last tips $z$ are all distinct since the payments are disjoint. Each sees at most $L$ points of $N(x)$ but sees both ends of its own edge. This conclusion preserves the temporal order, even when one vertex was paid as part of a successful selection.

In particular a sufficient host-level hypothesis for the repeated conclusion is that fewer than $B_j/4$ vertices have the ambient reach in the third bullet of §2. Taking those vertices outside $W$ pays all fans. With $q=\lfloor C^{1/4}\rfloor$ this gives $\Omega(C^{1/4}/l^2)$ repetitions on at least half the groups, without an upper bound on the triangle count of a pivot. The mixed case is open. The argument does not imply that surviving these tests alone contradicts Ramsey order.

## 4. Controls

Take $b$ disjoint complete tripartite graphs with classes of order $s\ge2$ and one singleton pivot in the first class of each component. Each pivot has $s^2$ potential spines, yet the two tips of any shared spine have $2s$ common neighbours. For $2\le L<2s$ there are no weak pairs on a spine. The full direct edge count is $bs^2$, while §1 with all incidences allowed has zero fan and exception costs. On this example choose $L<2s$ and $b$ large enough that $t=1$ suffices. This compares the stall terms alone. The host does not have first-failure order.

For the opposite behaviour give each edge of a matching a separate pivot and a common extra tip. Each pair of opposite tips shares just its two spine endpoints. To exhibit a mixed history, replace each single pivot by an independent class of $s$ twins, all adjacent also to a private set of $s$ independent leaves per class. Open one twin per class. Other twins have $s+2$ common neighbours with the pivot, the extra tip has only two. Delete the other twins and the remaining spine endpoints are intrinsically safe with exactly that last common tip. This realizes the local switch, without claiming the earlier deletions are affordable or forced. [Checks](last_tips.py) verify both controls, the count of low-overlap tip pairs and the fan discards.
