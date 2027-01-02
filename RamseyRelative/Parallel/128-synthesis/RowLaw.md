# A repeated row tested only against actual excesses

The arbitrarily large indispensable family in [RowCoalitions](RowCoalitions.md) collapses to **one gate pair with no further deletion** if we drop full restoration. There is an exact test for this operation. It also gives a quantitative obstruction in one extremizer. A large conditional deficit forces either high reuse of the same contacts or exponentially many distinct near-maximum traces. The exponent loses only one power of the contact degree.

## 1. What a selected site implies

Work in a four-clique-free graph $G$ of safe rank $C$, with the positive integer twin weights of [NeutralRows](NeutralRows.md) or unit weights. A safe set misses every triangle and every bare edge. Open $D$, pay $Y$ disjoint from it, and put $H=G-D-Y$. Install $s>0$ independent sites, each seeing exactly the same originally safe row $R\subseteq V(H)$. This preserves four-clique-freeness and keeps original bare edges bare. A selection without sites has weight at most $C$.

With a site, the possible exteriors are **exactly** the intrinsically safe sets $X$ of $H$ which miss the isolates of $G[R]$ and contain no edge of $G[R]$. Indeed a newly supported exterior edge had to be inside the row, so its two ends cannot coexist with a site. This is the step that can fail with several different rows. Conversely those tests exclude every forbidden clique when adding all $s$ sites.

Fix any originally safe envelope $P\subseteq V(H)$. To test all rows inside it, use only
$$
 \mathcal X_s=\{X\subseteq V(H):X\text{ intrinsically safe in }H,\quad w(X)>C-s\}.
$$
**Exact criterion.** A cap-preserving row exists inside $P$ iff some independent $I\subseteq P$ satisfies, for every $X\in\mathcal X_s$,
$$
          X\cap I\ne\varnothing
       \quad\text{or}\quad G[(X\cap P)-N_G(I)]\text{ has an edge}.       \tag{1}
$$
For necessity take all isolates of a working row. For sufficiency use $R=P-N_G(I)$, in which every point of $I$ is isolated. Further isolates can only help. No enumeration of the marks to keep is needed.

At maximum order with a minimum number of twin classes take $s=w(D)+w(Y)$ where the opening and payment remove at least two quotient vertices. The new sites form one class, so (1) must fail for every such envelope. A strict order gain uses $s=w(D)+w(Y)+1$ without a tie-break.

## 2. A contact price for every trace

Let $D$ now be originally safe. Suppose $P$ contains the surviving boundary $N(D)\cap V(H)$ and is originally safe. Let $F$ be the singleton and $E$ the pair traces of original forbidden cliques on $D\cup V(H)$ meeting both sides. Only pairs supported in $H$ are needed. Assume $F$ is independent. Write
$$
 d=C-\max_{S\supseteq D}w(S-D),\qquad \lambda=d-s+1>0
$$
over originally safe $S$. For $X\in\mathcal X_s$ put $A=X\cap F$ and let $K$ be the edges of $E$ contained in $X-F$. Then
$$
                    w(A)+\tau_w(K)\ge\lambda.                       \tag{2}
$$
Delete $A$ and a minimum weight vertex cover of $K$ from $X$. The remainder restores all of $D$, proving (2). Every counted edge is inside a single actual selection with intrinsic supports. In particular no path from an unrelated small selection is charged.

Keep one copy of each distinct record $(A,K)$. In fact inclusion-minimal records in the coordinatewise order suffice. Independently put $z\in F$ in $I$ with probability $p_z$. For each record set
$$
 B_e=(N_G(e)\cap F)-A\quad(e\in K)
$$
where $N_G(e)$ is the union of the endpoint neighbourhoods. For that record choose any nonnegative fractional packing $x_e$ with
$\sum_{e:z\in B_e}x_e\le1$ for each $z$. Define
$$
 L(A,K)=\prod_{z\in A}(1-p_z)
       \prod_{e:x_e>0}
       \left(1-\prod_{z\in B_e}(1-p_z)\right)^{x_e}.                 \tag{3}
$$
An empty $B_e$ gives zero cost by taking $x_e=1$. Otherwise minimising the log of the second product for fixed probabilities is a linear programme, treating zero factors directly.

**Recovery theorem.** If $\sum L(A,K)<1$, the sites fit at cap $C$. In particular every admissible law and every choice of the separate packings costs at least one at the order tie above.

Indeed failure of (1) requires missing $A$ and hitting every $B_e$ in some record. These requirements persist on passing to a minimal record when expressed as missing $A$ and hitting the full neighbourhoods of the retained edges. Conditional on missing $A$, the remaining coins are independent. For completeness the weighted product bound follows by writing the hit indicators to their respective positive powers $x_e$ and dropping zero-weight tests. Integrate one coin at a time. On the factors using it apply Hölder with reciprocal exponents $x_e$, padding with a constant when their sum is below one. This replaces each affected indicator by its conditional mean raised to the same power. Continuing gives (3). A union bound now proves the claim. There is no independence assumption between different records.

### Uniform consequence

Let $W$ bound the weight of any boundary class. Let $a$ bound the number of **distinct endpoints** of $K$ adjacent to a single $z\in F-A$, and $b$ bound the number of points of $F-A$ adjacent to one endpoint, over all retained records. Put $B=\max(1,a,b)$. For $p_z=1/(4B)$ take a maximal matching in $K$ and give each matched edge weight $1/B$. This is feasible by disjointness. Each hit probability is at most $2b/(4B)\le1/2$. For matching size $h$, (2) gives $W(|A|+2h)\ge\lambda$. Consequently
$$
 L(A,K)\le\exp\left(-\frac{|A|}{4B}-\frac{h\log 2}{B}\right)
          \le\exp\left(-\frac{\lambda}{4WB}\right).
$$
At the extremal tie there must be at least $\exp(\lambda/(4WB))$ distinct minimal records. The matching size and the contact loads are measured inside each record. Arbitrarily many edges through one endpoint elsewhere do not by themselves spoil the bound.

### Removing records for free

Take any independent $Z$ outside $P$ anticomplete to $P$. Use $Z$ as additional row isolates. The entire lower bound then applies to records from $X$ **disjoint from $Z$**, minimising records only after this restriction. This holds for every such $Z$. More quantitatively assign each dangerous selection containing an eligible outside point to one such point. Let $m_z$ count assigned selections, $m_0$ count unassigned selections (using a separate dummy index), and $D_z$ be degree among the eligible outside points. Choosing points earliest in their closed neighbourhoods in a random permutation shows that at the extremal tie
$$
      m_0+\sum_z m_z\,\frac{D_z}{1+D_z}\ \ge\ \exp(\lambda/(4WB)).
$$
Here use $a,b$ valid for all records before minimisation. Indeed the left side bounds the expected number of surviving selections from above. A selection can disappear even if its assigned point is not chosen. The bound also works with one count per distinct full trace on the boundary and the eligible outside points, since survival and the record are constant on such a trace.

## 3. Marked edge and the two simultaneous charges

For a marked quotient edge $uv$ use $D=\{u,v\}$. Pay any $Y$ clearing edges between the two surviving private sides. Then the boundary itself works as $P$. The tips $T$ surviving on both links are independent. Each side together with $T$ is in one neighbourhood, so contains no original forbidden clique. Original bare gate neighbours are isolated in $P$. Thus $F$ is $T$ together with those bare neighbours. The $K$ edges in (2) are private. At the tie $\lambda=\delta+1-w(Y)$ for the conditional deficit $\delta=d-w(D)$.

There is another test on the very same $X$. For any $U\subseteq T-X$, let $O=X-P$ and let $N_O(U)$ be its neighbours in $O$. Then
$$
             w(N_O(U))\ge w(U)-(C-w(X)).                            \tag{4}
$$
After dropping those exterior neighbours, all of $U$ can be added in the original graph. A contact to a private point is marked via a gate. A triangle with two private points on one side would give a four-clique with that gate, and there is no cross edge. Other selected tips are independent of $U$. This proves (4). In physical vertices it gives a matching into $O$ missing at most $C-w(X)$ units of absent tips by Hall with dummy points.

In particular choose $I=F$ in (1). Failure forces one $X$ avoiding **all** singletons. Its private edges have cover weight at least $\lambda$, yet all are covered by their endpoints neighbouring $T$. Simultaneously the exterior matching has size at least $w(T)-s+1$, entirely off those private endpoints. This combines two charges on disjoint ground sets. The other choices of $I$ and (3) price how often that obstruction can be reused.

## 4. Bypassing the entire coalition

In [RowCoalitions §3](RowCoalitions.md) open just one gate pair. Use $t$ sites with row its $t$ tips and no payment. Each pendant pair still contributes at most one. Every untouched gate group contributes at most $t+1$, and the opened group contributes at most $t$ by bare site contacts. This gives order gain $t-2$ and cap drop one, with equality in the cap by choosing the leaves, all tips and one gate per untouched group. The private cycles that blocked full return cannot occur in a dangerous selection avoiding all the tips. The exterior in (4) has no neighbours of these tips at all.

## 5. A genuine obstruction for the boundary envelope

The change to actual excesses does not dispose of all the long paths. Take gates $uv$ with one tip $z$. Give $u$ private neighbours $a_1,\ldots,a_{2k}$ with the cycle $z,a_1,\ldots,a_{2k},z$ for $k\ge2$. Give all private vertices one further common supporter $r$ with a pendant leaf. Introduce an extra point $f$ outside the boundary. Partition the cycle vertices and $f$ into pairs
$$
           \{z,f\},\quad \{a_{2i-1},a_{2i}\}\quad(1\le i\le k).
$$
Between any two points of different pairs put a length-three path with fresh interiors, even if the points were already adjacent. Its edges are bare. There are no other edges. The links of $u$ and $r$ are triangle-free and no added path makes a triangle, so there is no four-clique.

Write $L$ for the number of paths plus one for the pendant pair. Selecting $j$ of the partitioned points costs at least $\binom j2-\lfloor j/2\rfloor$ path slots. Thus these points with all slots contribute at most $L+2$, with equality only for a full pair. With both gates no full pair is allowed, and with one gate the first pair is attainable. Hence $C=L+3$, and both gates with $f$ show $d=2$.

Open the gates and try two sites. The dangerous intrinsic selections project exactly to the listed pairs on the partitioned points. Each pair is realised with the leaf and one interior per path chosen away from selected ends. Private pair edges retain $r$ as support. For the boundary envelope the first record requires $z$ isolated. Then $a_1$ is omitted, forcing $a_2$ isolated to block the second record. This propagates along the private matching until $a_{2k}$ must be isolated next to $z$. Removing any private record allows the propagation from the two ends to stop at the gap, with the incident gap points omitted. Without the first record keep the whole private path. Thus the minimal incompatible list has unbounded length even with actual intrinsic selections.

This obstruction depends on the envelope. Enlarge it by $f$, which is anticomplete to the cycle, and take $f$ plus the whole private path. This blocks every record. These graphs are controls below first-failure order.

These are paper arguments. The [checks](row_law.py) compare (1) with direct installation, test (2)–(4) and check the shortcut. The unresolved case includes large loads, many different dangerous records and openings whose boundary needs a costly preliminary deletion. No existence of a payable opening at Ramsey order is assumed.
