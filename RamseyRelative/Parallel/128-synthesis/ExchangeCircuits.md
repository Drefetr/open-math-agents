# Exchanging an independent set with live triangle supports

[AnchorExtensions](AnchorExtensions.md) starts with a template carrying credit. Here the starting installation exists in **every** graph. Any independent set gives as many guaranteed replacement sites as we withdraw. The question is whether we can gain one more. A minimal failure consists of a matching shortage together with private tips, all certified by one selection. For an insertion on top of the guaranteed sites the matching shortage simplifies further, giving a covering condition on the original maxima.

## 1. A guaranteed starting family

Let $G$ be four-clique-free of safe cap $C$. Safety excludes triangles and bare edges (edges with no common neighbour in the host). Choose any independent $P=U\sqcup W$, put $B=V(G)-P$ and $k=|W|$. Keep $G[B]$. Use $U$ on the left and choose a subset $S$ of a finite menu $R$ on the right. Each site $i$ has a row $D_i\subseteq B$ safe in **the original $G$**. Use $D_i=N_G(i)$ for the left and for a designated copy of $W$ in $R$. These rows qualify by four-clique-freeness and the tip $i$. Other sites may repeat rows.

Join each installed site to its row. Both shores are independent. Across the shores join exactly the pairs with disjoint rows. Call the result $G_S$.

Crossing edges are bare. Every triangle outside the exterior involves a single site and a row edge. No row contains a triangle or an originally bare edge, so the output is four-clique-free and originally bare exterior edges remain bare. A site contact is bare exactly at an isolated vertex of its induced row. The baseline $G_W$ is $G$ with only bare edges added and no new triangles, hence has cap at most $C$. Subsets of a feasible menu choice stay feasible by induced deletion.

At maximum order $L(C)$ a feasible $|S|>k$ is impossible. This applies in particular at a least failure $L(C)>M(C)$, with $M$ the triangle-free Ramsey order. The construction needs no mark tie-break or asymptotic estimate.

## 2. Exact test for one menu

Run over $T\subseteq B$ safe in $G$. A row passes if $T$ avoids its isolates and contains no edge of the row. Let $A_T\subseteq U$ and $B_T\subseteq R$ be the passing sites. Set
$$
 d_T=C-|T|-|A_T|\ge0.
$$
Indeed $T\cup A_T$ is safe in $G$ by independence of the old sites and the row test.

For every edge $e$ of $G[T]$ without a common neighbour in $B\cup U$, record the supplier list
$$
 L_e=\{i\in R:e\subseteq D_i\}.
$$
The exterior selection is live exactly when $S$ meets every list. All suppliers of these edges fail the row test. In particular a supplier can make $T$ live without being selectable with $T$.

Write $N_T(Z)$ for the left neighbours in $A_T$ of a set $Z$ of right passers under the disjoint-row rule. For live $T$, selecting precisely $Z\subseteq S\cap B_T$ on the right allows exactly $A_T-N_T(Z)$ on the left, all simultaneously. These are all the constraints by the triangle and bare-edge description above. Thus feasibility is equivalent to
$$
 |Z|\le d_T+|N_T(Z)|\qquad(Z\subseteq S\cap B_T) \tag{1}
$$
for every live $T$. By Hall this matches the right passers into the left passers plus $d_T$ universal spare places. The matching can depend on $T$. The installed sites and contacts cannot.

## 3. Minimal failures

For a fixed $T$ take an inclusion-minimal violating $Z$ in (1) and a minimal set $K$ meeting all supplier lists. Then $Z\cap K=\varnothing$ and
$$
 |Z|=1+d_T+|N_T(Z)|.
$$
Removing one member gives the upper bound by monotonicity of the neighbourhood. Every proper subset matches. Every member of $K$ has a distinct private edge in $G[T]$ whose unique tip in $G_{Z\cup K}$ is that member. In particular
$$
 T\cup Z\cup(A_T-N_T(Z)) \tag{2}
$$
is a safe $(C+1)$-set in that output. The members of $K$ are indispensable to the safety of this very set.

Every infeasible choice contains such a union, by taking its actual excess selection and minimising the two parts within the choice. Conversely each union is infeasible and remains so in supersets. Hence **every minimal infeasible choice is exactly one such union**. No matroid assertion about the combined family is needed. At maximum order the minimum number of menu sites hitting all these unions is exactly $|R|-k$ by the baseline and the order bound. A smaller transversal gives an explicit order gain.

## 4. One extra site forces an original maximum

Fix one extra row $D_z$ and install $W+z$. For every split of $P$ at maximum order there is an original maximum $Q$ with the following properties, writing $T=Q\cap B$.

* The extra row passes $T$.
* $Q\cap P$ consists of **all** old passers.
* Each passing left row intersects every passing right row, including $D_z$.

Indeed deleting $z$ from an oversized selection leaves a safe set in $G$: no original bare edge gained support. Thus the selection contains $z$ and exactly $C$ old vertices. Every missing old passer could be included in the original graph by independence of $P$, contradicting the cap. The installed crossing edges give the last assertion. Conversely these conditions give an excess, since the baseline retains every original support. Thus this is exact.

There is a further simultaneous exchange test. If replacing any one $w\in W$ by $z$ is feasible, for **each** $w$ (all $k$ swaps tested separately), then $W+z$ is minimal infeasible at maximum order. In **every** witness above each $w$ either belongs to $Q$ or uniquely supports an edge of $G[T]$ even with $z$ installed. Otherwise deleting $w$ preserves the excess. No site outside the selection can be needed to support an edge incident to a selected site, by the bare crossing rule. Hence in Section 3 we have $Z=\{z\}\cup(W\cap Q)$, $K=W-Q$, $N_T(Z)=\varnothing$ and $d_T=|W\cap Q|$.

## 5. Simultaneous price over all splits

Fix $P,D_z$ before choosing the split. For each original maximum $Q$ passing the extra-row test, put a graph on $Q\cap P$ joining disjoint old rows. Each component must be monochromatic in a legal split for this witness. Components containing a row disjoint from $D_z$ must be right. All other components are free. Record just the resulting equality and forced-right constraints on $P$, ignoring unconstrained labels. Identify identical solution sets.

If $f_Q$ components are free, a uniform split works for this pattern with probability $2^{-g_Q}$ where $g_Q=|Q\cap P|-f_Q$. Consequently at maximum order
$$
 \sum_{\text{distinct patterns}}2^{-g_Q}\ge1. \tag{3}
$$
In fact the patterns must cover the entire Boolean cube, since every split installs one more vertex. The same test works conditional on any prescribed partial split, discarding inconsistent patterns and counting the remaining free bits. A missed split explicitly gives an order gain. This argument counts joint constraints even when many maxima have the same exterior behaviour.

## 6. Why the private tips cannot be bounded by the shortage

Take $k\ge1$ disjoint triangles $u_iv_iw_i$ with one leaf $s_i$ at each $w_i$. The unique maximum takes all $u_i,v_i,s_i$, so $C=3k$. Withdraw all $w_i$, keep no left sites, and offer their old rows and one empty row $z$. Each missing old site costs exactly one unit of rank since $u_iv_i$ becomes bare. The empty site adds exactly one. Only the full menu fails. Its unique excess selects just $z$ among the sites and needs all $k$ private tips. A test using only intrinsically safe selections of $G[B]$ misses this failure completely.

This control is below Ramsey order ($4k<2C$). At maximum order the remaining issue is to violate the covering condition for some opening or to find a cheaper transversal using multiple replacements. The construction proves neither existence statement. In particular an unconstrained pattern can already cover every split.

[Finite checks](exchange_circuits.py) compare the formulas with intrinsic output ranks and test the private-tip family.
