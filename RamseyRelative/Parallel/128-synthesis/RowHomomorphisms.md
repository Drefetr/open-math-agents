# Overlapping rows and the exact cost of compatibility

The [layered formula](LayeredRecovery.md) used pairwise disjoint rows within each threshold. Only **adjacent sites** need disjoint rows. The improvement can be as large as $M(b)/(2b)$ with exactly the same old packing profile through depth $b$. Every finite graph can occur as the relevant compatibility graph, up to homomorphisms both ways, even at a single centre of a triangle-free host.

For fixed compatibility graph the asymptotic rate is its fractional chromatic number. At the actual finite budget that rate can overestimate recovery by an unbounded factor. Both directions matter when applying this to a first failure.

## 1. The finite recovery formula

Work on a four-clique-free host $H$ of intrinsic safe rank $c$. Safety forbids bare edges and triangles. A row is a subset of an open neighbourhood. A selection is compatible with it if it misses the row isolates and takes no internal row edge in full. A row succeeds at $t$ if every compatible safe selection has size at most $c-t$.

Let $D_t$ have all rows successful at $t$ as vertices, with disjointness as adjacency. Thus the old packing number is $P(t)=\omega(D_t)$. Put
$$
 A(D,b)=\max\{|V(Q)|:\ Q\text{ triangle-free},\ \alpha(Q)\le b,\ Q\to D\}.
$$
The arrow is a graph homomorphism. Empty inputs give zero. Write $M(b)=R(3,b+1)-1$. The maximum exists since it is at most $M(b)$. A map assigns one row to each site. Adjacent sites see disjoint rows, so each template edge stays bare. No old bare edge gains a tip and no four-clique appears. Another site cannot support a contact edge of the first site, again by disjointness on adjacent sites.

Use anticomplete template levels as before. A level ending at $t$ after $u$ has independence budget $t-u$ and uses rows successful at $t$. The exact optimum for these certificates is
$$
 W(0)=0,\qquad
 W(t)=\max\{W(t-1),\max_{0\le u<t}[W(u)+A(D_t,t-u)]\}.                 \tag{1}
$$
Indeed the highest used level forces the old selection's deficit to pay the sum of all independence budgets through that level. For the reverse bound remove the final template. As in the earlier recurrence an unused interval before the final template only leaves slack. The old expression used just a maximum clique of $D_t$ as target.

If $H=G-Y$ in one maximum-order first failure with initial cap $C$, this gives the necessary bound $W(c)\le E$, where $E=|Y|$ if $c=C$ and $E=M(c)-|H|$ otherwise. All rows and compatibility graphs are computed **after** the same deletion, with triangle witnesses recomputed. In particular any proposed chain of maps exceeding this bill gives a recovery. No assumption on the tie-break among maximum-order graphs is needed.

## 2. Fractional rate and finite tests

Use the dual fractional colouring description
$$
 \chi_f(D)=\max\left\{\sum_v z_v:\ z_v\ge0,\ z(I)\le1
                         \text{ for every independent }I\subseteq V(D)\right\}.
$$
Then
$$
 A(D,b)\le\min\{M(b),\lfloor b\chi_f(D)\rfloor\},\qquad
 \lim_{b\to\infty} A(D,b)/b=\chi_f(D)                               \tag{2}
$$
for every fixed finite $D$. The upper bound uses fibre sizes divided by $b$, since the preimage of an independent set is independent.

For a triangle-free target the exact finite value is
$$
 \max\left\{\sum_v n_v:\ n_v\in\mathbb Z_{\ge0},\
                \sum_{v\in I}n_v\le b\text{ for every independent }I\right\}.
                                                                         \tag{3}
$$
The full independent-class blow-up is triangle-free and realizes any such vector. Thus every triangle-free subgraph $F$ of the row graph gives a readily usable lower bound $b\chi_f(F)-|V(F)|$ by rounding down. Deleting edges in the target is permitted. For instance if $F$ is vertex-transitive the uniform vector gives $|V(F)|\lfloor b/\alpha(F)\rfloor$. Independently of transitivity, any $F$ with $\alpha(F)\le b$ gives at least $|V(F)|$.

For general $D$ of order $l>0$ here is an explicit approximation underlying (2). Take optimal $z$, $0<\epsilon<1$, $m=\lfloor b/(1+\epsilon)\rfloor>0$ and $p=2l^3/(\epsilon^2m)\le1$. Use fibres of size $\lfloor mz_v\rfloor$ and keep each permitted edge independently with probability $p$. With probability greater than $1/2$ no independent set has size above $(1+\epsilon)m$. Indeed in such a set the fibres supplying at least $\epsilon m/l$ points must include adjacent types, or else the large fibres supply at most $m$ points and the others at most $\epsilon m$. For any fixed candidate with adjacent large types the probability is at most $\exp(-2lm)$, and there are at most $2^{lm}$ candidates.

The expected number of triangles is at most $(lm p)^3$. With probability at least $1/2$ at most twice this many occur. Take a common outcome and delete one vertex per triangle, preserving the map. This gives the finite bound
$$
                 A(D,b)\ge m\chi_f(D)-l-16l^{12}/\epsilon^6.
$$
Let $b$ grow and then let $\epsilon$ decrease. The explicit error concerns the chosen target alone. A small subgraph of $D_t$ may be used instead of the full target in this test.

## 3. Realizing an arbitrary target at every depth through $b$

Fix any nonempty finite simple graph $D$ and integer $b\ge1$. We construct a triangle-free host with
$$
          D\to D_t\to D\quad(1\le t\le b),\qquad D_{b+1}=\varnothing . \tag{4}
$$
The maps work simultaneously across all these thresholds.

**Incidence sets.** Give each vertex $i$ of $D$ a private symbol and give each nonedge $ij$ a shared symbol. Let $F_i$ consist of its private and incident shared symbols. Then $F_i,F_j$ are disjoint exactly on edges of $D$. For each symbol make a bundle of $2b+2$ independent leaves. Write $L$ for their union and $N=|L|$.

For every symbol set meeting every $F_i$, take **all** choices of $b+1$ leaves from each of its bundles. Let $\mathcal B$ consist of the resulting unions $B$. Put $s=\min_{B\in\mathcal B}|B|\ge b+1$. Add $s-b$ independent centres adjacent to all leaves. For every $B$ add a group of $N-|B|$ independent selectors adjacent to $L-B$. For each pair of selectors from distinct groups add one private three-edge path between them. Denote the number of such paths by $q$. These are all edges. There is no triangle.

**Rank and compatibility.** The host has rank $c=N+q$. To see this, prescribe the set of selectors taken. Each path supplies one interior point unless both endpoints occur. If two groups occur, dropping a selector from one recovers at least one interior point and cannot invalidate the other choices. Repeat until at most one group occurs. This optimization is still valid with arbitrary leaves forbidden. With no centres and group $B$ used, take the entire group and the permitted leaves in $B$. With centres one can take no leaves and the best size is $(s-b)+(N-s)+q=c-b$. All leaves and one interior point per path attain $c$. Every leaf and each path interior occurs in such a maximum. Each selector occurs in a maximum by taking its group with $B$ and completing the paths.

In a triangle-free graph any row centred at a vertex in a maximum fails already at depth one, since that maximum avoids its neighbours. Thus only the specified centres can supply successful rows. For $J\subseteq L$, its exact success depth is
$$
                    \min\{b,\min_{B\in\mathcal B}|J\cap B|\}.         \tag{5}
$$
Indeed compatible sets avoid $J$. The calculation above gives the best sizes $c-b$ and $c-|J\cap B|$. Taking no group and no centre cannot do better.

**The two maps.** Send $i$ to the entire union of bundles over $F_i$. Every $B$ meets this row in at least $b+1$ leaves. Conversely for a depth-one successful $J$ call a symbol heavy if $J$ takes more than half its bundle. The heavy symbols contain some entire $F_i$. Otherwise their complement meets every $F_i$, and in every complementary bundle one can take $b+1$ leaves avoiding $J$, contradicting (5). Send $J$ to any such $i$. Two disjoint rows cannot share a heavy symbol, so their images are adjacent. This proves (4).

Two optional reductions are useful for checking the construction. Keep only inclusion-minimal symbol transversals, since the complement of the heavy symbols, when a transversal, contains a minimal one. One may also omit private symbols whenever the remaining nonempty sets still have exactly the required disjointness graph. The proof is unchanged.

The construction is a finite representation proof, with no need to enumerate its patterns at large parameters. It can have very large order relative to the size of the encoded graph. Its order is only linear in its **own** cap since the number $v$ of selectors is at most $N+2q$ (all selectors in any one group number at most $N$, and each remaining selector occurs on a path). It is far below Ramsey order for large cap.

## 4. Sharp separation and the obstruction to a uniform fractional rule

For this host (1) gives **exactly $A(D,b)$**. The single step attains it. Conversely map each used level back to $D$ and take their disjoint union, of independence number at most $b$. In particular $P(t)=\omega(D)$ throughout the nonempty profile.

* Choose $D$ to be a triangle-free Ramsey extremizer of independence number $b\ge2$. Its clique number is two, and (1) gives $M(b)$. The pairwise-disjoint formula gives exactly $2b$. Using $D=K_2$ gives the identical old profile and only $2b$ even with overlaps. The ratio for the first choice grows without bound by [classical Ramsey growth](https://arxiv.org/abs/1302.6279). To realize a deletion experiment, install the larger template and keep just $2b$ of its sites as the input over the host. The cap is unchanged, deleting those sites returns the host, and overlap recovers $M(b)-2b$ net vertices. The old certificate cannot gain order on that deletion.
* At any fixed $b$, there are targets with arbitrarily large fractional chromatic number but **exactly $2b$** recovery. Take a graph with an edge and girth above $M(b)$. Any eligible $Q$ has order at most $M(b)$, so the image subgraph is a forest and $Q$ is bipartite. Conversely $K_{b,b}$ maps to the edge. For completeness put $r=\max(3,M(b))$ and keep edges on $n$ vertices independently with probability $n^{-1+1/(2r)}$. The expected count of cycles of lengths three through $r$ is $O_r(\sqrt n)$. For any fixed $\delta>0$ the probability of an independent set of size $\lceil\delta n\rceil$ is at most $2^n\exp(-n^{-1+1/(2r)}\binom{\lceil\delta n\rceil}{2})=o(1)$. Delete a vertex per short cycle in an outcome with at most $n/2$ such cycles and no such independent set. The resulting fractional chromatic number is at least its order divided by independence number, arbitrarily large as $\delta$ decreases. This also shows why replacing the rate by $\min(M(b),b\chi_f(D))$ can fail by an unbounded factor as $b$ varies.

The two examples concern the exact method in (1). They do not bound general recovery. In particular these host constructions have no maximum-order extremality.

## 5. A local screen in an actual first failure

For every increasing sequence of depths and arbitrary nonempty triangle-free graphs $F_i\to D_{t_i}$ (set $t_0=0$) in the **same remainder**, one has
$$
 \sum_i |V(F_i)|\left\lfloor\frac{t_i-t_{i-1}}{\alpha(F_i)}\right\rfloor
                    \le E .                                         \tag{6}
$$
Use the uniform blow-ups of Section 2. The exact integer programs (3) can only improve this screen. For a single survivor $x$ of deficit $d$ and any depth $t\le d$, one can use just successful subrows of $N_H(x)$, so this is also a test on one high-deficit link. There is no need to supply pairwise disjoint rows for different levels or for nonadjacent types.

### Charging common neighbours to either endpoint

Label the vertices $i$ of a proposed triangle-free $F$ by survivors $x_i$ of intrinsic deficit $\delta_i=c-\max_{S\ni x_i}|S|\ge t$, allowing repetition. Use safe sets in $H$ throughout. Put $N_i=N_H(x_i)$. Then $F\to D_t$ whenever for every $B\subseteq V(F)$
$$
 \sum_{ij\in E(F[B])}|N_i\cap N_j|\le\sum_{i\in B}(\delta_i-t+1).      \tag{7}
$$
For each edge and each shared point assign a unit to either end, with the indicated capacities. Hall's theorem on copies of the ends gives this allocation exactly under (7), since all units confined to $B$ are counted on the left. Remove each charged point from its assigned row. Repeated charges there need only one removal. This is sufficient, and the Hall test is exact only for the unit allocation.

Indeed a compatible selection of deficit below $t$ misses $x_i$. Discard its points removed from the row, then insert $x_i$. A surviving bare neighbour would have been isolated in the trimmed row, and a surviving triangle would require a selected row edge. The new deficit is at most $(t-1)+(\delta_i-t+1)-1<\delta_i$, impossible. This proves the map. In particular if the proposed templates would exceed (6), **some level has a subset violating (7)** for every simultaneous labelling. This uses actual codegrees including those on supported edges.

## 6. A common contact potential above the Ramsey scale

There is a simultaneous consequence even without guessing the labels or templates. For every row $J$ let $d_J$ be its maximum success depth, zero if unsuccessful. For $E\ge1$ take $T=\lceil K\sqrt{E\log(2+E)}\rceil$ for a sufficiently large absolute $K$. There exist **nonnegative prices on the vertices of the same remainder** with
$$
 \sum_v p_v^2=O(E),\qquad
 \sum_{v\in J}p_v\ge d_J\quad\text{for every row with }d_J\ge 2T.     \tag{8}
$$
In particular they dominate $\delta_x$ on every full neighbourhood of a survivor with $\delta_x\ge 2T$, by the insertion argument in Section 5. No single exceptional set of centres has to be chosen in advance. When $E=0$ there is no positive depth.

**Proof.** Removing $a$ points from a successful row costs at most $a$ depth. From a selection compatible with the trimmed row discard the removed points it contains. This restores compatibility with the old row, since surviving old isolates stay isolated and any surviving selected edge was still forbidden.

Fix a dyadic scale $t=2^j T$, $j\ge0$, and take all rows of depth in $[2t,4t)$. For any probability law on these rows let $q$ be the vector of inclusion probabilities and $\lambda=\|q\|_2^2$, the expected intersection of two independent draws. We claim
$$
                  \lambda\ge t/(4P(t)).                              \tag{9}
$$
Draw $m=2P(t)$ rows independently and trim each by the union of earlier draws. At most $P(t)$ trimmed rows can lose at most $t$ points each, since those rows still succeed at $t$ and are disjoint. Thus total loss exceeds $P(t)t$, whereas its expectation is at most $\binom m2\lambda$. This proves (9), even with the stated slack.

Choose $q$ of minimum norm in the convex hull of these incidence vectors. For every row in the scale, differentiating toward its incidence vector gives $q(J)\ge\|q\|_2^2$. Hence $p^{(t)}=4tq/\|q\|_2^2$ pays every such row and has squared norm at most $64tP(t)$. Use zero for empty scales. Take the **coordinatewise maximum** of the price vectors. Its squared norm is at most the sum of theirs. By [the layered bound, Sections 2 and 4](LayeredRecovery.md), $P(t)<t/\log(2t)$ for $t\ge T$ on increasing $K$ if needed, and $\sum_{t=2^jT}tP(t)=O(E)$ by summing the profile on disjoint intervals $(t/2,t]$ (there the truncated height is at least a constant times $P(t)$). This proves (8).

There is also a bounded version valid at **all** depths. Set $a_v=\min(1,p_v)$. Then
$$
             d_J\le 2T+\sum_{v\in J}a_v\qquad\text{for every row }J.
$$
Remove from $J$ the $h$ points of price greater than one. If $d_J-h\ge 2T$, (8) pays at least $d_J-h$ on the remainder. Otherwise the $h$ clipped charges and the additive allowance suffice. In particular, for any $0<\eta\le1$ the **same** set $Z=\{v:a_v\ge\eta\}$ has order $O(E/\eta^2)$ and satisfies
$$
 |N_H(x)\cap Z|\ge \delta_x-2T-\eta\deg_H(x)
$$
for all survivors. The trimming argument here uses rows of the unchanged host, without recomputing deficits in a graph missing $Z$.

Returning to (8), any nonnegative weights on the deep rows now satisfy
$$
 \left(\sum_J w_J d_J\right)^2
    \le O(E)\sum_{J,J'} w_Jw_{J'}|J\cap J'| .                         \tag{10}
$$
This follows by Cauchy-Schwarz. The right side uses average overlap inside the chosen family, with no maximization over unrelated centres. One can even restrict the double sum to pairs within the same dyadic scale by applying Cauchy-Schwarz to the separate price vectors before taking their maximum. Thus a sufficiently dispersed collection of deep rows forces genuine recovery in the host. The proof uses only the clique part of the formula, so it remains available when the more powerful finite targets are hard to locate.

The outstanding issue is to force a large finite target in a maximum-order remainder. The representation shows that the disjoint packing numbers alone cannot certify this, and the high-girth example shows why the unrestricted fractional invariant alone cannot do so either. [Checks](row_homomorphisms.py) verify the two maps, depth calculation and a strict gain by an overlapping template.
