# When every averaged return price misses an order gain

The example in [SafeBlockers](SafeBlockers.md) charged large deficits to individual deleted vertices. That cannot happen at maximum order. In the following connected family **every vertex belongs to a maximum**, and the opening makes a label profitable that could not previously receive even one copy. One distribution on internally compatible witnesses pays every reference in expectation, including references not chosen in advance. Requiring one actual witness instead gives an arbitrarily large gain and a cap drop.

## 1. A recovery by colouring

Let $G$ be four-clique-free with safe rank $C$. Safety excludes bare edges and triangles. Open $D$ of size $m$, put $H=G-D$, and let $s=C-z$ bound the intrinsic rank of $H$. Fix $x\in H$. For each originally safe $J\subseteq D$ put
$$
 d_J=C-\max_{T\supseteq J,\ T\ {\rm originally\ safe}} |T-J|.
$$
Let $E_J$ consist of the traces on $H$ of original forbidden cliques meeting both $J$ and $H$ inside their union. Discard traces unsafe in $H$. Write $\tau_J(W)$ for the minimum size of a cover of traces contained in $W$. For $W\subseteq P=N_G(D)-D$ with $W+x$ safe in $H$ define
$$
 L_J(W)=d_J-z-\tau_J(W),\qquad
 h_*=\min_W\max\big(\{0\}\cup\{L_J(W):J\ {\rm safe}\}\big).
$$
Here $W+x$ denotes union, and safety always uses witnesses in $H$. One can install $h_*$ independent extra copies of $x$ on its full neighbourhood at cap $s$. Indeed for any safe $S$ through $x$ take $W=S\cap P$. Returning $J$ after covering the traces proves $s-|S|\ge L_J(W)$ for every $J$. Positive blow-ups project to safe sets. The compression theorem of SafeBlockers permits restricting the minimum to small $W$.

Here is a sufficient test without optimising over $W$. Choose references $J_i$ with $d_{J_i}\ge z+h$, $h>0$. For each give sets $B_{i1},\ldots,B_{ib}$ in $P$ such that a safe $W+x$ missing their union has $\tau_{J_i}(W)\le d_{J_i}-z-h$. For example it suffices to cover all remaining traces at that price after removing the sets and points bare-adjacent to $x$ in $H$.

Join indices $i,j$ if for **every** colour $t$ and every $u\in B_{it},v\in B_{jt}$ the set $\{x,u,v\}$ is unsafe in $H$. If this graph needs more than $b$ colours, then
$$
                           h_*\ge h.                               \tag{1}
$$
Indeed a witness with every shortfall below $h$ must meet a set at every index. Choosing any hit colour gives a proper colouring. The sets need not be disjoint. When $h=1$ and the required hits are exact, this is an independent transversal condition with possible overlap.

At a maximum-order least failure, $n=L(C)>M(C)$ with $M$ the triangle-free order function. Put $B_0=0$ and $B_z=n-M(C-z)$ for $z>0$. Whenever $h+B_z>m$, the index graph above **must be $b$-colourable**, since (1) would produce order $n-m+h$ at cap $C-z$. This conclusion uses no assumption on Ramsey jumps. Every vertex of this extremal graph lies in a maximum, since otherwise one extra copy would fit.

**Simultaneous quotas.** The same first-failure statement holds for different conflict graphs in different colours. Join $i,j$ in graph $K_t$ using just the unsafe-pair test for colour $t$. Suppose for each $i$ there is an upper bound
$$
                 \tau_{J_i}(W)\le f_i+\sum_t |B_{it}\cap W|
$$
for all compatible $W$, for example from a fixed cover using at most $f_i$ points outside the groups. If $h+B_z>m$, there are independent sets $S_t$ in their respective $K_t$ satisfying simultaneously
$$
              \sum_{t:i\in S_t}|B_{it}|
                 \ge d_{J_i}-z-h+1-f_i \qquad\text{for every }i .
$$
Indeed $h_*<h$ and a minimizing $W$ gives these sets by actual hits. When $b$ graphs coincide and the groups have equal size, this is ordinary graph multicolouring with the demands rounded up. The example below distinguishes even the one-colour-per-index requirement from its fractional relaxation.

## 2. What averaging can prove

For a nonnegative distribution $\lambda$ on the references and a zero option, the best lower bound from their weighted sum is
$$
                   \min_W\sum_J\lambda_J L_J(W),
$$
with zero contribution from the zero option. Its supremum is at most zero if a single probability law on admissible $W$ gives $\mathbb E\tau_J(W)\ge d_J-z$ for every $J$. This follows just by averaging the proposed inequality over that law. Thus the supremum including the zero option is exactly zero. This obstruction permits arbitrary correlations within each $W$. It concerns linear averaging of the stated shortfalls, not proofs using other inequalities.

## 3. The construction

Let $K$ be a triangle-free graph on $k$ indices with chromatic number $b+1$, becoming $b$-colourable on deleting any vertex. Assume $b\ge3$ and that there is a distribution on independent sets of $K$ with every marginal at least $1/b$. Section 5 supplies unbounded $b$. Choose an arbitrary integer $a>2k+1$.

* The deleted set consists of vertices $u_i$ inducing $K$, their individual neighbours $v_i$ with edges $u_iv_i$, and one vertex $y$. There are no other internal edges of $D$.
* Add a label $x$ adjacent to $y$. At each index put $a$ public points $A_i$, each adjacent to exactly $x,y,u_i,v_i$.
* For each $i$ and $1\le t\le b$ put $a$ option points $X_i^t$ adjacent to $x,u_i$. Join $X_i^t$ completely to $X_j^t$ for $ij\in E(K)$. Each option point also has its own leaf.
* Add $p=(b+1)ka$ disjoint edges and join one endpoint of each to one fixed option leaf. There are no further contacts.

The graph is connected. The triangles are precisely $xyw$ and $u_iv_iw$ with $w\in A_i$, and triangles through $x$ on option edges. This list also excludes four-cliques. In particular $u_i$ has **bare** contacts to its options. Opening $D$ makes $x$ bare-adjacent to every public point, while all option edges retain support at $x$.

The ranks before and after opening are
$$
                 C=2p+k+1,\qquad s=2p,\qquad z=k+1 .
$$
Each option-leaf pair and each outside edge contributes at most one. The public points of index $i$ together with $u_i,v_i$ contribute at most $a+1$, since taking both gates excludes the whole public group. If both $x,y$ occur, all public points disappear, so the special vertices and gates together contribute at most $2+2k\le 1+(a+1)k$. Otherwise the bound follows by summation. On the ground the public groups with $x$ contribute at most $ka$. For attainment take all public points, all leaves and the unlinked outside endpoints, adding all $v_i$ and either $x$ or $y$ in the original.

Every original vertex occurs in some maximum. To take $u_i$ replace $v_i$ there by $u_i$. To take any options use $y$ and all $v_i$, replacing leaves by their options. Even adjacent options can coexist because $x$ is absent. Replacing the fixed leaf in this way permits any linked outside endpoints. In particular the original label $x$ admits no extra full copy.

## 4. Exact simultaneous and averaged prices

A safe reference uses $u_i$ on an independent set $S$ of $K$, arbitrary $v_i$ on an index set $V$, and optionally $y$. Put $F=S\cap V$. Then
$$
                   d_J=|J|+(a-1)|F|.                               \tag{2}
$$
Indeed a double gate costs exactly $a-1$ relative to the local maximum $a+1$. These losses are simultaneous by taking $y$, all prescribed gate choices, $v_i$ at unprescribed indices, public points where permitted, leaves and unlinked endpoints. Taking both $x,y$ cannot improve this bound, since $F$ misses at least one index and $2+2k\le1+(a+1)k-(a-1)|F|$.

The retained traces are singleton public points at $F$ and singleton option points at $S$. Traces $\{x,w\}$ from $y$ are already forbidden in $H$. Thus for $W+x$ safe,
$$
       \tau_J(W)=\sum_{i\in S}\sum_{t=1}^b |W\cap X_i^t|,
       \qquad d_J-z\le a|S|.                                       \tag{3}
$$
Equality on the right is attained by including all $v_i$ and $y$.

Use one such reference for each singleton $S=\{i\}$. Their demands above $z$ are $a$, and the sets $X_i^t$ satisfy Section 1 for $h=a$. Common-colour contacts on every edge of $K$ form actual triangles with $x$. Therefore $h_*\ge a$. Conversely colour $K-i$ with $b$ colours and take each indicated group in full. By (3) the shortfall at every reference is at most $a$. Hence
$$
                \boxed{h_*=a,\qquad \text{averaged price}=0.}
$$
For the second equality, independently in each colour choose an independent set from the stated law on $K$. Take all option points of its chosen indices in that colour. This $W$ is safe with $x$, and every index supplies at least $a$ points in expectation. Equation (3) proves the simultaneous expectation inequalities of Section 2 for **all** references.

Even with exact internal checks touching $P\cup\{x\}$ as in SafeBlockers, fewer than $b+1$ references cannot certify any positive copy count at target $s$. Their independent index sets miss some $i$, or assigning a covering set to each index would colour $K$ with at most $b$ colours. The witness from $K-i$ meets those demands fully. Fill $W+x$ to size $s$ from the $2p$ outside vertices. There is room since $|W|=(k-1)a$. They have no contacts to $W+x$, and their internal edges avoid the checked boundary. This is a relaxed witness only.

Installing $a$ extra copies gains $a-2k-1$ vertices and drops the cap by $k+1$. The old ground maximum avoiding $x$ proves sharpness of the output cap. The examples are below Ramsey order and have low-degree vertices. They meet the all-vertices-in-maxima requirement, without claiming edge essentiality or first-failure extremality.

## 5. Supplying the index graphs

Start from a pentagon, using its uniformly random independent pair for marginal $q=2/5$. At each step keep the old graph, add independent counterparts seeing the old neighbours of their originals, and a new point adjacent just to the counterparts. This preserves triangle-freeness. It raises chromatic number $r$ by one. Copying old colours and using a fresh colour on the new point suffices. Conversely recolour old vertices having the new point's colour by their counterparts' colours. This removes one colour on the old graph.

Vertex criticality persists. Without the new point copy the old colouring. Without counterpart $i$ colour the old graph minus $i$ with $r-1$ colours, copy these to the surviving counterparts and use colour $r$ on old $i$ and the new point. Without old $i$ use the same $r-1$ colouring on the surviving originals, copy it on their counterparts, then move all counterparts of colour one and counterpart $i$ to colour $r$. The new point can take colour one.

Set $q'=q/(1+q^2)$. With probabilities $1-(1+q)q'$, $q'$ and $qq'$ respectively, use a sampled old independent set with its counterparts, that old set with the new point, or all counterparts alone. Direct summation gives marginal $q'$ everywhere. The reciprocal updates by $1/q'=1/q+q$. After the first step it is $2.9<3$, and each further increment is below one. Thus from that step onward the required marginal exceeds $1/b$ for $b=r_{\rm current}-1$.

## 6. Sharpness at the designated marked pairs

In a minimum-marked maximum-order failure, erasing a marked edge $uv$ gives a safe $(C+1)$-set in $G-uv$. It contains both ends, and every original conflict it contains is a triangle on $uv$. If it contains $t$ common neighbours, removing them gives an original safe set through both ends. Hence
$$
 d_{\{u,v\}}-1\le t\le
 |\{w\in N(u)\cap N(v): uw,vw\text{ both retain support in }G-uv\}|.
$$
The upper bound uses intrinsic safety of the erasure witness. Our initial construction fails this screen at $u_iv_i$, where the demand is $a+1$ but neither spoke retains support.

To attain both bounds, for each index add two helpers, one adjacent to $u_i$ and every public point there, the other to $v_i$ and every public point there. Give each helper its own private leaf. There are no other new edges. Every new triangle uses a helper, its gate and a public point. There is no four-clique. Both ranks rise by exactly $2k$, using the new leaves for attainment and the bare pendant edges for the upper bound. The demands do not change by the same argument through every reference. Each helper can itself occur in a maximum by choosing the opposite gate instead of its own and replacing its leaf. The extra mixed traces are helper-public pairs, discarded because they become bare on the ground. For arbitrary compatible $W$ the old traces are unchanged, and all old option witnesses still work. For the relaxed filling one may include the $2k$ new leaves along with the old filling.

After erasing $u_iv_i$ take the public maximum using $y$, all $v_j$ and all new leaves, and add $u_i$. Its selected spokes at $i$ retain support from the helpers. No selected pair has become bare and all old conflicts there used the erased edge. This gives the required excess with all $a$ common neighbours. Thus each designated pair is individually essential, at equality in both bounds, in one graph still displaying the full gap. This does not establish essentiality of every edge.

[Checks](collective_prices.py) verify the distributions, conditional counts, clique supports and maximum witnesses. The remaining existence question is whether an actual least failure supplies a funded family of incompatible hits.
