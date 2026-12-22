# H39-P. Joint singleton and diameter prices with mixed highs

**Claim.** Under the hypotheses below, every actual refinement $(e,u,c,n,X,B)$ has nonpositive margin for every vector in [Vectors.json](Vectors.json). A strictly positive margin excludes that refinement. [Check.py](Check.py) assigns H39-P to a record bit only if every remaining refinement is excluded. A nonpositive margin gives no existence conclusion.

## Scope

Work in a completed reduced noncolourable host of order 67 with 39 highs and all 28 lows active. The graph is $K_4$-free, has maximum degree 13, diameter at most two and no safe fourteen. The [reduced hypotheses](../../integration/MiddleAudit.md) include the signing condition used for rank and peeling. Bare edges lie in no triangle. The other edges are marked. A safe set contains neither a triangle nor a bare edge.

The crucial hypothesis is that **every active singleton hits every minimal witness**. At $H=39$ all minimal witnesses use only lows by minimum degree eight. The imported order floor 27 and size floor 125 at order 27 (critical transfer, Rounds 13 through 15) together with [C27](I27.md) force every witness to span all 28 lows. Thus the graph after *any* one active deletion admits a good colouring of inherited marked edges. A greedy length of one alone would be insufficient. We keep the initial markings under every restriction.

We extend the [singleton argument](../../active_contacts/round5/Single.md) to arbitrary admissible mixed populations. Only the *pure* highs supply root inequalities. Mixed highs still enter the root neighbourhoods, consume active incidences and affect the total edge weight. Their contributions are bounded using one common marked cut.

## Parameters and edge totals

Let $A$ be the 28 active vertices, $Y$ the highs, $n$ the number of mixed highs and $P=39-n$ the number of pure highs. Let $e$ denote twice the **induced** marked edge count on $A$ minus 224, $B$ the internal bare edge count, $u$ the sum of ambient degree shortfalls from 13 on $A$, and $c=D-e-u$ the number of marked crossings. Write $\omega(v)$ for weighted degree, counting bare edges twice and marked edges once. Let $W$ be the sum of edge weights, so $2W=\sum_v\omega(v)$.

* At an active vertex $x$, let $8+k_x$ be its full marked degree, $s_x=13-\deg(x)$. Its bare degree is $5-k_x-s_x$, and $\omega(x)=18-k_x-2s_x$. We have $\sum k_x=e+c$, $\sum s_x=u$, and $A_\omega=\sum_A\omega(x)=504-e-c-2u$.
* A pure high has degree $d$ all bare and $p$ neighbours in $A$. Use $6\le d\le13$, $0\le p\le d$ and the [pure low-neighbour caps](../../pure_neighbourhoods/Families.md) $p\le17-d$ for $d\ge10$. Set $X=\sum_{\rm pure}(d-9)_+$ and $\delta=\sum_{\rm pure}(9-d)_+$, with $x_+=\max(x,0)$.
* At a mixed high write $h$ for marked degree, $r$ for bare degree and $j,w$ for its marked and bare incidences into $A$. Here $j$ is local to a high and independent of the greedy length in the CSV. Rank forces $h\ge5$ and the definition of a high gives $6\le r\le13-h$, hence $h\le7$. Put $\tau=\sum_{\rm mixed}(13-r-h)$.

For $n>0$ apply [peeling](../../inactive_recurrence/closure43/Peeling.md) and [tightness](../../inactive_recurrence/closure43/Tight.md) to the mixed highs. Then

$$
c=\sum j\ge3n+2,\qquad
\Delta=c-\sum(10-h)\ge0.
$$

The excess $\Delta$ is even, since $\sum h-c$ is twice the number of internal marked edges of $Y$. At equality $\Delta=0$ there is a mixed five or at least three mixed sixes. Also $\max(0,h-n+1)\le j\le h$, giving $\sum h-c\le n(n-1)$. Together these imply $2c\ge10n-n(n-1)$, justifying the additional tests at $n=2,3$. At $n=0$ require $c=0$ and put $\Delta=0$.

The ordinary degree sum is $13(28+n)-u+9P+X-\delta-\tau$. Its parity gives $\delta+\tau\equiv\pi\pmod2$ where $\pi=(1-u+X)\bmod2$. Subtracting the marked edge count $112+e/2+5n+\Delta/2$ from the ordinary degree sum gives

$$
W=W_0-(\delta+\tau-\pi+\Delta/2),\qquad
W_0=603-e/2-u+X-n-\pi.
$$

The quantity subtracted from $W_0$ is nonnegative, including when $\pi=1$.

## Two inequalities at each pure high

At a pure root $y$ of type $i=(d,p)$, put $J_y=N(y)\cap A$, $T_y=N(y)\cap Y$, $I_i=[p=0]$. The whole neighbourhood is independent because all spokes are bare. At any $v\in T_y$ write $k(v)=|N(v)\cap A|$ counting both labels. Use the triangle-free comparison edge floors $F(m)=T_{12}(m)$ from [deletion rows](../../active_contacts/deletion_rows.py), with [scope and references](../../active_contacts/Deletion.md). Define

$$
 f_i=2F(66-d-I_i),\qquad a_i=28-p-p(13-d+p).
$$

The following two quantities are nonpositive.

$$
 f_i-W+I_i A_\omega/28+\sum_{x\in J_y}\omega(x)
 +\sum_{v\in T_y}\bigl(\omega(v)-2I_i k(v)/28\bigr),
 \qquad a_i-\sum_{v\in T_y}k(v).
$$

For the first bound delete one active vertex, colour the remaining marked edges and take each colour together with every remaining bare edge. Each comparison is triangle-free and its independent sets are safe. Remove the closed neighbourhood of $y$ in each comparison. The residual independence cap is twelve by adjoining $y$. If $p>0$ choose the deletion in $J_y$. The residual order is $66-d$, and the total edge loss across both comparisons, including deletion, is exactly the sum of weights on $N(y)$ by independence. If $p=0$, average over all 28 active deletions. The residual order is $65-d$. The average extra loss is $A_\omega/28$ less the weighted incidence from $T_y$ into $A$ divided by 28. This incidence at $v$ is at most $2k(v)$, including for mixed $v$. Each deletion may use its own colouring.

For the second bound at least $28-p-\sum_{v\in T_y}k(v)$ active outsiders miss $T_y$. Each must see some $x\in J_y$ by diameter two. Those seeing the same $x$ form a safe subset of $N(x)$ and join $T_y$ safely. Thus each $x$ can cover at most $13-|T_y|$ of these outsiders.

## Pricing the actual incidences

A vector consists of integers $(S,V,J)$ and 60 rows $(l_i,z_i,b_i,g_i)$ in lexicographic $(d,p)$ order. Require $J,l_i,z_i\ge0$. Multiply the two inequalities by $l_i,z_i$ and sum over pure roots. Write $q=\min_i l_i$ and $T=Pq$. Replacing $-W$ by $-W_0$ allows us to retain at least $T(\delta+\tau-\pi+\Delta/2)$ in the sum.

For each exterior neighbour of root type $i$ assign the amount $b_i$. If the neighbour has width $v$ and $k$ active contacts, the excess over this assignment in units scaled by 28 is

$$
 D_i(v,k)=l_i(28v-2I_i k)-28(b_i+z_i k).
$$

For every pair $i=(d,p),i'=(d',p')$ with $d>p,d'>p'$ the checker requires $D_i(2d',p')+D_{i'}(2d,p)\ge0$, including equal types. Hence the two orientations of every pure-pure edge jointly cover their assignments.

For each active neighbour of root type $i$ assign $g_i$. At an active vertex of parameters $(k,s)$ charge $J$ for each bare slot **not** going to a pure high. With $t$ such slots the active overcharge plus this charge is bounded by

$$
 Jt+(5-k-s-t)\max\bigl(0,\max_{i:p>0}(g_i-l_i(18-k-2s))\bigr)
 \le U+Vk+Ls .
$$

Use all integers $k,s,t\ge0$ with $k+s+t\le5$. For the given $V$ take the least $U$ covering all cases at $s=0$, then the least integer $L$ covering $s>0$. The total number of slots charged $J$ is $2B+\sum_{\rm mixed} w$. The actual active contribution therefore covers the assignments after subtracting $28U+V(e+c)+Lu$ and adding $J(2B+\sum w)$, all in unscaled units.

A mixed high has at most $r-w$ pure neighbours, since each uses a bare edge. At fixed $h,j$ define the following upper bound on the scaled loss after crediting its unused pure slots on the active side and its degree shortfall.

$$
 M(h,j)=\max\left(0,\max_{r,w,i:d>p}
 \left\{-(r-w)D_i(2r+h,w+j)-28[Jw+T(13-r-h)]\right\}\right).
$$

Here $6\le r\le13-h$ and $0\le w\le r$. This bound uses the worst pure type on every available edge if it causes a loss. With no loss on those edges the remaining credits are nonnegative. Over the mixed populations and crossing counts above maximise

$$
 M_*=\max\left(\sum_{\rm mixed}M(h,j)-14T\Delta\right)
$$

where the maximum is zero for the empty population. The population enumeration permits inconsistent choices of neighbours at different positions. Each real family is included.

## Certificate and audit

Put

$$
 R_i=28\left[l_i(f_i-W_0)+z_i a_i+(d-p)b_i+p g_i
              +T(9-d)_+-S(d-9)_+\right]+l_iI_i A_\omega .
$$

Summing the preceding bounds shows that the scaled sum of the two root inequalities is at least

$$
 \mathcal M=P\min_i R_i
  +28\left[SX-28U-(e+c)V-uL-T\pi+2JB\right]-M_* .
$$

Thus $\mathcal M>0$ is a contradiction. The coefficient of $B$ is $56J\ge0$. At fixed $(e,u,c,n,X)$ it suffices to exclude the smallest $B$ passing the preceding checks. This monotonicity applies only to the price step.

[Prices.py](Prices.py) enumerates the mixed degree multisets and then distributes the marked crossings by a dynamic program. It returns the first one-based vector index giving positive margin, or zero if none does. [PriceAudit.py](PriceAudit.py) independently verifies each selected vector. It enumerates all splits of the active degree, groups the pure minima by $p=0$ versus $p>0$, and computes the signed mixed contribution directly for each possible number of pure neighbours from zero to $r-w$. Its state tracks the consumed cut, accumulated $\sum(h+j-10)$, and $\min(3,3n_5+n_6)$ for the equality test. Each mixed vertex contributes $14T(h+j-10)$ to the signed total. Peeling and parity apply to the completed population. This second implementation imports no price functions from the first.

Run `python3 -B Check.py` from this directory for the record replay after the prerequisite Hall and weight checks. It verifies a positive independent margin for every H39-P use before discarding a bit. All certificate computations use integers. The historical graph inputs, their applications here and these new deductions are outside Lean.
