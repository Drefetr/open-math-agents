# At 34 highs the critical edge union has excess at most 50

**Theorem.** Under the reduced noncolourable hypotheses and dependencies of the [integration proof](../integration/Proof.md) at [e6ecda5](https://github.com/Drefetr/open-math-agents/commit/e6ecda5), $H=34$ implies $E\le50$. This is the excess over eight of the **edge union** $R$ of all minimal noncolourable witnesses. The full induced marked excess may differ.

There is one row above 50 at this high count in [frontier.csv](../integration/frontier.csv), with four records. It has $a=33$, $E=D=52$, $X\ge76$, where $A$ is the support of $R$, $a=|A|$ and $D=\sum_A(5-b)$. We prove independently of the lower bound that

$$
 H=34,\quad a=33,\quad E=D=52\quad\Longrightarrow\quad X\le75.
$$

This removes the entire row. The exclusion assumes correctness and coverage of the integrated lower-bound computation. The two bounds refer to the same reduced host.

## Marked contacts and conflicts

All lows are active. Write $k_v=\deg_R(v)$ and $p_v$ for the number of bare neighbours in $A$. Equality $D=E$ forces $b_v=13-k_v$ and $h_v=k_v$ on $A$. In particular there is no marked edge from a low to a high. Put $B=|E_{\rm bare}(G[A])|$. Since $\sum_A b_v=113$, we have $0\le B\le56$.

Fix a pure root $x$ of degree $i\ge10$ with independent neighbourhood $T$. It has $p=p_x$ active and $Y=i-p$ high anchors. Put
$$
 M=\sum_{v\in T\cap A}k_v,\qquad J=\sum_{v\in T\cap A}p_v .
$$
The first number counts all marked contacts into $T$ from active outsiders, with $8p\le M\le12p$. Let $Z$ be the active outsiders with zero bare contacts to $T$, $z=|Z|$. Each has at least one marked contact by diameter, so $z\le M$. For each high anchor $y$ take the active outsiders whose unique bare contact to $T$ is $y$. These private groups are independent and have size at most $14-i$. Let $s$ be their total size. There are at most $J$ additional active private users at active anchors.

For a zero and a private user at $y$, count a conflict if they form a bare pair or a triangle through a retained position of $T\setminus\{y\}$. Let $C$ count these conflicting pairs over the high anchors.

**At eleven**, $Z$ has no independent triple, since it would extend $T$. A private triple at $y$ must conflict with each zero or that triple and a zero could replace $y$. Two nonadjacent zeros cannot have the same sole conflict in the triple. Otherwise use the other two members and both zeros. Thus zeros with a specified sole conflict form a clique in that user's neighbourhood, of size at most two by $K_4$-freeness. This costs at least $2z-6$ conflicts per triple. For a private pair the zeros with no conflict form a clique, so it costs at least $z-3$. Summing gives
$$
 (z-3)_+(s-Y)_+\le C\le
 \min\left(12z-2\left\lceil\frac{z(z-4)_+}{2}\right\rceil,\ B+2(M-z)\right). \tag{1}
$$
Indeed each zero has at least $(z-4)_+$ neighbours among the zeros since its nonneighbours there form a clique. Those incidences and at least one contact into $T$ at each zero are unavailable for conflicts.

For the second upper bound there are at most $B$ bare conflicts in total. Any remaining conflict uses a marked contact of the private user to a witness $w\in T$. At most two zeros can use that same contact. They lie in the common neighbourhood of the user and $w$, which is independent by $K_4$-freeness. At least $z$ of the $M$ contacts are already spent on zeros. This proves (1).

**At twelve**, $Z$ is a clique. Every private pair must conflict with every zero, or all three replace its anchor. Each marked witness contact at the private user now serves at most one zero, giving
$$
 z(s-Y)_+\le C\le B+M-z. \tag{2}
$$

## Charging both directions

Use the zero caps $Z_i=(17,8,3,0)$ and low deficit bounds $F_i$ from [Families](Families.md#partition-and-inputs). Put
$$
 f=\min(F_i,33-p+Z_i,2(33-p)).
$$
Maximise $2z+s$ over $0\le z\le\min(Z_i,M)$, $0\le s\le\min((14-i)Y,33-p-z)$ and (1) or (2) where applicable. Let $g$ be the smaller of this maximum and $f$. The actual active deficit $\delta=\sum_{v\in A\setminus T}(2-b_T(v))_+$ satisfies
$$
 \delta\le f,\qquad \delta\le g+J.
$$
Here $b_T(v)$ counts bare contacts into $T$. The raw sum is $\sum_{v\in T}p_v$, so it is at least $2(33-p)-f$ and, after adding $J$, at least $2(33-p)-g$.

In the other direction the total half-loss from active paths ending at $x$ is at least $(M-\delta)_+$ by the reverse-contact argument of [Width](Width.md#active-paths). Thus that half-loss plus $J$ is at least $(M-g)_+$. The loss itself is nonnegative. This charge is separate from the bare-contact bounds, which place no claim on the loss.

## Integer certificate

Put $S_i=\{x:b_x=i\}$ and $c_{vi}=|N(v)\cap S_i|$. These edges are bare. Write $A_v=[v\in A]$, $e_v=k_v-8A_v$ and let $l_i\ge0$ be the half-loss above summed over $S_i$. The 36 rows of [Conflict.py](Conflict.py) have the following zero-based indices.

* Rows 0–4 count vertices, actives, excess, the balance $\sum(p_v-A_v b_v)=0$, and $\sum A_vp_v=2B$.
* Rows 5–16 balance $\sum c_{vi},\sum A_vc_{vi},\sum k_vc_{vi}$ against $\sum_{S_i}b_x,\sum_{S_i}p_x,\sum_{S_i}M_x$ for each class. Rows 17–22 balance bare incidences between distinct pairs of large classes.
* Row 23 uses the active path upper bound of Width before dropping the quadratic term. The sum of $6A_v-11e_v-e_v(e_v-1)+2(b_v-9)p_v$ less $2\sum_i l_i$ is nonnegative.
* Rows 24–35 are three nonnegative sums per class. Use the two bare-contact bounds and the half-loss bound just proved. Their left sides before subtracting the respective demands are $\sum c_{vi}p_v$, $\sum c_{vi}(1+A_v)p_v$ and $l_i+\sum c_{vi}A_vp_v$. The extra $A_v$ terms are exactly the summed $J$.

For fixed $(b,k,p,M)$ the column is affine in the four $c_{vi}$, whose sum is at most $b-p$. Test the zero vector and the four single-coordinate vectors of magnitude $b-p$. Their convex hull contains every possible column. The low caps on $p$ are from Families.

Run `python3 -B Conflict.py`. The checker tests the eleven vectors of [ConflictPrices.json](ConflictPrices.json), reusing the last one for every $B\ge10$. At scale $10^8$ each dominates the $X$ contribution on every vertex column and zero on the four half-loss columns. Only the first 23 prices are unrestricted. Thus the floor of the priced right side divided by $10^8$ is an upper bound. All 57 bounds are at most 75. The checker also reads the integration table to verify the exact row used for the contradiction. [FindConflict.py](FindConflict.py) optionally searches for prices with SciPy. Its numerical status is immaterial to the proof.
