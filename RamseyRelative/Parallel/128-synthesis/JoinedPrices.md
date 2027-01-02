# A simultaneous price for the whole joined copy layer

[TwoTables](TwoTables.md) decomposes ordinary copies. A joined layer can contain many more vertices than can be requested simultaneously. Nevertheless **one fixed maximum of that layer bounds every term of the decomposition**. This gives an exact finite screen at every cap and excludes the two-table certificate at a family of record caps, even for arbitrary bare joins among the copies.

## 1. The experiment

Use the least failing cap $C$, a four-clique-free surviving ground graph on $U$, and two valid slot tables on $U$ as in TwoTables. Passing means matching into each separately. Intrinsically safe sets pass. Write $M(a)$ for maximum triangle-free order at independence cap $a$. For every $a<C$ it also bounds order at intrinsic safe cap $a$ in four-clique-free graphs.

Blow up each label into its original and at most $m$ extra copies. Add any edges among extra copies that are bare in the final graph. Let $A$ denote the extra vertices and $Q$ the added edges. This includes the full-copy join in [AdaptiveSeed](AdaptiveSeed.md). Write $A_T$ for the copies over $T$. Consider certification at $1\le c\le C$ by
$$
             |T|+\alpha(Q[A_T])\le c\qquad(T\text{ passing}).       \tag{1}
$$
No new triangle uses an added edge, so the output is four-clique-free and every safe output selection projects to an intrinsically safe set of labels. Its extra vertices are independent in $Q$. This proves sufficiency.

Take $A$ nonempty. Let $q$ be the intrinsic safe rank of the output induced on $A$ and fix **any** maximum $I$ there. Write $b_x$ for its multiplicities over the labels and $B$ for its projection. The set $B$ is intrinsically safe in the ground graph. Indeed triangles lift and bare edges cannot gain support. Also $I$ is independent in $Q$. We use only
$$
                     |T|+b(T)\le c\qquad(T\text{ passing}).         \tag{2}
$$
This follows from (1). In particular $q+|B|\le c$, so $q\le mc/(m+1)$ and $|A|\le M(q)$. If a separate check shows (2) fails, its witness need only pass, and may be unsafe in the ground graph.

Under (1) one may enlarge $q$ to the maximum of $\alpha(Q[A_T])$ over all passing $T$, taking $I$ to be the corresponding independent set. Now $B$ passes by heredity and the intrinsic copy rank is at most $q$, so the proof is unchanged. The intrinsic version can be cheaper to use because it requires no optimisation over tables to choose $I$.

## 2. The finite screen

For $1\le t<c$ define
$$
 K(c,t)=\max\left\{\sum_j M(t_j):\quad
      1\le t_j\le t,\quad\sum_j t_j\le c\right\}.
$$
This is ordinary unbounded knapsack. Under (2),
$$
 \boxed{\quad |U|+|A|\le M(q)+K(c,c-q)-q.\quad}                    \tag{3}
$$

Apply the integral decomposition of TwoTables to $1+b$. Its items $X_j$ have costs $t_j$ totalling at most $c$ and cover each $x$ at least $1+b_x$ times. Ignore empty items. Each item meets any passing set in at most its cost. **Remove any one item.** Every $x\in B$ still has at least $b_x$ covers. Summing over the passing set $B$ forces remaining cost at least $q$. Thus every $t_j\le c-q<C$. Each item has intrinsic safe rank at most $t_j$, by validity and induced monotonicity. Hence
$$
                  |U|+q\le\sum_j|X_j|\le\sum_j M(t_j).
$$
Adding the copy layer proves (3). This argument uses the smaller-cap comparison separately on actual induced graphs. No common extremizers are needed.

The same proof with the **actual** order $|A|$ gives the sharper necessary condition for beating Ramsey order
$$
                 |A|>M(c)-K(c,c-q)+q.                              \tag{4}
$$
In particular joins must recover more than $q$ vertices. A dynamic programme for $K$ needs only the smaller values of $M$. At a nonrecord cap the screen still applies without interpolation of any jumps.

**Using the full multiplicity profile.** Write $d_i=|\{x:b_x\ge i\}|$ for $i\ge1$. The decreasing item costs are majorized (allowing a smaller total) by
$$
                         (c-q,d_1,d_2,\ldots).
$$
Indeed $d_1\le c-q$ by testing $B$. Removing the $k$ largest items still leaves at least $(b_x+1-k)_+$ covers at each $x\in B$. Their sum is $\sum_{i\ge k}d_i$, bounded by the remaining cost. Thus the sum of the $k$ largest costs is at most $c-q+\sum_{i<k}d_i$. Pad lists by zeros throughout. One can impose all these inequalities in the knapsack maximum. In particular for every $p>1$,
$$
             \sum_j t_j^p\le(c-q)^p+\sum_{i\ge1}d_i^p .
$$
For a direct proof sum the positive parts of the costs above any threshold. This sum is the maximum over prefix lengths of prefix cost minus length times threshold. Thus it is bounded by the analogous profile sum. Every convex power on nonnegative integers is a nonnegative combination of these functions at integer thresholds by taking successive slope differences.

## 3. One extra copy per label

Put $p=\log_2 3$. Suppose $M(c)/c^p$ is at least every earlier positive ratio with this exponent. Then for $m=1$,
$$
                 |U|+|A|\le M(c)-q .                               \tag{5}
$$
Indeed $q\le c/2$. With costs bounded by $c-q$, convexity gives $\sum t_j^p\le(c-q)^p+q^p$ by filling the largest parts first. Including $M(q)$ in (3) thus costs at most
$$
               M(c)\big[(1-x)^p+2x^p\big],\qquad x=q/c.
$$
This convex expression in brackets equals one at both endpoints of $[0,1/2]$. Only the ratios at $q$ and at the actual item costs are needed.

There are $\Omega(N/\log N)$ record indices up to $N$. By [classical Ramsey growth](https://arxiv.org/abs/1302.6279), the running record is at least of order $N^{2-p}/\log N$. Deleting a closed neighbourhood in a triangle-free extremizer gives $M(i)-M(i-1)\le i+1$. Thus a record increase at $i$ is at most $2i^{1-p}$. Use the matching upper estimate $M(i)=O(i^2/\log(2i))$. For a sufficiently small fixed $\eta>0$ the record up to $\eta N$ is at most half the lower bound at $N$, since $2-p>0$. On $[\eta N,N]$ each increase is $O(N^{1-p})$, as required.

More generally the same count and conclusion hold for every fixed $m$ with an exponent $1<p<2$ sufficiently close to two. Fill costs of size $1-x$ in units of $c$, followed by one remainder. For $1-1/j\le x\le1-1/(j+1)$ the resulting sum including the copy layer is at most
$$
                  x^p+j(1-x)^p+(1-j(1-x))^p.
$$
Convexity reduces the test to $(1-1/j)^p+j^{1-p}\le1$ for $1\le j\le m+1$. This holds at $j=1$ and is strict at $p=2$ for each other index, proving the claim by continuity.

## 4. Growing multiplicities

A different record function handles polynomially many copies per label. Fix $0<\gamma<1/2$, choose $\beta>1$ with $(1-\gamma)^{-\beta}<2$, and put
$$
                   g(z)=M(z)\log^\beta(ez)/z^2 .
$$
There are arbitrarily large record indices by the same Ramsey lower bound. At every sufficiently large such $c$, (5) holds for **all** $m\le c^\gamma$.

Here are uniform details. Set $L(z)=\log(ez)$ and $D(z)=z/L(z)^\beta$. For any $t\to\infty$ the maximum of $D$ on $[1,t]$ is eventually $D(t)$ by eventual increase and divergence. Consequently, for $t=c-q\ge c/(1+c^\gamma)$,
$$
 \frac{K(c,t)+M(q)}{M(c)}
 \le (1-x)\left(\frac{L(c)}{L(t)}\right)^\beta+
            x^2\left(\frac{L(c)}{L(q)}\right)^\beta,\qquad x=q/c.   \tag{6}
$$
On a compact subinterval of $(0,1)$ this is $1-x+x^2+o(1)<1$ uniformly. If $x\to0$, the first term is $1-x+O(x/L(c))$. The second is $o(x)$ since $D(q)/D(c)\to0$ (split at $\sqrt c$). If $x\to1$, write $y=1-x$. The second term is $1-2y+O(y^2+y/L(c))$ and the first is at most $y((1-\gamma)^{-\beta}+o(1))$. Each regime gives a strict bound for large $c$. A subsequence of exceptions would have a limiting $x$ in one of these regimes, proving uniformity.

## 5. Consequence for the search

At these record caps, under the corresponding multiplicity bounds, an installation above $M(c)-q$ forces a simultaneous passing witness violating (2) for **each** choice of the maximum $I$. One can select the witness by the weighted flow of TwoTables. In a maximum-order first failure a profitable target has order above $M(c)$, including when $c=C$. At other caps (3) gives the exact necessary knapsack test derived here.

This limits certification by two fixed tables. It leaves room for testing actual conflicts on the passing sets, combining more tables, changing contacts to originals, or exploiting losses of support. No claim is made that a least failure is a record, or that a witness passing the two matchings is intrinsically safe.

[Checks](joined_prices.py) exercise simultaneous coverage, the projected copy maximum and the scalar bounds. The general results are paper proofs.
