# Simultaneous family inequalities

The functions in [Families.py](Families.py) generate necessary linear inequalities for a single graph. [Check.py](Check.py) proves the upper bounds with integer arithmetic. It treats every possible number $N=n_{13}$ separately. The signs and all pointwise tests are checked on the original formulas. There is no feasibility assumption on a local pattern.

## Partition and inputs

Use the hypotheses and $A,a,E$ of [Width](Width.md). The classes in order are the $L=67-H$ lows, the $N$ thirteens $P$, the twelves $D$ and the other highs $O$. In this note $D$ denotes a class, and $r_v$ counts **all** bare low neighbours. Each vertex has profile $(b,r_v,s_v,u_v)$ where $s,u$ count bare contacts to $P,D$. Its four bare incidences are $(r,s,u,t-s-u)$ with $t=b-r$. The code omits vertex subscripts inside columns. Use $p_v$ for the number of bare neighbours in the active set $A$.

For each pure root the neighbourhood is independent. The cap-two total is the sum of $\min(2,c_z)$ over outsiders, with $c_z$ the number of bare contacts in that neighbourhood. Write $F$ for an upper bound on $\sum_{z\text{ low outsider}}(2-c_z)_+$, $Z$ for the zero-contact bound, and $k$ for the private allowance per anchor.

| Bare degree | Cap-two floor | $F$ | $Z$ | $k$ | $r$ upper |
|---|---:|---:|---:|---:|---:|
| 10 | $61+[t\le4]$ | $50+[t>6]$ | 17 | 4 | 7 |
| 11 | 73 | $36+[t>6]$ | 8 | 3 | 6 |
| 12 | 82 | 25 | 3 | 2 | 5 |
| 13 | 93 | 13 | 0 | 1 | 4 |

The first two columns use [the individual G11 root estimates](../../Order67G11TwentyFive.md). The high-outsider slack in those estimates means one can credit two to each high outsider when estimating the low deficit. At ten, [pure_ten_clipped](../../Order67G11TenRootClip.lean) takes at least 25 highs. At eleven use [small_clipped](../../Order67G11ElevenRootSmall.lean) and [six_contact](../../Order67G11ElevenRootSix.lean). At twelve use [twelve_clipped](../../Order67G11TwelveClip.lean). The high domination condition holds by diameter. At thirteen use the private cap and full coverage. The zero and private arguments are in [Pairs](Pairs.md). The low cap at ten follows from $61\le12b-8r$. The next two use [AnchorLimits](../../Order67G11AnchorLimits.lean) and [AnchorTwelve](../../Order67G11AnchorTwelve.lean). The last is [AnchorDemand](AnchorDemand.md).

Rows 0–8 of the coefficient vector are equalities. They count highs, lows and $P$, then balance each of the six pairs of classes. The others are lower bounds. The next three use $\sum_{v\text{ low}}(5-b_v)=5L-\sum_v r_v\ge E$ and $\sum_{v\text{ low}}r_v\le I$, where $I$ is an upper bound on twice the number of internal bare low edges. The two expressions of the first bound are retained to make both counts explicit.

One can always use $I=5L-E$. Let $C_a$ be an upper bound on $2|E(G[A])|-8a$. The [108-edge theorem](../inactive_recurrence/Boundary24.md) gives $C_{24}=24$, since at this order a witness spans $A$. At orders 25 through 34 the [coverage bounds](../inactive_recurrence/Interface.md) give
$$
 C_a=30,34,40,46,50,56,62,68,72,78
$$
respectively. To recover each bound minimise $2\lfloor(ca+R(67-a))/(2t)\rfloor$ over the corresponding [rows](../inactive_recurrence/coverage.csv), dropping the nonnegative unused-degree and crossing terms. Hence $E\le C_a$ and one may also use $I=C_a-E+10(L-a)$. Indeed $R$ occupies $4a+E/2$ edges inside $A$ and at most five additional low edges per inactive low can be bare. The [106-edge floor](../critical_transfer/Frontier.md) gives $E\ge20$ at order 24. At other orders use the strict density floor in Width. At $H=43$ take $(E_{\min},I)=(20,4)$, elsewhere the weaker common choice $(14,5L-14)$ unless the state is specified.

## Paths between classes

For each nonempty union $T$ of the four classes let $m=[P\subseteq T]$ mean inclusion of the class in the mask, and $z_v$ count bare incidences to $T$. Define
$$
 B_T=N|T|-\sum_{x\in P}(m+z_x),\qquad C_T=\sum_v s_v(z_v-m).
$$
These are the ordered pairs from a thirteen to an outsider in $T$ and the bare two-step paths to them. The only return to subtract at a middle vertex is the root itself when $m=1$. No path closes a triangle. At a fixed middle vertex at most one private target per thirteen is possible. Thus
$$
 C_T+\sum_v\min(s_v,s_v(z_v-m))\ge2B_T.
$$
All targets outside $T$ use $C_{\rm all}-C_T$ paths where $C_{\rm all}=\sum s_v(b_v-1)$. Crediting at most three on $T$ gives
$$
 C_{\rm all}-C_T+3B_T\ge\sum_{x\in P}(99+\gamma_{r_x}).
$$
Likewise $5(C_{\rm all}-C_T)+14B_T\ge493N$. Indeed at each thirteen the sum of $\min(5c_z,14)$ is five times the cap-three sum less the number of users with at least three contacts. The last inequality of the finite calculation in AnchorDemand gives 493.

For the next three root classes $D$, the tens and elevens together, and all contributors to $X$, take middle-vertex counts $w=u,t-s-u,t$ respectively. The last two may overcount roots, which only increases the nonnegative supplies. Take uniform private caps $K=2,4,4$ respectively. For the chosen class of roots $S$ require

$$
\begin{aligned}
\sum_v w_v(b_v-1)&\ge\sum_{x\in S}\mathrm{raw}_x,\\
\sum_v w_v r_v&\ge\sum_{x\in S} (2(L-r_x)-F_x)_+,\\
\sum_v w_v(r_v+\min(r_v,K))&\ge\sum_{x\in S}2(L-r_x-Z_x),\\
\sum_v w_v(r_v+[v\text{ low}]\min(r_v,K))&\ge\sum_{x\in S}(2(L-r_x-Z_x)-k_xt_x).
\end{aligned}
$$
Here raw is the cap-two floor except at thirteen where it is $99+\gamma_{r_x}$. The last two inequalities allow two units per nonzero outsider and reimburse one per private. The last charges private credit at high anchors directly to the root. For $P,D$ separately and $j=2,\ldots,7$ the last and second bounds have additional versions. Replace $r_v$ by $(r_v-j)_+$ at high anchors and subtract $jt_x$ on each right side, taking the positive part per root. This follows before summing because each root has just $t_x$ high anchors and the modified left side is nonnegative.

Each twelve shares a bare anchor with each nonadjacent thirteen by diameter and purity. Thus $\sum us\ge\sum_D(N-s)$. Crediting two per outsider in $P$ gives $\sum u(b-1-s)\ge\sum_D(82-2(N-s))$. Crediting two per high outsider outside $P$ gives $\sum u(r+s)\ge\sum_D(82-2(H-N-1-t+s))$.

Every low vertex $v$ needs a bare path to all $N-s_v$ thirteens outside its bare neighbourhood. This gives the eligibility check $N-s_v\le4r_v+12t_v$. Removing at most $j$ paths per neighbour gives
$$
\sum_{v\text{ low}}(N-s_v-jb_v)_+\le\sum_v r_v(s_v-j)_+\qquad(0\le j\le12).
$$
Also $s_v\le N-[v\in P]$. On any bare edge $vw$, $s_v+s_w\le N$ since its endpoints cannot share a thirteen. Sum over every pair of classes including the diagonal. The factor two for a diagonal class is harmless.

For $T=D,D\cup L,D\cup L\cup P$ write $d=|D|$, $m=|T|-d$ and $z_v$ for its incidence count. The ordered pairs from twelves to outsiders in $T$ number $B=d^2+\sum_D(m-1-z)$. There are $C=\sum u(z-1)$ paths. By zero and private limits,
$$
 C+\sum_v\min(2u_v,u_v(z_v-1))\ge2B-6d.
$$
The cap-two deficit is at most $2\cdot54-82=26$, so also $C\ge2B-26d$. Substitute $d^2\ge2jd-j^2$ for $j=12,18,24,30,36,42$. This explains the constant $-2j^2$ in both rows.

## Clipping against the active set

Write $J=11E-6a+2(E-a)_+$. By (1) in Width, $J\le\sum_v G_v(p_v)$ with any of the following three simultaneous choices.

* Use $g(b,p)$ from Width for contributors, $2(b-9)p$ for other highs and $2(b-9+b-r)p$ for lows. The last term retains the payment for the private users at active positions.
* For $S=P$ or $P\cup D$ let $c=s$ or $s+u$ respectively. Use $G_v(p)=2(b-9-c)p+[v\in S]\,(4a-20p)$. Indeed for each $x\in S$ the paths from active roots ending at $x$ deliver at least $2(8p_x+\sum_{y\in N(x)}p_y)$ units before clipping. The first term counts critical spokes at active anchors, the other bare continuations. All these roots are outside $N[x]$. At most $4(a-p_x)$ units survive. Sum and reverse the second count to obtain $2\sum c_vp_v$. This argument charges only actual clipping and does not also subtract the private-user charge.

For any nonnegative price $w$ replace $G_v$ by the maximum of $G_v(j)-w(r_v-j)$ over $0\le j\le r_v$. The sum is at least $J-5w(L-a)$ because all incidences to inactive lows together cost at most $5(L-a)$. In the last two versions use $4L$ instead of $4a$ in the column, adding at least $4N(L-a)$ to the sum. When $a$ is unknown replace $(E-a)_+$ by $(E-L)_+$ and minimise the remaining affine expression over $24\le a\le L$.

## Certificate format

Each vector in [Prices.json](Prices.json) consists of index, integer pairs with scale $10^7$. The first nine entries by index may have either sign, and every later multiplier must be nonpositive. A vector dominates a target if on each eligible vertex column its scalar product is at least the scaled target. Sum over the actual vertices and apply the right sides with these signs. The target total is at most the floor of the scaled price of the right sides divided by $10^7$. A negative bound for zero excludes that $H,N$ case. The remaining cases have certificates for $X,d,n_{11}+d+N,n_{11}$ in order, with optional further bounds on $X$ at other excesses. Any such vector works for every admissible right side. [Discover.py](Discover.py) is the optional floating-point search. Its output is checked independently using unbounded Python integers.

If $w=n_{11}+d+N$ then $X\le2H+2N+d$ and $X\le H+w+d+2N$. The function `state` intersects the resulting bounds. For a specified support size and excess, `conditional(H,a,E,r)` uses the bounds on $I$ above and takes the maximum over the nonexcluded $N$. The last argument is the number $r=67-H-a$ of inactive lows. A return of `None` means the necessary conditions already contradict one another.
