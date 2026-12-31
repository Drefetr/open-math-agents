# Counting only omissions forced by sites

[RegionalRows](RegionalRows.md) counted all small subsets omitted when passing from a maximal selection to the decoded old set. We can instead expose the sites in order and branch only on the two ends of an actual blocker. A sampling estimate with a variable deletion price controls each step, even after earlier omissions. In particular, a centre admitted by **two** deletions has the same square-root scale bound as a centre admitted by one when the old deficit is of square-root order.

For $\sqrt C\le k\le C^{9/10}$ this moves the effective deficit required in the regional theorem from close to $b$ down to $b C^{-1/200}$. Section 4 extends this conclusion with adjusted powers to any fixed opening exponent below $13/14$. The finite estimate below applies to all openings.

## 1. A deletion price for outsiders

In any four-clique-free graph of safe rank at most $C\ge 2$, let $D$ be safe of deficit $a=C-|D|$. Safety excludes bare edges and triangles with witnesses frozen in this graph. Let $N_t$ count vertices outside $D$ which can join it after omitting at most $t$ points of $D$. Then
$$
 N_0\le (C+1)a,\qquad
 \boxed{\quad N_t\le4C(a+512t^2 C^{1-1/t})\quad(t\ge1).\quad}       \tag{1}
$$
The first bound follows by greedy colouring since an independent subset of individually compatible vertices can join simultaneously and degrees are at most $C$.

For the second, fix one request of at most $t$ omissions for each of $N=N_t$ vertices. Discard non-neighbours from each request, since a newly forbidden clique must contain the joining point. Use the adaptive splitting in [LinkSplitting](LinkSplitting.md#1-a-finite-sampling-rule) with a different choice of parameters and a direct edge deletion estimate. Put
$$
         s=(16t)^2,\qquad p_0=2s C^{-1/t}.
$$
If $p_0\ge1$ use the order bound $C(C+1)$ from greedy colouring. Otherwise give every outsider weight one and process $D$ in any order. At a point let $W$ be the current weight of its users, the vertices requesting it. Omit the point with probability
$$
                  p=\max(p_0,\min(1,W/(C\sqrt s))).
$$
For $p=1$ do nothing else. Otherwise while some remaining user has neighbours of weight greater than $W/s$ among the remaining users, take that neighbourhood out as one class. Each class is independent, since the users lie in the triangle-free neighbourhood of the processed point. There are at most $s$ classes.

If the point is kept zero all its users. On omission choose the remainder with probability $1/2$ or any one removed class with probability $1/(2s)$ each, choosing nobody with unused probability. Zero unchosen users and divide chosen weights by their full inclusion probability including $p$. Leave nonusers unchanged.

Each weight preserves conditional mean and is bounded by $(2s/p_0)^t=C$. The expected increase of ordered edge weight is at most $2CW/\sqrt s$. Indeed edges with at most one user preserve mean, while only the remainder can contribute internal edges, of expected ordered weight at most $2W^2/(sp)$ when $p<1$. Since the sum of the expectations of $W$ is at most $tN$, expected terminal ordered edge weight is at most $9CN/8$, and the expected number of omissions is at most
$$
                        Cp_0+N/(16C).
$$
Independently sample each outsider with probability its terminal weight divided by $2C$. Expected order minus expected **unordered** edge count is at least
$$
                       N/(2C)-9N/(64C)>N/(3C)
$$
for $N>0$. Delete an endpoint per sampled edge. The remaining independent set can join the surviving base, because positive weight certifies every requested omission. Its size is at most $a$ plus the actual omissions. Comparing expectations proves (1). This proof uses no asymptotic independence estimate.

## 2. Finite test on maximal sets

Use the [regional construction](RegionalRows.md#1-finite-test) with its notation $H_0,Z,H,W,P,L,N,Q$. Thus $N=|P|-|Z|(C+1)>0$ is a lower bound on the number of choices at each label or centre draw, $b=\alpha(Q)$, and $|N_H[x]\cap W|\le L$ on the pool. Fix a maximal safe selection $T$ of $H_0$. Write
$$
 B=T-Z,\quad a=C-|B|,\quad w=|B-W|,\quad A=a+w+2bL+b.
$$
Only $0\le a<b$ matters. Put $F_t(A)$ equal to the right side of (1) for deficit $A$ and
$$
                        p_t=\min(1,(C+F_t(A))/N).
$$
For $a<j\le b$, the probability of any excess with decoded old set $U\subseteq B$ of size $C-j+1$ is at most
$$
   i_j(Q)\,2^j
     \sum_{\substack{t_1,\ldots,t_j\ge0\\\sum t_i\le j-1-a}}
                    \prod_{i=1}^j 2^{t_i}p_{t_i}.                 \tag{2}
$$
Here $i_j$ counts independent groups of size $j$. Sum over $j$ and all relevant maximal sets. A sum below one gives an order gain $|Q|-k$ as in RegionalRows.

**Proof.** Choose $j$ counted sites from the excess and specify their actual or additional roles. Each additional site requires its matched label to be in $B$, a conditional probability at most $C/N$. Charge it zero omissions. Take the other tests in actual site order. Retain a list of omissions $E$ so far, initially empty. At site $v$ remove from $(B\cap W)-E$ the closed label neighbourhoods and earlier adjacent rows as in RegionalRows. The resulting $D$ is determined before the draw and has deficit at most $A$ because the history spends at most $b$ points. Apply (1) in $H_0$ using $D$, which is safe there as a subset of $T$. This avoids assuming that $B$ remains intrinsically safe in $H$. Its blockers still forbid the site on the surviving vertices in $H$.

For a centre outside $D$, take the first blocker in $D$ in a fixed order. Branch on omitting one of its points, and repeat until none remains. Each blocker is either a bare singleton or the other pair of a triangle through the centre in $H_0$. Each such singleton is isolated in the installed row, and each pair forms a triangle at the site. Thus along a genuine excess there is a branch always choosing points outside $U$. Add the chosen points to $E$ permanently. If the centre lies inside $D$, allow it free passage without any branching, accounting for the $C$ exceptions.

A branch of length $t$ has at most $2^t$ possible binary records. For each prescribed record, reaching the end with no blocker means the drawn centre could enter the starting $D$ after at most $t$ omissions, so its probability is at most $p_t$. No minimum-cover assumption is used. Altogether at most $|B-U|=j-1-a$ points are spent. Multiply conditional bounds for prescribed lengths and records, allowing arbitrary intervening draws. This proves (2). In particular the same omitted point is never charged twice.

## 3. A shallow regional alternative

Let $G$ have maximum order $n=L(C)>M(C)$ at a least failing cap. Choose any opening of size $\sqrt C\le k\le C^{9/10}$ and $b$ least with $M(b)>k$. Let $Q$ have order $m=M(b)$ and independence $b$. Choose any further deletion $Z$ of at most $b$ points and any $W\subseteq V(H)$ of size at most $C^{1.001}$. Put
$$
                 h=\lceil b C^{-1/200}\rceil,\qquad
                 R=\lfloor h/1000\rfloor .
$$
For sufficiently large $C$ at least one of the following holds.

* A maximal safe $T$ in $H_0$ has $a=C-|T-Z|<b$ and either $a<h$ or $|(T-Z)-W|>b C^{.001}$.
* At one pair of values $(C-|T|,|T\cap Z|)$ with $h\le a<b$ there are at least $\exp(.001 h\log C)$ maximal selections whose traces outside $Z$ have pairwise symmetric difference greater than $R$.

This continues to hold on the uncovered family of [RegionalRows, Section 4](RegionalRows.md#4-the-same-assignment-can-handle-a-partial-cover), using $\lambda<.0005$ and the corresponding margin threshold.

### Calculation

Assume the first alternative fails. As in RegionalRows, take $L=\lceil K C^{.001}\log C\rceil$ by total incidence and use a constant fraction of $n$ at every draw. The same lower bound on the conditional pool size is available with the partial cover. The proof below uses only this lower bound and that all surviving regional contacts are installed.

For each fixed pair of values take a maximal separated list as above. If a decoded $U$ extends to an uncovered maximal selection, there is a listed representative $T$ with
$$
                      |U-B|\le R,\qquad |B-U|\le j-1-a+R,
                      \qquad j=C-|U|+1\ge h+1 .
$$
Use the branching test on this representative. At most $R$ additional sites could have labels outside $B$, since the matched labels are distinct. Guess those sites at a cost at most $2^j$ and test nothing there. Actual tests are unchanged since any blocker wholly in $U$ would still forbid selection. Their total omission budget is at most $j-1-a+R\le j$. Thus the same bound $A$ applies.

By [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex), $m\le k+b+1$, $m/b=O(\sqrt k)$, $b=O(C^{.45}\sqrt{\log C})$ and $n=\Omega(C^2/\log C)$. Consequently $A\le C^{.452}$ for large $C$. For a tested position of cost $t$ the conditional probability for one prescribed branch satisfies
$$
              p_t\le C^{-.547+.076t}.                            \tag{3}
$$
Indeed for bounded positive $t$ use (1) to get $O_t((\log C) C^{-\min(.548,1/t)})$. The line $.548-.076t$ lies below $1/t$ since $\max_{x\ge0} x(.548-.076x)=.548^2/(4\cdot .076)<1$. For $t\ge8$ the right side of (3) is at least one. For zero cost use $F_0$ directly. The same zero-cost bound applies to tested additional sites.

Lengths with sum at most $j$ have at most $4^j$ choices. All role choices, exceptional positions and binary branches together cost at most another $8^j$. Hence for a fixed representative and $j$ the probability is at most
$$
  32^j (em/j)^j C^{-.547(j-R)+.076j}
                    \le C^{-.01j}
$$
eventually, since $m/j=O(C^{.455})$ and $R\le j/1000$. This pays for the sum over $j$, the $(b+1)^2$ pairs of values and all representatives if the second alternative fails. The weighted tests, when present, fail with probability $o(1)$ on the same draws. This would give the forbidden order gain.

## 4. The general exponent tradeoff

For any fixed $1/2\le\kappa<1$ set
$$
 u=1-\kappa/2,\qquad
 v=\max_{t\in\mathbb Z_{\ge1}}\frac{u-1/t}{t}.
$$
The maximum exists since the terms tend to zero and some are positive. For $\sqrt C\le k\le C^\kappa$, take any
$$
            0<\eta<\min(1/4,\ u-v-\kappa/2).
$$
Then Section 3 holds with $h=\lceil b C^{-\eta}\rceil$, replacing $.001$ and $1/1000$ in the region, escape, list and separation bounds by a sufficiently small common constant $\xi>0$. In the partial cover take $\lambda<\xi/2$.

Indeed $A\le C^{1-u+2\xi}$ eventually. Equation (1) gives $p_t\le C^{-u+3\xi+vt}$, since $u-vt\le1/t$ for all positive integers and only bounded $t$ need checking. Now $m/j=O(C^{\kappa/2+\eta})$, $R\le\xi j$ and the resulting exponent per site is at most
$$
           \kappa/2+\eta-(u-3\xi)(1-\xi)+v+o(1).
$$
This is below $-2\xi$ for sufficiently small $\xi$. Since $h$ grows polynomially, the union bound still works.

In particular the interval for $\eta$ is nonempty for **every $\kappa<13/14$ in the stated range**. At $\kappa=13/14$ we have $u=15/28$ and $v=1/14$, attained at $t=4$. Indeed $u-t/14\le1/t$ is equivalent to $(2t-7)(t-4)\ge0$ for positive integers. The margin $2u-1-v$ is zero there and strictly increases with $u$, since $v$ is a maximum of lines of slopes at most one. This endpoint describes the displayed linear estimate with the crude group count.

## 5. Scope

The finite estimate is useful when the template group count and the cost of entering a nearly full set are both controlled. At $k=C$ and $j$ of order $b$, the crude count $(em/j)^j$ costs an exponent approaching $1/2$ per site in base $C$. The affine estimate with total spend near $j$ cannot by itself pay this. The [independent group saving](SharedTemplate.md#2-counting-independent-site-groups) helps for large groups, but vanishes on the scale $j=o(b)$ after normalization by $j\log C$. The full-opening shallow case and the general comparison remain open.

[Finite checks](omission_records.py) test the weighted sampling, branch replay and transfers between nearby representatives.
