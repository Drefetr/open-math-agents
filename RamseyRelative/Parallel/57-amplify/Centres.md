# Choosing the singleton contacts for exact price

Here is the geometric input to [Exact](Exact.md). It replaces only §3 and the parameter choice in [Geometry](Geometry.md). All asymptotics are for fixed $h\ge1$ and $t$ tending to infinity. In particular we may take $t$ to be a sufficiently large power of two. Put
$$
 g=h+1,\qquad n=3t+1,\qquad H=\{s\subseteq[n]:|s|=2t+1\}.
$$
Fix a coordinate $p$, put $v=\{p\}$, and use $B(z)$ for the Hamming ball of radius $t$. Call $z$ a centre in this note if $|z|=t+1$. Then $H\cap B(z)$ consists precisely of the extensions of $z$ in $H$. A list below contains at most $8h$ nonempty subsets of $[n]$. A centre avoids a list if its **ball** contains none of the listed sets. Equivalently $|z\cap y|\le |y|/2$ for each listed $y$.

## 1. Required properties

There exists a set $T_0\subset H$ meeting every centre's ball. Exactly $g$ members $s_1,\ldots,s_g$ of $T_0$ omit $p$. There are ordinary and critical centres, all omitting $p$, with the following properties.

* For each nonempty $x\ne v$ of size at most $1.01t$ and each list, there is an ordinary centre $z$ avoiding the list. Its ball meets $T_0$ just at an $F$ containing $p$, with $|F\cap x|\le |x|/2$. In particular $F$ is adjacent to $x$ in the index graph. Ordinary avoidance alone follows by taking any such $x$.
* Each nonempty cube label can target at most one of the $g$ groups defined below. For each $i$ and each list of labels **none** of which targets $i$, some critical centre for $i$ avoids the list. Its ball meets $T_0$ just at $s_i$.
* Any two labels of sizes greater than $1.01t$ that each target a group are nonadjacent in the cube graph. This is what prevents one class erasure from paying for two groups.

The families here need not consist of every centre with the indicated uniqueness. Only the designated centres are used for avoidance.

## 2. Critical centres

Let $b_0=\lfloor t/(1000g)\rfloor$. Off $p$ choose disjoint coordinate sets $D,E_1,\ldots,E_g$ of sizes $2t+1-b_0,b_0,\ldots,b_0$, respectively. Set $s_i=D\cup E_i$. A random critical centre for $i$ takes $j=\lfloor3b_0/4\rfloor$ coordinates uniformly from $E_i$ and $t+1-j$ uniformly from $D$, independently. Write
$$
 b=\frac{j}{b_0},\qquad a=\frac{t+1-j}{2t+1-b_0},\qquad
 \gamma=\frac{1}{100000g}.
$$
For large $t$, $a<1/2-2\gamma$ and $b\le3/4$. Say $x$ targets $i$ if
$$
 a|x\cap D|+b|x\cap E_i|\ \ge\ (1/2-\gamma)|x|.
$$
For distinct groups the two expected contributions at any coordinate sum to at most $\max(2a,b)<1-2\gamma$, proving uniqueness. A targeting $x$ has at most $2b_0$ coordinates outside $D$, by bounding the contribution from $D$ by $(1/2-\gamma)|x\cap D|$. For two targeting sets the union has size at most $2t+1+3b_0$. If both sizes exceed $1.01t$, twice the union size minus the sum of the sizes is below $2t+1$. This proves the nonadjacency assertion.

For a fixed allowed list the probability of avoidance is bounded below by a positive constant depending only on $h$. We give the details of the estimate, also used below. Choose a constant $L=L(h)$ so large that $8h/(\gamma^2 L)<1/2$. First require that the sample omit the union of all listed sets of size at most $L$. This involves at most $8hL$ coordinates. The two populations grow linearly and the sampling fractions stay bounded away from one, so the probability is bounded below by a positive constant (expose these exclusions one at a time). Conditionally the samples are still uniform on the reduced populations. The expected intersection with any other listed set $y$ is at most $(1/2-\gamma/2)|y|$ for large $t$. Indeed the sampling fractions increased by $o(1)$ and $y$ did not target this group. The variance is at most $|y|/4$ since within each population distinct indicators have nonpositive covariance, and the populations are independent. Chebyshev and the union bound give conditional success probability at least $1/2$.

Choose $t^2$ independent centres per group. Since there are only $\exp(O_h(t))$ lists, with probability tending to one all required avoidances hold. Furthermore two distinct draws have set difference of size at least $0.34t$ with probability tending to one simultaneously. For clarity, for fixed first centre the second must intersect it in more than $0.66t$ points to violate this bound. At most $b_0$ of these can come from the private population. In the common population the intersection count $V$ has mean at most $(t+1)/2$. For any fixed $s>0$,
$$
 \mathbb E e^{sV}\le (1+a(e^s-1))^{t+1}.
$$
Expand the product over the first centre's coordinates in $D$. The probability of including any specified $k$ of them is at most $a^k$ by sampling without replacement. Markov with sufficiently small fixed $s>0$ bounds $\Pr(V>0.65t)$ exponentially, enough for all pairs of draws. Each critical centre for $i$ is contained in $s_i$ and meets $E_i$, so it is contained in no other critical extension. Fix a successful collection.

## 3. Ordinary centres

Take $N=\lceil 2^{0.15t}\rceil$ independent draws. Choose $F\in H$ uniformly subject to containing $p$, then choose $z$ uniformly of size $t+1$ inside $F\setminus\{p\}$. Equivalently choose a uniform centre off $p$ and then a uniform extension to $F$ including $p$.

We record two entropy bounds to make all exponential margins explicit. Use binary entropy $H_2(u)=-u\log_2 u-(1-u)\log_2(1-u)$ with zero terms defined by continuity. For positive integers $q$ and integers $0\le k\le q$ use
$$
 \frac{2^{qH_2(k/q)}}{q+1}\le {q\choose k}\le 2^{qH_2(k/q)}.
$$
These follow by considering the mode $k$ in the binomial distribution of parameter $k/q$, with endpoints immediate. The bounds needed here are
$$
\begin{aligned}
 I(1.01)&<0.14,\quad
 I(c)=3H_2(1/3)-c-(3-c)H_2\left(\frac{1-c/2}{3-c}\right),\\
 3H_2(1/3)-H_2(0.34)-2H_2(0.17)&>0.40 .
\end{aligned}
$$
Exact rational checks are below. The function $I$ increases on $[0,1.01]$. Its derivative is $-\log_2(2\sqrt{u(1-u)})$ where $u=(1-c/2)/(3-c)$.

Fix $x$ as in §1 and let $m_x=|x|$, $e=\mathbf1_{p\in x}$. The event $|F\cap x|=\lfloor m_x/2\rfloor$ has probability
$$
 \frac{\binom{m_x-e}{q}\binom{3t-m_x+e}{2t-q}}{\binom{3t}{2t}},
 \qquad q=\lfloor m_x/2\rfloor-e .
$$
It is feasible since $x\ne v$. The entropy estimate bounds this below by $2^{-tI(m_x/t)-O(\log t)}$, uniformly. Rounding a count or changing a population by one costs at most $O(\log t)$ in the exponent, directly from the factorial ratios or the entropy formula.

**Avoidance under this conditioning.** Condition only on the counts, keeping $F$ random. Let $A=x\setminus\{p\}$ and $A'=[n]\setminus(A\cup\{p\})$. The count $R=|z\cap A|$ samples $t+1$ coordinates from $2t$ with $q$ successes. Given $R$, symmetry makes $z$ a product of two uniform samples in $A,A'$.

* If $m_x\le\sqrt t$, impose $R=0$ at cost at most $2^{O(\sqrt t)}$ in inverse probability, by excluding the $q$ coordinates one by one. The active population $A'$ has sampling fraction tending uniformly to $1/3$.
* Otherwise with probability tending uniformly to one $R$ differs from $(t+1)q/(2t)$ by at most $0.01m_x$, by the variance bound $q/4$ and Chebyshev. The sampling fractions in $A,A'$ are then both below $0.4$ for large $t$. For the second use $R\ge0.24m_x-O(1)$ and $(1-0.24c)/(3-c)<0.39$ for $0\le c\le1.01$.

In either case the active populations grow at least as fast as $\sqrt t-1$. The small-set exclusion and variance argument of §2 now gives avoidance of any fixed list with probability bounded below by a positive constant, using the margin from $0.4$ to $1/2$. Thus each draw succeeds for the specified $x$ and list with probability at least $2^{-0.14t-o(t)}$. The chance all $N$ draws fail is at most $\exp(-2^{0.01t-o(t)})$. A union bound covers all $\exp(O_h(t))$ choices.

## 4. Private extensions

We check that all this can be done while keeping the singletons unique. With probability tending to one the ordinary centres have difference at least $0.34t$ from each other and all critical centres. Against a fixed centre, the ball of smaller differences has relative size at most
$$
 \frac{\sum_{i\le0.34t}\binom{t+1}{i}\binom{2t-1}{i}}{\binom{3t}{t+1}}
 \le 2^{-0.40t+O(\log t)}
$$
by the second entropy inequality. There are at most $O_h((N+t^2)^2)$ pairs.

With probability tending to one, none of the ordinary centres is contained in any $s_i$. For each such test the probability is at most $((2t+1)/(3t))^{t+1}$ by exposing its coordinates. Given the separated centres, the probability that one ordinary $F$ contains another designated centre is at most $2^{-0.34t}$ per ordered pair. Indeed it adds $t-1$ coordinates from $2t-1$ available off $p$, and must add every coordinate of the other centre outside its own. This last union bound uses $2\cdot0.15<0.34$. We condition here only on the centres, and separately bound failure of §3, without assuming independence of the two successes.

Fix a collection passing all tests. For every remaining centre $y$ choose an extension $f(y)\in H$ containing $p$ and containing no designated centre. At most one designated centre has fewer than $0.17t$ coordinates outside $y$ by the triangle inequality for equal-size set differences. If there is one, reserve one of its missing coordinates to be omitted, possible since it omits $p$ and differs from $y$. Extend $y\cup\{p\}$ uniformly subject to this reservation. For each other designated centre the probability of inclusion is at most $(1/2+O(1/t))^{0.17t}$ by the same sampling argument. Since $0.17>0.15$, the sum is below one. Choices for distinct $y$ impose no restrictions on one another.

Take $T_0$ to consist of the $s_i$, the ordinary extensions $F$ and these remaining $f(y)$. This proves §1. In particular only the $s_i$ omit $p$, and each designated ball has just the stated contact in $T_0$.

## 5. Exact arithmetic replay

The two strict entropy comparisons are equivalent, by exponentiation, to the following integer-ratio comparisons. The inputs are the displayed rational thresholds. This optional replay uses Python 3.12 and Bash with 128 MiB address space, 5 CPU seconds and 10 wall seconds. Output is two lines, each True. An incomplete run establishes nothing. The argument needs no search or sampled instance.

~~~bash
(
ulimit -v 131072
ulimit -t 5
timeout 10 python3 -B - <<'PY'
from fractions import Fraction
def e(n,k):
    return Fraction(n**n,k**k*(n-k)**(n-k))
print(e(600,200) < (1<<230)*e(398,99))
print(e(300,100) > (1<<40)*e(100,34)*e(200,34))
PY
)
~~~
