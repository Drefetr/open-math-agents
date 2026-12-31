# Splitting the competing users of a deletion

**Result.** Let $G$ be four-clique-free of safe rank at most $C$, with $n\ge M(C)=R(3,C+1)-1$. Write $g(C)=\log C/\log\log C$. For every fixed $\eta>0$ there are $\xi,\lambda>0$ such that for all sufficiently large $C$ and any originally safe set $S$ of size at least $(1-\xi)C$, all but $\eta n$ outsiders satisfy
$$
 \boxed{\quad |N_{\rm bare}(x)\cap S|\ge\lambda\log C
      \quad\text{or}\quad \nu(G[N(x)\cap S])\ge\lambda g(C).\quad} \tag{1}
$$
The second quantity counts disjoint pairs forming triangles at $x$ in this very set $S$. If the links of points of $S$ have uniformly bounded chromatic number, the second bound also becomes logarithmic. Section 4 gives a more local alternative in the general case. All exceptional sets may depend on the prescribed base.

The change from [adaptive sampling](AdaptiveSampling.md) is to split the live users of one point **after** seeing their current weights. Its triangle-free link permits many users to be selected without creating any edge bill. Only the residual graph must be paid for.

## 1. A finite sampling rule

Freeze all original bare edges and triangles as conflicts. Let $|S|=C-a$ and $X$ consist of $N>0$ outsiders, each with $D_x\subseteq N(x)\cap S$ such that $(S-D_x)\cup\{x\}$ is safe. Write $X_t=\{x:t\in D_x\}$. Use the graph $H\subseteq G[X]$ and residual counts $R,U$ of [the finite adaptive bound](AdaptiveSampling.md#1-finite-inequality). Specifically, $R$ counts pairs outside $H$ which are original bare edges or have a common neighbour in $S-(D_x\cup D_y)$. The number of triangles in $X$ with no edge of $H$ is $U$.

At each $t\in S$ prescribe any distribution on independent subsets of $H[X_t]$, with inclusion probabilities $\pi_{tx}$. The empty set is allowed. Designate some users as easy, all of whom must have $\pi_{tx}>0$, and the rest as hard. Restrict samples of this distribution to the easy users. Fix an integer $s\ge1$, $r>1$, $B>0$. Define
$$
 L=\frac{\#\{\text{hard incidences}\}}{\sqrt{s}},\qquad
 M_x=\prod_{t\in D_x}
 \begin{cases}
 2r/\pi_{tx}&\text{if easy},\\
 4rs&\text{if hard},
 \end{cases}
 \qquad M_*=\max_{x\in X} M_x .
$$
For $0<\rho\le 1/M_*$,
$$
 \boxed{\quad \rho N f\left(\frac{\rho}{N}
 (2e(H)+4BL+2M_*^2 R+2\rho M_*^3 U)\right)
 \le a+|S|/r+L/B.\quad} \tag{2}
$$
As in the earlier proof, $f(d)=c\log(d+2)/(d+1)$ is the decreasing convex average-degree independence bound from [Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5). The paper uses that preprint as an external input.

### One conditional step

Start with weights $w_x=1$. At $t$, let $Z$ be the current total weight of hard users. Delete $t$ with probability
$$
                p=\max\{1/r,\min\{1,Z/(B\sqrt{s})\}\}.
$$
If $p=1$, simply delete it and **leave every weight unchanged**. Otherwise prepare the following partition of the hard users. While a vertex in their remaining graph has neighbours there of total weight greater than $Z/s$, remove its entire current neighbourhood as one class. Each class is independent because $H[X_t]$ lies in the triangle-free link of $t$. There are at most $s$ classes by disjointness and the strict threshold, which uses the initial $Z$ for this step. In the remainder the ordered edge weight is at most $Z^2/s$ by summing weighted degrees.

If $t$ is kept, zero all its users. If deleted, choose a single group according to the following conditional probabilities.

* With probability $1/2$ sample the prescribed independent set restricted to easy users.
* With probability $1/4$ take the hard remainder.
* Give each removed class probability $1/(4s)$. Unused probability takes nobody.

Zero users not chosen and divide each chosen user's weight by its probability of inclusion **including** the factor $p$. Nonusers are unchanged. Every weight has unchanged conditional mean and is bounded at termination by $M_x$. Positive weight certifies all requested deletions. The expected total number deleted is at most $|S|/r+L/B$ since $\mathbb E Z$ is the hard user count at that step.

### Edge bill

For the ordered sum $2\sum_{xy\in E(H)}w_xw_y$ an edge with at most one user has unchanged conditional mean. For $p<1$, only the hard remainder can contribute any edge between users after the step. Its expected ordered contribution is at most
$$
             \frac{4Z^2}{sp}\le\frac{4BZ}{\sqrt{s}}.
$$
This also bounds the increase, which is zero in the saturated case $p=1$. Summing gives expected terminal ordered edge weight at most $2e(H)+4BL$.

Select outsiders independently given the final weights with probabilities $\rho w_x$. Keep edges of $H$, residual compulsory pairs and one edge per surviving uncovered triangle. Every independent subset fits beside the undeleted base. Expected order is $\rho N$. Twice the expected edge count is at most $\rho^2(2e(H)+4BL)+2(\rho M_*)^2 R+2(\rho M_*)^3 U$. Applying $f$ and averaging over outcomes weighted by selected order proves (2), as in [the terminal projection](AdaptiveSampling.md#2-proof-by-conditional-first-and-second-moments).

## 2. Logarithmic cost of any local distributions

Fix $0<\delta<1$ and $0<\eta\le1$. Suppose $R\le NC^{1-\delta}$ and $U\le NC^{2-\delta}$. Take $s=\lceil\log C\rceil$ and choose $r$ sufficiently large depending on $\delta,\eta$. With
$$
 \ell_{tx}=\log\min\{2r/\pi_{tx},4rs\}
$$
(use infinity for division by zero), there is $\xi=c_1\delta\eta$ with $c_1>0$ absolute such that for $a\le\xi C$ and $N\ge\eta n$ some outsider has
$$
                         \sum_{t\in D_x}\ell_{tx}>\tfrac{\delta}{8}\log C. \tag{3}
$$

Indeed otherwise designate each incidence by its cheaper option. Then $M_*\le C^{\delta/8}$ and every hard incidence costs at least $\log(4rs)$. Hence
$$
 L=O(N\sqrt{\log C}/\log\log C).
$$
Use $\rho=C^{-1+\delta/2}$ and $B=CN/L$ if $L>0$, any positive $B$ otherwise. The parentheses in (2) are at most $6NC$ for large $C$: the two residual terms are $o(NC)$ and neighbourhood safety gives maximum degree at most $C$. Consequently the left side is at least $c_2\delta N\log C/C\ge c_3\delta\eta C$. Here $n=\Theta(C^2/\log C)$ follows from the [Ramsey lower bound](https://arxiv.org/abs/1302.6279) and $nf(C)\le C$. The right side is at most
$$
                  a+C/r+L^2/(CN)=a+C/r+o(C).
$$
Choosing $r$ large and $c_1$ small gives the contradiction. The constants allow $\xi$ linear in $\eta$ for fixed $\delta$.

The conclusion holds for **all but $\eta n$** users if the absolute residual bounds on the full family have a power saving with exponent strictly larger than $\delta$. Otherwise restrict to the low-cost users, keeping the patterns and restricting the distributions by intersection. Inclusion probabilities do not change. Residual counts cannot increase and the spare power absorbs the constant factor $1/\eta$. When $H=G[X]$ there are no residuals at all.

## 3. Blockers in one safe set

Use all outsiders and $H=G[X]$. Request each bare neighbour in $S$ and both ends of every edge of a maximal matching in $G[N(x)\cap S]$. This hits all blockers. At $t$ the users whose own contact is bare are independent, even isolated among the users. Give them inclusion probability one, leaving all others hard. The score is at most
$$
 |N_{\rm bare}(x)\cap S|\log(2r)+2\nu(G[N(x)\cap S])\log(4rs).
$$
Equation (3) proves (1). If each user graph admits a distribution covering every vertex with probability at least $1/K$ for fixed $K$, the score is at most $|D_x|\log(2rK)$. This includes choosing a uniformly random colour class of a bounded colouring. Only the user graphs need the cover, so the criterion also holds under bounded fractional chromatic number there.

## 4. Sparse competition with many distinct partners

Fix $0<\delta<1$ and a constant $K>0$. Consider arbitrary successful neighbour patterns on $X$ of length at most $K g(C)$. The following statements have the same near-maximum hypothesis, with constants allowed to depend on $\eta,\delta,K$.

Use the [peeling and matching construction](AdaptiveSampling.md#4-simultaneous-competition-at-the-requested-points). Start $H_0$ with all mandatory pairs and all outsider edges having at least $C^{1-\delta}$ common neighbours in $X$. While any $H_0[X_t]$ has a positive degree below $C^{1-\delta}$, delete the incident edges at such a user globally. Write $H_1$ for the graph after peeling. Run $\lfloor C^{1-\delta}\rfloor$ rounds. Each round process each $t$ once, taking any maximal matching on its users in the current graph and immediately deleting its edges globally. Let $H_*$ be the final graph.

Peeling charges at most $NKg(C)$ incidences, each once, with fewer than $C^{1-\delta}$ deletions per charge. Matching costs at most $NKg(C) C^{1-\delta}/2$ edges. Initially at most $NC^{2-\delta}$ outside triangles lack an edge, since each such triangle uses an edge with fewer than $C^{1-\delta}$ common neighbours. Each removed edge uncovers at most $C$ more. Thus $H_*$ has the spare power needed for (3) with exponent $\delta/2$.

Fix one round. Put $m_t=|X_t|$ and $d_t(x)=\deg_{H_1[X_t]}(x)$. At each nonempty $X_t$ mix three distributions with equal probabilities.

1. Take all users unmatched at $t$ in that round. They are independent in $H_*[X_t]$ by maximality.
2. Take the neighbourhood in $H_1[X_t]$ of a uniformly chosen user. This is independent since the link is triangle-free.
3. Use any independent-set distribution on $H_*[X_t]$ covering every user with probability at least $1/\chi_f(H_*[X_t])$. Such a distribution is obtained by normalizing an optimal fractional colouring.

There is $\alpha>0$ depending on $K,\delta$ such that all but $\eta n$ outsiders have $\Omega_{K,\delta}(g(C))$ requests in this round satisfying **all** of
$$
 \begin{gathered}
 x\text{ is matched at }t,\qquad
 C^{1-\delta}\le d_t(x)\le 3m_t/(\log C)^\alpha,\qquad
 \chi_f(H_*[X_t])\ge(\log C)^\alpha/3 .
 \end{gathered} \tag{4}
$$
Indeed take $\alpha=\delta/(128(K+1))$. Incidences with $\pi_{tx}\ge(\log C)^{-\alpha}$ together cost at most $Kg(C)(\log(2r)+\alpha\log\log C)<(\delta/32)\log C$ for large $C$. The score must exceed $(\delta/16)\log C$ except on $\eta n$ outsiders. Each other incidence costs at most $\log(4rs)$, so there are $\Omega(g(C))$ others. Their low inclusion probability forces (4) by all three components of the mixture and the peeling bound.

Every matched $x,y$ at $t$ gives an actual triangle. Either $xy$ has a second tip in $S-(D_x\cup D_y)$ or it has at least $C^{1-\delta}$ common neighbours in $X$. The triangles are edge-disjoint within a round. No outsider pair repeats across rounds. Counting exceptional occurrences, all but $2\eta n$ outsiders therefore have $\Omega(C^{1-\delta}g(C))$ distinct partners over the rounds. This conclusion concerns the short-pattern family only. If $X$ is small the exceptional allowance can exhaust it.

## 5. Exchanges and exclusions

The new threshold propagates without changing the choice of extremal order.

* For [robust triangle packings](RobustTriangles.md#2-robustness-at-ramsey-order), use (1) on each successive remaining base. The disjoint singleton or pair blockers force at least $\Omega(g(C))$ new omissions at each greedy step. The allowable initial deficit is linear in the exceptional fraction as required there. For $q=o(C/\log C)$ this gives $\Omega(g(C))$ disjoint triangles in all but the prescribed fraction of records after any permitted common exclusion.
* In the [simultaneous rectangle proof](PersistentOmissions.md#3-a-simultaneous-rectangle-in-one-maximum) the short list now has length $O(C/g(C))$. For $q=O(\sqrt C)$ one obtains $\Omega(g(C))$ rows and $\sqrt C\exp(-O(g(C)))=C^{1/2-o(1)}$ columns, with all distinct tips in one witness maximum.
* Against any fixed number of prescribed maxima, take $2k$ disjoint blockers per candidate with $k=\Omega(g(C))$ via (1), discarding a sufficiently small fraction at each maximum. The [private-label sampling proof](FirstOmissions.md#2-privacy-at-ramsey-order) applies unchanged. Sampling with probability a sufficiently small constant times $1/C$ spoils at most $k$ blockers per maximum with positive conditional probability, and leaves $\Omega(C/\log C)$ independent labels. Every subset costs at least $k$ omissions per label on each prescribed maximum.

The outstanding case for upgrading (1) to a full logarithm is unbounded competition in the links. Section 4 constrains the regime of patterns of order $g(C)$. It does not exclude intermediate growth between $g(C)$ and $\log C$, and none of these bounds yet gives an enlargement or mark descent.

[Exact checks](link_splitting.py) cover the conditional updates, overlapping independent sets, class removal, the residual edge bill and safe insertions on small graphs. These are paper arguments. The checks do not prove the asymptotic statements or certify the external independence theorem.
