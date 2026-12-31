# Separating each competing pair once

**Result.** At Ramsey order there is a joint logarithmic lower bound on the cost of distributing conflicts among shared deletion requests. Each required pair may be handled at **any one** common request. Each relevant triangle may choose **any one** of its sides. For a fixed positive fraction of outsiders, no distribution over the points of one near-maximum can achieve uniformly sublogarithmic cost. This includes many cases in which every individual link has high fractional chromatic number.

The bound is on the number of requests **plus a colouring cost**. It implies a full logarithmic request bound for bounded-cost assignments. Without them the unconditional blocker count from [LinkSplitting](LinkSplitting.md) still applies. Section 4 constructs a family with large local competition graphs which admits a very cheap joint assignment.

## 1. Finite separation rule

Let $G$ be four-clique-free of safe rank at most $C$. Keep the original bare edges and triangles as conflicts. Let $S$ be safe of size $C-a$, and let $X$ consist of $N>0$ outsiders. Give each $x$ a deletion set $D_x\subseteq S\cap N(x)$ permitting $x$ to enter. An index $t$ means one point of $S$, and $X_t=\{x:t\in D_x\}$.

At each $t$ prescribe any distribution on subsets of $X_t$, with positive inclusion probabilities $\pi_{tx}$. Subsets can contain adjacent vertices. Call an edge $xy$ of $G[X]$

* **free** if $D_x\cap D_y=\varnothing$,
* **separated** if at some common index $t$ the probability of including both is zero,
* **pending** otherwise.

Write $e_0$ for the number of free edges. Count only the following unpaid conflicts.

1. $R$ counts pending pairs with a common neighbour in $S-(D_x\cup D_y)$. A pending pair cannot be bare because it has a common requested tip.
2. $U$ counts triangles in $X$ with all three sides pending.

Choose $r>1$ and put
$$
 M_x=\prod_{t\in D_x}\frac r{\pi_{tx}},\qquad M=\max_{x\in X} M_x .
$$
For any $0<\rho\le1/M$,
$$
 \boxed{\quad
 \rho N f\left(\frac{2\rho}{N}
    (e_0+M^2R+\rho M^3 U)\right)\le a+|S|/r .
 \quad} \tag{1}
$$
Here $f(d)=c\log(d+2)/(d+1)$ is the decreasing convex average-degree independence estimate from [Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5), used as an external preprint input.

Independently at each point delete it with probability $1/r$ and, upon deletion, draw its subset. An outsider qualifies if every request was deleted and included it. Its probability is $1/M_x$. Thin qualified outsiders independently with probabilities $\rho M_x$. Every outsider now has probability $\rho$. Free pairs survive with probability exactly $\rho^2$ by disjointness of their trials. Separated pairs never survive, even if they always agree at every other common point.

Keep all surviving free edges, all surviving pairs counted in $R$, and one edge per surviving triangle counted in $U$. The expected edge count is at most $\rho^2(e_0+M^2R+\rho M^3 U)$ by the final thinning alone for the last two terms. An independent subset of this graph fits beside the undeleted part of $S$. Indeed one entrant is certified individually. With two entrants any surviving conflict has a free edge or a compulsory pending pair. With three entrants either a free edge or the chosen triangle edge prevents the conflict. Taking the independence bound and averaging with weights proportional to the order of each outcome gives (1) by Jensen, since expected order is $\rho N$ and expected deletions are $|S|/r$.

## 2. How many conflicts must remain

Fix $0<\delta<1$ and $0<\eta\le1$. Suppose $n=|G|\ge M(C)=R(3,C+1)-1$ (the Ramsey function is distinct from the sampling multiplier $M$). For suitable $r$ and $\xi>0$, if $a\le\xi C$ and $N\ge\eta n$, then for sufficiently large $C$
$$
 \max_x \log M_x\le(\delta/8)\log C
 \quad\Longrightarrow\quad
 R>NC^{1-\delta}\quad\text{or}\quad U>NC^{2-\delta}.              \tag{2}
$$

Otherwise set $\rho=C^{-1+\delta/2}$. Since neighbourhoods are safe, $2e_0\le NC$. The other terms in parentheses in (1) are $o(NC)$. Hence the left side is at least $\rho N f(2\rho C)\ge c_1\delta N\log C/C\ge c_2\delta\eta C$ for absolute constants, using the [Ramsey lower bound](https://arxiv.org/abs/1302.6279). Take $1/r$ and $\xi$ smaller than $c_2\delta\eta/3$. This contradicts (1).

The same assertion holds **inside every** subset of $\eta n$ or more low-cost outsiders by intersecting all the sampled subsets with it. In particular, except for fewer than $\eta n$ low-cost outsiders, each is incident to more than $C^{1-\delta}$ pending pairs of the first kind or more than $C^{2-\delta}$ fully pending triangles. Otherwise restrict to the simultaneous low-incidence exceptions and apply (2). The subset and costs here refer to one fixed collection of distributions.

Both obstructions use actual original cliques.

* Each counted pair $xy$ has a requested tip $t$ and a tip $w$ retained by both individual patterns. They are distinct and nonadjacent, giving two triangles on $xy$. The second tip might be lost to some other deletion in the random trial.
* In a counted triangle $xyz$ the three intersections $D_x\cap D_y,D_y\cap D_z,D_z\cap D_x$ are nonempty and pairwise disjoint. A point in two intersections would complete a four-clique. Thus one can exhibit three distinct base tips, one on each side. Within the triangle, each such tip sees exactly its own two endpoints.

For an actual opposite-endpoint record $S_x=W_x-\{x\}$ from [OppositeEndpoints](OppositeEndpoints.md), the other maximum contains $(S\cap S_x)\cup\{x\}$ when $S$ is the prescribed maximum and the selected label lies outside $S$. Thus one may choose $D_x$ to be the neighbours of $x$ among the omissions, or any subset hitting all its blockers. This gives the test on the same witnesses. The obstruction is conditional on the costs being small.

## 3. Assignments and their cost

Start with all nonfree edges. Include every compulsory nonfree pair and choose one side of each triangle having no free side. Assign every included edge once to a point in the intersection of its two requests. Write $J_t$ for the graph on $X_t$ of edges assigned to $t$.

Take any fractional colouring of each $J_t$, normalized to a probability distribution on independent subsets. Its inclusion probabilities are at least the reciprocal of its total weight. Every assigned pair is separated, so $R=U=0$. Conversely, if $R=U=0$, each compulsory nonfree pair and at least one side of every triangle without free sides is separated. Choose a separating coordinate for each such pair, consistently on repeated pairs. The original distributions are supported on independent sets of the resulting $J_t$. Thus this allocation captures exactly the zero-residual version of the test.

With $a\le\xi C$ and constants from (2), for **every** allocation all but fewer than $\eta n$ outsiders satisfy
$$
 \boxed{\quad
 |D_x|\log r+\sum_{t\in D_x}\log\chi_f(J_t)>(\delta/8)\log C .
 \quad} \tag{3}
$$
Use optimal fractional colourings, with value one on nonempty edgeless graphs, and restrict to the cheap outsiders if necessary. More precisely, if $v_{tx}$ are any numbers in $(0,1]$ individually realized or exceeded by a single distribution per point, the same conclusion holds replacing $\log\chi_f(J_t)$ by $\log(1/v_{tx})$ when those distributions are supported on independent sets of $J_t$. For example isolated users can be included with certainty.

Consequently if there is an assignment into uniformly bounded fractional chromatic number, typical request size is $\Omega(\log C)$. An especially simple test gives every incident request a bit. Every compulsory shared pair must disagree somewhere on its common points, and every triangle without a free side needs one such disagreement. This is equivalent to a bipartite assignment by taking the bits as shores. The individual graphs $G[X_t]$ may all be far from bipartite.

For the [blocker patterns](LinkSplitting.md#3-blockers-in-one-safe-set) consisting of bare neighbours and endpoints of a maximal matching, a bounded assignment gives the full logarithmic alternative for bare degree or matching size. More generally, if $|D_x|\le K\log C/\log\log C$, (3) requires the geometric mean of the assigned fractional chromatic numbers along a typical pattern to exceed $(\log C)^{\delta/(16K)}$ for sufficiently large $C$. Empty patterns are already exceptional. This is a joint constraint on every assignment, with the exceptional set allowed to vary.

## 4. Local high chromatic number need not survive assignment

Here is a control with all edges marked. Take a triangle-free graph $B$ on $m$ vertices without isolates and replace each vertex $v$ by an independent class of $d$ outsiders, joining classes completely along edges of $B$. Call the resulting graph on $X$ the blow-up. Choose $b\ge\lceil\log_2 m\rceil$.

Build the base $S$ from the following vertices and add exactly the specified contacts.

* A point $z$ and $b$ centres $t_j$ see every outsider.
* For each $j,v$ use two satellites, each adjacent to $t_j$ and every outsider of class $v$.
* For each outsider $x$ add two private adjacent points, both seeing $x$.

All edges are marked. In particular the universal contacts have tips because $B$ has no isolates. There is no four-clique: common base neighbours of adjacent outsiders are independent, the outsider graph is triangle-free, and the base itself is triangle-free. Thus $S$ is safe. Each included outsider requires an omission in its own private pair, so $S$ is maximum of size
$$
                 C=1+b+2bm+2md.
$$
A minimum entry pattern consists of one private point and all centres. Indeed for each centre the two satellite blockers cost two omissions if that centre is kept. Every centre is therefore forced in **every** minimum pattern. All outsider edges are compulsory via $z$.

At every centre the user graph is the entire blow-up, with fractional chromatic number at least $m/\alpha(B)$ by counting. Nevertheless encode the classes by distinct $b$-bit words and assign each outsider edge to the first differing coordinate. Every assigned graph is bipartite. Each edge is handled once even though every centre sees the same edge.

For explicit asymptotic scales there exist choices with $b=\Theta(\log C/\log\log C)$, fractional chromatic number at every centre larger than any prescribed fixed power of $\log C$, and degrees in each centre's user graph between $C^{1-o(1)}$ and $o(C)$. Here are details so the control does not require a graph construction conjecture.

For an integer $u$ take $u^5$ vertices and independent edge probability $u^{-4}$. With probability tending to one there are at least $u^6/3$ edges and maximum degree at most $2u$ by binomial concentration. Expected triangle count is at most $u^3/6$, so with high probability there are at most $u^4$ triangles. For $s=\lceil20u^4\log u\rceil$ the expected number of independent $s$-sets is at most
$$
            \exp\{s\log(eu^5/s)-u^{-4}s(s-1)/2\}=o(1).
$$
Fix an outcome with all these properties. Remove one vertex per triangle and then peel vertices of current degree less than $u/8$. This spends at most $2u^5+u^6/8$ edges. The remaining $B$ has $m=\Theta(u^5)$ by its maximum degree and remaining edge count, and $\alpha(B)\le s$. Set $d=\lceil\exp(u^{1/p})\rceil$ for any fixed $p>1$, and $b=\lceil u^{1/p}/\log u\rceil$. Then $\log C\sim u^{1/p}$ and $m/\alpha(B)=\Omega(u/\log u)$. Taking $p$ larger than the desired power proves the assertion.

The order is $C+md=\Theta(C)$, below Ramsey order. No global edge essentiality is claimed. This control separates local and assigned competition, without deciding whether a cheap assignment always exists at first-failure order. In particular it does not prove the unconditional logarithmic bound or the universal comparison.

[Finite checks](joint_separation.py) test the probability calculation, both residual types, deletion compatibility, and the common-centre example. These are paper arguments using the stated independence input.
