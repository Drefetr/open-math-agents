# Testing a whole region without individual blocker lists

At the full opening, the [weighted template](WeightedTemplate.md) pays for centre lists on a prescribed family. Here each site uses **all available contacts in a region**. A failed site then certifies individual compatibility of its centre with almost the entire old selection. The bill for previous sites depends on the size of the region, regardless of how many selections it supports.

This gives a finite order-gain test at all deficits. Near the last affordable rank it forces exponentially many separated maximal selections in the original opening, unless one of them escapes the region. We may use up to $b$ extra deletions chosen after the opening.

## 1. Finite test

Let $G$ be four-clique-free on $n$ points of safe rank at most $C$. Delete $k$ vertices to form $H_0$. Take a triangle-free template $Q$ on $m>k$ vertices with independence $b$ and independent group counts $i_j(Q)$. Delete a further $Z$ of size $p\le b$ to form $H=H_0-Z$. Use any $W\subseteq V(H)$ and a pool $P\subseteq V(H)$ such that
$$
              |N_H[x]\cap W|\le L\quad(x\in P),\qquad
              N=|P|-p(C+1)>0 .
$$
A safe set avoids bare edges and triangles of the indicated graph. Let $f(a)$ be a nondecreasing upper bound for the number of outsiders individually compatible with **any** safe set of $H$ of deficit at most $a$. One may always use $f(a)=(C+1)a$. Independent groups of individually compatible outsiders can join the set simultaneously, and degrees are at most $C$ by neighbourhood safety.

For a safe $U$ of $H$ put
$$
 d=C-|U|,\qquad t=|U-W|,\qquad
 \rho(U)=\min\left(1,\frac{C+f(d+t+2bL)}{N}\right).
$$
If
$$
       \sum_{\substack{U\ {\rm safe\ in}\ H\\0\le d<b}}
              i_{d+1}(Q)\,[2\rho(U)]^{d+1}<1,                     \tag{1}
$$
there is a graph of order $n-k+m$ at cap at most $C$. The sum is over **all** safe selections of those sizes. Section 3 controls the cost of passing to maximal selections.

### Construction

Choose $p$ independent labels $X$ successively and uniformly from $P$, avoiding the closed neighbourhoods of earlier labels. Match them to fixed distinct independent sites of $Q$ in draw order. In a fixed site order choose each centre independently and uniformly from $P$ with replacement. At site $v$ of centre $x$ install the row
$$
        (N_H(x)\cap W)-\left(X\cup N_H(X)\cup
                    \bigcup_{w\sim_Q v,\ w\ {\rm earlier}} R_w\right)
                  =R_v,                                         \tag{2}
$$
where $N_H(X)$ is the union of the open neighbourhoods. Use the [matched construction](NeighbourhoodReservations.md#2-a-finite-construction). Join sites to their rows. For a label $y$ matched to $v$ add $yv$ and a new vertex adjacent precisely to $N_H(y)\cup N_Q(v)$.

Each row lies in one old neighbourhood, adjacent rows are disjoint and every row avoids the labels and their neighbours. Thus the old bare edges persist, the template and matched edges remain bare and no four-clique occurs. Within a new vertex's neighbourhood only old edges tipped by its label can occur. Restore the label for a selected new vertex if the label was absent, otherwise count its matched site as additional. The old part $U$ stays safe because bare contacts and triangle blockers are copied and labels independent. The actual and additional sites form one independent set, the counted size is exact and restored labels do not change row tests. The order is $|H|+m+p$.

### Conditional probability

Fix $U$ before the draws. For an excess decoding to $U$, choose $d+1$ of the counted sites and specify for each its actual or additional role. An additional role requires the corresponding label to lie in $U$, of conditional probability at most $C/N$ at that draw. A role without a matched label is impossible.

At an actual site, condition on all labels and earlier centres. Restrict $U$ to $W$ and remove the closed label neighbourhoods and earlier adjacent rows. This loses at most $t+(p+b)L\le t+2bL$ points by the closed-neighbourhood hypothesis. Call the result $D$. For a centre outside $D$ any blocker on $D$ prevents selection of the site. A bare neighbour at the centre is isolated in its row and gives a bare contact, and a pair gives an actual triangle. Centres in $D$ cost at most $C$ exceptions. Thus the conditional probability of passing this test is at most $\rho(U)$ for every history. This uses exactly the contacts available at the time of the draw. Even if the final decoded set depends on later sites, the necessary tests for the fixed $U$ are measurable at their respective draws.

Multiply the conditional bounds in order, allowing arbitrary intervening draws. Sum over at most $2^{d+1}$ role specifications, the independent groups and $U$. This proves (1). No disjoint blockers across sites, even within one selection, were assumed.

## 2. A small probability at the Ramsey boundary

Use $G$ of maximum order $n=L(C)>M(C)$ at a least failure, $\sqrt C\le k\le C$, $b$ least with $M(b)>k$ and $Q$ of order $m=M(b)$. Write $l=\log C$. For some absolute $\epsilon>0$ and all sufficiently large $C$, use any $Z$ as above and **any** $W$ of size at most $C^{1+\epsilon}$.

Take the pool of vertices with $|N_H[x]\cap W|\le L=\lceil K C^\epsilon l\rceil$. Summing the incidences gives at most $(C+1)|W|$. By [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex), $n=\Omega(C^2/l)$, and $b=O(\sqrt{Cl})$. Thus $N\ge n/3$ for a suitable constant $K$.

For every safe $U$ in the range
$$
                  b/2\le d<b,\qquad t\le C^{1/2+\epsilon},        \tag{3}
$$
the summand in (1) is at most $\exp(-\gamma_0 b l)$ for an absolute $\gamma_0>0$. Indeed use the elementary $f$ and $j=d+1$ to obtain
$$
            \rho(U)=O\big((b C^\epsilon l+C^{1/2+\epsilon})l/C\big).
$$
By [independent group counting](SharedTemplate.md#2-counting-independent-site-groups), $i_j(Q)\le (K' m/j)^j\exp(-\gamma j^2l/b)$. Now $m\le2C$, $m/b=O(b/\log b)=O(\sqrt C)$, so
$$
              (m/j)\rho(U)=O(C^\epsilon l^2).
$$
Choosing $0<\epsilon<\min(1/8,\gamma/8)$ gives the claimed exponential bound. This argument also bounds the probability of any decoded excess in the range (3) by the number of such selections times $\exp(-\gamma_0 b l)$, independent of behaviour elsewhere.

## 3. An escape or exponentially many maximal selections

For some absolute $\sigma>0$, in the setup of Section 2 at least one of the following holds for **every** choice of $Z,W$.

1. Some inclusion-maximal safe $T$ of $H_0$ with $d(T)+|T\cap Z|<b$ has
   $$
                d(T)+|T\cap Z|<(1-\sigma)b
           \quad\text{or}\quad |T-(W\cup Z)|>C^{1/2+\epsilon}.
   $$
2. At one pair of integers $(d,z)$ with $(1-\sigma)b\le d+z<b$, there are at least $\exp(\sigma b\log C)$ inclusion-maximal safe $T$ of $H_0$ of deficit $d$ with $|T\cap Z|=z$. Their traces **outside $Z$** differ pairwise in more than $\sigma b$ points in symmetric difference.

To prove it, assume the first alternative fails. Every safe $U$ in (1) extends to an inclusion-maximal safe $T$ of $H_0$. We have
$$
             U\subseteq T-Z,\qquad
             d(U)=d(T)+|T\cap Z|+|(T-Z)-U| .
$$
Thus (3) holds for $\sigma<1/2$, and the last difference has size less than $\sigma b$.

For each pair $(d,z)$ take a maximal separated list as in the second alternative. If this alternative fails, every $U$ in (1) differs from some listed $T'-Z$ by at most $2\sigma b$ points. Counting the possible differences on the entire graph gives at most
$$
      (b+1)^2\exp(\sigma b l)\sum_{a\le2\sigma b}\binom na
                          \le\exp(7\sigma b l)
$$
such $U$ for large $C$, since $n\le C(C+1)$ by greedy colouring. Choose $0<\sigma<\min(1/4,\gamma_0/10)$. Then (1) gives an order gain, impossible.

**When $Z$ is empty the separation may be required inside $W$.** Group the tests for (1) by $d(U)$ and $U\cap W$. There are no additional roles. Each actual-site test uses only that trace and the earlier rows, with the same upper bound from (3) for any realized trace. The count above works on $W$ with an extra factor $b+1$ for the deficit. For general $Z$ the additional roles require membership of labels in $U$ even outside $W$, hence we retained full differences off $Z$.

## 4. The same assignment can handle a partial cover

In Section 3 we may discard all maximal selections covered by **one** list using the set and margin conditions of [WeightedTemplate, Section 1](WeightedTemplate.md#1-the-weighted-theorem) with the same $Z$ and
$$
                          \sum_i e^{-\lambda s_i l/b}<1 .
$$
Here use a sufficiently small constant $\lambda<\epsilon/2$ and the corresponding large threshold constant for $s_i$. Thus a discarded $T$ has $|A_i\cup T|\le C+|A_i\cap Z|-s_i$ for some listed safe set $A_i$ of deficit at most $b$. Both alternatives are now asserted on the **uncovered** family. We justify the simultaneous assertion since two different successful assignments would not suffice.

Enlarge $W$ temporarily to $W'=W\cup\bigcup_i(A_i-Z)$. There are fewer than $C^\lambda$ sets, so $|W'|\le2C^{1+\epsilon}$. Keep the original $W$ for measuring escape and separation. Restrict both labels and centres to closed incidence at most $L$ on $W'$, increasing the absolute constant in $L$ so this loses at most $n/8$ candidates. In [the weighted construction](WeightedTemplate.md#3-one-assignment-at-all-prices) choose the labels uniformly from the eligible candidates at every step. At least a constant fraction of $n$ remain for every history, since the total incidence cutoff there can also be chosen to lose at most $n/8$ and the list exceptions cost $o(n)$. The label tests of Section 1 therefore still have probability $O(C/n)$ per prescribed position.

Conditional on the labels, keep the common pool with fixed blocker lists on the trimmed sets from that construction. At each site sample uniformly from the pool subject to its **fixed lists** missing all earlier adjacent rows. This removes at most $bLC=o(n)$ choices since all listed points are neighbours of the centre. Install (2) on $W'$. The lists survive because they already avoid the labels and their neighbourhoods. Enlarging a row within one neighbourhood preserves its designated bare singletons and triangle blockers. The bound on joint probabilities used in the [short record proof](SharedTemplate.md#3-a-short-certificate-for-a-common-omission-set) still holds with factor $2^j$ relative to independent pool draws, since the pool has order $\Omega(n)$. Hence with probability $1-o(1)$ the weighted tests pass simultaneously. They preclude every excess whose decoded $U$ extends to a covered $T$.

For the other extensions the conditional site tests still use a denominator $\Omega(n)$. We may test only the points of $U\cap W$ left after the exclusions in (2), since every surviving contact there is installed and bare singletons remain bare under enlargement. Thus the probability estimates of Sections 2 and 3 are unchanged up to absolute factors in the base of the power. If both alternatives failed on the uncovered family, the probability of any such excess would be $o(1)$ too. This proves the assertion, including the stronger trace separation for empty $Z$.

## 5. Consequence for a dispersed family

Fix $Z$ and an optional partial cover from Section 4. Suppose all the remaining maximal selections have $d(T)+|T\cap Z|\ge(1-\sigma)b$. Either the exponential alternative holds, or we can take at least $\lfloor C^\epsilon\rfloor$ maximal selections of deficit below $b$, all uncovered and each contributing more than $C^{1/2+\epsilon}$ points outside $Z$ and all earlier selections. Apply Section 3 with $W$ the union of earlier selections minus $Z$, of size at most $C^{1+\epsilon}$. The same $Z$ is used throughout. For $Z=\varnothing$ either some such region already has the exponential family separated on that region or the fresh-point conclusion holds.

The near-boundary condition is substantive. If $d(T)+|T\cap Z|$ is much smaller, extending a decoded selection can add many points. The count of those omissions may exceed the independent-group saving. Neither this case nor the existence of the two large families is ruled out. The full comparison remains open.

[Finite checks](regional_rows.py) compare actual output excesses with the necessary site tests, including histories with deleted supports, previous rows and additional sites.
