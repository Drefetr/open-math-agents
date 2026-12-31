# Paying each omission once

A triangle blocker can offer two ways to pay. We can record the chosen point **only when first paid**, even if arbitrarily many later sites use it. The last draw of a connected search then faces one already determined request. This removes the row length from the failure count in [LocalLabelCosts](LocalLabelCosts.md). A local lemma also removes the factor for the choice of the first site.

The resulting bound applies to every opening $k\le c C/\log C$ for a small absolute $c$, including exact maxima. With the least possible Ramsey depth $b$ it forces at least $\Omega(C/(b\log^2 C))$ separated selections. More generally it prices overlap by the chance that two actual rows meet. There is no auxiliary deletion or matched label in this argument.

## 1. Finite statement

Let $H$ be the induced remainder after deleting $k$ vertices from a maximum-order four-clique-free graph of safe rank at most $C$. Use intrinsic safety in $H$ throughout, excluding bare edges and triangles. Let $Q$ be any triangle-free graph of order $m>k$, independence number $b$ and maximum degree $\Delta$. Choose a region $W$ in $H$ and a nonempty pool of $N$ centres in $H$. Write
$$
 p=\max(C/N,1/\sqrt N),\qquad
 \rho=\Pr[N_H(x)\cap N_H(y)\cap W\ne\varnothing]
$$
for independent uniform pool draws with replacement. In particular $\rho\le |W|(C/N)^2$ since every neighbourhood is safe.

Cover all inclusion-maximal safe $T$ of $H$ with $C-|T|<b$ by safe representatives $B_i$ in $H$. A representative covers when $|T-B_i|\le u_i$. Use nonnegative integer radii and put
$$
 a_i=C-|B_i|,\quad t_i=|B_i-W|,\quad
 r_i=a_i-u_i+1\ge1,\quad
 z_i=Kmp\left(1+\frac{1+a_i+t_i}{r_i}\right)
$$
for an absolute constant $K$. Then
$$
 \boxed{\displaystyle
       4\Delta\rho+\frac1m\sum_i\sum_{j=r_i}^{b} j z_i^j
                        \ \ge\ \frac14 .}                         \tag{1}
$$
The statement only needs the order maximality at cap $C$. In particular the input need not be minimal in its number of marks. The two terms pay respectively for adjacent row intersections and for groups of sites failing on one representative.

## 2. One exceptional set for all request lengths

For safe $D$ of deficit $A$ in $H$, exclude $D$ and at most $4CA$ further points. This can be done so that **simultaneously** for every $P\subseteq D$, at most $O((1+|P|)^3)$ unexcluded points can individually join $D-P$ safely.

Use the [popular request argument](OmissionForest.md#2-removing-popular-short-requests) with varying sizes. While possible remove a group of $4s$ independent remaining outsiders admitted by a common request $P$, where $s=\max(1,|P|)$. Independent outsiders admitted individually can join simultaneously, since all forbidden sets are cliques. For total removed order $R$, retain each whole group independently with probability $1/(2C)$. Expected surviving vertices minus surviving edges is at least $3R/(8C)$ since all edges run between groups and degrees are at most $C$. Delete an endpoint of each surviving edge. The result can join $D$ after the union of the retained requests, giving expected size at most $A+R/(8C)$. Thus $R\le4CA$. At termination each request admits a set of independence less than $4s$. Its neighbourhoods are triangle-free of independence less than $4s$, hence of order $O(s^2)$ by the elementary Ramsey bound. Greedy colouring finishes the proof.

## 3. A search using private blockers

Draw one centre independently per site. Its row consists of all its neighbours in $W$. Fix one representative and suppress $i$. At each site list all blockers of its centre on $D=B\cap W$ in $H$, namely bare neighbour singletons and the other two vertices of a triangle. Give centres inside $D$ empty lists. Write $\tau(J)$ for the minimum number of points hitting all blockers listed on $J$.

For any fixed $j$ sites the probability that they form an inclusion-minimal group with $j-\tau(J)\ge r$ is at most
$$
                [K_0 p(1+a+t+j)]^j .                            \tag{2}
$$
Here $r\ge1$. Minimality gives $\tau(J)=j-r$ and $\tau(J-v)=\tau(J)$ at every site. Fix a minimum hitting set $P$. Each point $w\in P$ has **two distinct sites** each listing a blocker whose intersection with $P$ is exactly $\{w\}$. Otherwise deleting the sole such site would allow $w$ to be dropped.

Call a centre exceptional according to Section 2 for $D$, with $A=a+t$. Process sites in groups, keeping all previously paid points. Use fixed tie breaking.

1. Start a group with an exceptional unprocessed site if any exists, otherwise any unprocessed site.
2. At a site take the first blocker still unhit by payments. Pay a point in its intersection with $P$. Repeat until the site is covered.
3. If an unprocessed site has a blocker containing a paid point, visit the first such site and repeat step 2. Otherwise close the group and start another if needed.

At group closure no remaining blocker sees any payment so far. A freshly paid point must have an unprocessed private site, since any previously processed private site would already have forced that payment. Thus **the last site of each group makes no payment**. All its blockers are hit by the payments of this group, without using earlier groups. This argument allows blockers meeting $P$ twice and does not require a fixed graph of private incidences to be connected.

### Recording the search

The choice of exceptional roots looks ahead. We count records first and then expose independent draws, with no conditioning on this look-ahead.

Record the root set, root types, last sites and the payment count at every site. Their total cost is at most a constant to the power $j$ by weak compositions, since at most $j-1$ points are paid. Also record one bit per payment choosing the endpoint of the first unhit blocker. At each nonroot give one pointer to an earlier payment contained in a blocker there. Name it by the paying site and its local payment number, at most $j$ possibilities in total per pointer.

These records require no extra permutation. For roots take exceptional roots first in index order, then ordinary roots in index order, as in step 1. Within a group take the least unprocessed nonroot whose pointer has been paid. This replays step 3 because the next actual site has such a pointer and any earlier indexed site with an available pointer would also have been eligible. A future root cannot have been eligible before closure. Impossible records may be discarded. Counts and pointers fix the order before the draws. At exposure the payment bits reconstruct actual points from earlier and current lists.

### Probability of a record

An exceptional root costs at most $O((1+A)p)$ by Section 2. Every nonroot can be charged $p$ since its centre must see the specified point. For a group with ordinary root all sites are nonexceptional, by the priority in step 1. Use the following charges instead.

* A singleton must join $D$ without omissions, costing $O(1/N)\le O(p)$.
* For a larger group leave the root free. Charge all nonroots except the last by pointers. With $s$ payments in this group, the last centre must join $D$ after the **specific** $s$ payments already exposed. By Section 2 this costs $O((1+s)^3/N)\le O((1+s)^3p^2)$, paying also for the free root.

The product of the factors $(1+s)^3$ is at most $8^j$ since the payment counts sum to at most $j$. Independence justifies multiplication for each fixed record, testing only the stated necessary conditions. Including the pointer choices gives (2).

## 4. Avoiding the failures simultaneously

Use one bad event per edge of $Q$ for its two rows meeting. For each representative use one bad event per independent group of size $j\ge r_i$ for the minimal failure in (2). Events on disjoint site sets use disjoint random variables. Give each event of size $j$ weight $2^j$ times its probability. The sum of weights through any site is bounded by the left side of (1), since there are at most
$$
              {m-1\choose j-1}\le (j/m)(em/j)^j
$$
groups through it and $j\ge r_i$. This fixes the absolute constant $K$.

If (1) fails, the product of one minus the weights of the neighbours of each event is at least $(3/4)^j$, by grouping them at its sites and using the sum bound. Hence simultaneous avoidance has positive probability. For completeness, conditional on avoiding any list of other events the event probability is at most its weight. Induct on list size, dropping neighbours from the conditioning numerator by independence from the remaining list, then bounding the denominator for avoiding those neighbours by the product of one minus their weights via shorter conditioning lists. Positivity follows successively.

Install $Q$ with its assigned rows on $H$. Each row lies in a single neighbourhood, so induces no triangle and contains no old bare edge. Adjacent rows are disjoint. Thus there is no four-clique, old bare edges persist, and template edges stay bare. Each listed pair forms a triangle at the site and each listed singleton is isolated in the row, hence bare to the site.

Any safe excess gives an old safe part $U$ and independent sites $J$ with $|J|>C-|U|$. Extend $U$ to a maximal $T$ and choose a covering representative. The omitted points $B_i-U$ hit all blockers on $J$ and
$$
 |B_i-U|=C-|U|-a_i+|U-B_i|\le |J|-r_i .
$$
A minimal failing subgroup would have occurred. This proves cap at most $C$ and therefore contradicts maximality by the gain $m-k>0$.

## 5. Consequences at Ramsey order

Now take maximum order above $M(C)$, $l=\log C$ and any $k\le c C/l$ for a small enough absolute $c$. Use the whole remainder as pool. By [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex), $p=O(l/C)$. Take the least $b$ with $M(b)>k$ and use a triangle-free Ramsey template of order $m=M(b)$, so $\Delta\le b$ and $m\le k+b+1$. The latter follows by removing a closed neighbourhood. Thus $mp$ can be made arbitrarily small uniformly for large $C$.

**Dispersed representatives.** Every cover with $u_i\le\lfloor a_i/2\rfloor$ requires
$$
                       \Omega\left(\frac{C}{b l^2}\right)
$$
representatives. Indeed for $q$ representatives take $W$ to be their union. Then $4\Delta\rho=O(q b l^2/C)$ and $z_i=O(mp)\le1/2$. Each inner sum divided by $m$ is $O(p)$, proving the assertion. Taking a maximal separated list at each deficit $a<b$ therefore gives at least this many selections in total. Within each list the symmetric differences exceed $\lfloor a/2\rfloor$. Exact maxima are allowed, and different lists may have different sizes.

**Concentration in one region.** For any $W$ of order at most $c_1 C^2/(b l^2)$ with $c_1$ sufficiently small, take the same maximal lists. Put $D_*=C/(m l)$. If all relevant maximal selections satisfy $|T-W|\le F(a+1)$ at deficit $a$, set $\theta=K_1(1+F)/D_*$ with $K_1$ large enough. For $\theta\le1/4$, writing $q_a$ for the list sizes gives
$$
                \sum_{a<b} q_a(a+1)\theta^{1+\lceil a/2\rceil}
                           \ \ge\ c_2 m .
$$
Indeed $4\Delta\rho\le1/8$, $r=1+\lceil a/2\rceil$, and the geometric tails in (1) give this estimate. For $F=0$ this forces $\Omega(C/l)$ selections even if every deficit is zero. For positive deficits the same payment falls exponentially with depth.

**Varying the template.** One can also use $m=k+1$ independent sites, allowing $W=V(H)$ since $\Delta=0$. This forces $\Omega(C/l)$ representatives with the same half-deficit radii through the larger range $0\le a\le k$. Equation (1) keeps the tradeoff for intermediate templates.

The obstruction at $k$ proportional to $C$ persists. Even with very small regions the present count pays $mp$ in the base, which can grow like $\log C$. The separated families at smaller openings have also not been ruled out. This is a symbolic paper result.

[Checks](private_payments.py) test private witnesses, replay with two-way choices, and the simultaneous event bound on finite controls.
