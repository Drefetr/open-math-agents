# Direct Ramsey recovery from local trace frequency

[SurplusGroups](SurplusGroups.md) used a common partition into groups. Here one contact can serve a whole neighbourhood in each of several Ramsey graphs. No partition has to make the traces nearly rainbow. The number of traces can be arbitrarily large.

**Theorem.** Let $H$ be four-clique-free of safe rank at most $c$, with safety excluding triangles and bare edges in $H$. Suppose a family $\mathcal A$ of $u$-sets has independent union $R$ and maximum point frequency at most $D\ge1$. For every safe $T$ of deficit $d=c-|T|<u/2$ suppose
$$
                       |A-T|\le d \quad\text{for some }A\in\mathcal A.       \tag{1}
$$
The optimal universal number of triangle-free sites that can be added with bare contacts only to $R$, retaining $H$ at cap $c$, is
$$
           \boxed{\quad\Theta\left(u+\frac{u^2}{\log(2uD)}\right).\quad}     \tag{2}
$$
Here $u$ is a positive integer. In particular for $D$ polynomial in $u$ we recover the full Ramsey scale. Section 4 supplies independent contacts starting with a graph on the proposed points. Section 5 gives the consequence for a maximum-order first failure, including deletion and separation.

## 1. A triangle-free graph with expanding small sets

For all sufficiently large integers $r$ there is a triangle-free graph $Q$ with absolute constants such that
$$
 |Q|=\Theta(r^2\log r),\qquad \alpha(Q)\le K r\log r,\qquad
 \frac{|N_Q(J)|}{|Q|}\ge \kappa |J|/r\quad(1\le |J|\le r).              \tag{3}
$$
Here $N_Q(J)$ is the union of open neighbourhoods. We give details because a bound on the independence number alone would not justify the sampling below.

Use [Bohman, The triangle-free process, Theorems 4 and 5 and equations (2)–(3)](https://arxiv.org/pdf/0806.4375#page=4). On $n=\lceil r^2\log r\rceil$ vertices stop after $m=\lfloor\mu n^{3/2}\sqrt{\log n}\rfloor$ steps, $\mu=1/32$. With high probability the graph has independence at most $\gamma\sqrt{n\log n}$ and the trajectory estimates of Theorem 4 hold throughout. We need codegree $O(\log n)$, so we sharpen the stated $\log^2 n$ cutoff directly from the partial-pair estimate.

At step $i$, write $t=i/n^{3/2}$. On the good history the open-pair count is at least $e^{-4t^2}n^2/4$. For every **nonedge** $xy$, including closed pairs, the number of points adjacent to one end and open to the other is at most $(4t+1)e^{-4t^2}\sqrt n$. Both follow from the paper's error functions since $n^{-1/6}\exp(45t^2+40t)=o(1)$ uniformly. An edge has zero codegree. For a fixed pair, a codegree increment has conditional probability at most $4(4t+1)n^{-3/2}$, by uniform choice of the next open pair. Count increments only until the first bad history. The sum of these deterministic upper bounds is $O(\log n)$. Iterating conditional expectations of the exponential of the increment count gives at most $\exp(O(\log n))$, using $1+(e-1)p\le\exp((e-1)p)$. Markov's inequality at a sufficiently large constant times $\log n$ gives failure probability below $n^{-3}$ per pair. Union bound and the trajectory theorem give the required codegree bound together with the independence estimate.

The average degree is $2m/n$ and maximum degree at most $\alpha$ by triangle-freeness. Repeatedly remove vertices of current degree below $m/(2n)$. At least $m/2$ edges remain, hence $\Omega(n)$ vertices. In this subgraph degrees are between constant multiples of $r\log r$ and codegrees are $O(\log r)$. For $j=|J|\le r$, summing $b_v=|N(v)\cap J|$ gives $\Omega(jr\log r)$ and summing $b_v^2$ gives $O(jr\log r+j^2\log r)$. Cauchy–Schwarz proves (3).

## 2. One assignment for all selections

The following argument also allows
$$
                     |A-T|\le d+\eta\min\{u,\log(2uD)\}                \tag{4}
$$
in place of (1) for a sufficiently small absolute $\eta>0$. All logarithms are natural. Write $L=\log(2uD)$. If $u/L$ is bounded by a fixed large constant, install $\lceil u/2\rceil$ independent sites each seeing all of $R$. Every relevant selection meets $R$ by (4), and larger deficits pay for all sites. This gives the required lower bound in this regime.

Otherwise choose $r=\lfloor\epsilon u/L\rfloor$ sufficiently large, with $\epsilon>0$ a small absolute constant. Take
$$
                  l=\left\lfloor\frac{\delta u}{r\log r}\right\rfloor
$$
disjoint copies of (3). Choose $\delta$ small first, then $\epsilon$ much smaller, so the quantity rounded down is at least two. Their union $F$ has $f=\Theta(ur)$ sites and independence at most $K\delta u<u/2$.

For every $x\in R$, independently in each copy choose a uniform vertex of $Q$ and join $x$ to its entire open neighbourhood there. All new edges are bare since $R$ is independent and each neighbourhood is independent. A site edge acquires no tip. For a fixed set of $j$ sites, $1\le j\le r$, each point hits it with probability at least
$$
                 1-\exp(-\kappa j/r)\ge \rho j/r
$$
for some absolute $\rho>0$, by multiplying miss probabilities across copies. For any $A$ the number of hits is binomial of mean at least $\rho uj/r$. The probability that **some** such set gets fewer than $\rho uj/(2r)$ hits from $A$ is at most
$$
            \sum_{j=1}^r f^j\exp(-\rho uj/(8r)).                         \tag{5}
$$
This uses the elementary binomial lower tail. Since $f=O(u^2)$ and $u/r\ge L/\epsilon$, (5) is at most $1/[e(uD+1)]$ for sufficiently small $\epsilon$. The event for $A$ depends only on the choices at its points, sharing variables with at most $u(D-1)$ other events. The symmetric local lemma therefore gives simultaneous success. For clarity, the lemma follows by assigning each event weight $1/(b+1)$ for dependency degree $b\ge1$, using $(1-1/(b+1))^b\ge e^{-1}$. Induction on the size of a conditioning list bounds each event's conditional probability given avoidance of that list by its weight, first discarding neighbours from the conditioning and then charging their avoidance probabilities in the denominator. Degree zero needs only independence.

For $1\le j\le r$, the hit count is at least $j+\eta\min\{u,L\}$ by the choices of constants. **For every larger independent selection take just $r$ of its sites.** They already hit at least $\rho u/2$ points of each $A$, more than the entire independence bound plus $\eta\min\{u,L\}$ by taking $K\delta<\rho/4$ and $\eta<\rho/8$. Thus for an independent selection of $j>0$ sites over $T$ all those hits must be absent from $T$, and (4) pays $j\le d$. This proves the lower bound. The choices of $\rho,\delta,\epsilon,\eta$ can be fixed in that order.

## 3. Why frequency enters logarithmically

We show the worst-case upper bound using the switch host of [SurplusGroups §4](SurplusGroups.md#4-a-sharp-host-with-actual-witnesses). On $2u$ independent labels choose a nonempty list of at most $D$ options of size $u$. Use $2u$ levels with one binary tree on this list per level. With $f'$ options, each level supplies at most $f'$ points, at most $f'-1$ without options. Each option sees exactly the labels outside it and its switch contacts. The graph is triangle-free, the cap is $c=2uf'+u$, and each option occurs as the exact label trace of a maximum. Every selection of deficit $d<u$ uses some option and has at least $u-d$ labels within it, proving (1). Avoiding all labels is possible at size $c-u$.

Consequently any allowable site graph has independence number at most $u$ and hence order $O(u^2/\log(2u))$ by [classical Ramsey growth](RankLoss.md). This suffices for $D\le u^4$ and also for bounded $u$. For $D>u^4$ and large $u$ choose $D$ independent uniform $u$-subsets (round $D$ down if necessary). We may discard repetitions. Put
$$
                 k=\left\lfloor\min(u/2,\log D/(2\log4))\right\rfloor .
$$
Each $k$-set is avoided by a draw with probability at least $4^{-k}$, by exposing its points against the uniform complement. Thus with positive probability every such set is avoided by some option, since $2^{2u}\exp(-D4^{-k})<1$. Every site must hit every option or it can join a maximum. Hence each site uses more than $k$ labels, and each label sees at most $u$ sites by bareness of site edges. The order is at most $2u^2/(k+1)$, as required. The proof permits contacts to **all** $2u$ labels, even outside the option union. The example concerns this interface below extremal order.

## 4. Supplying the independent contacts

Here the proposed sets $A$ have size $w$, maximum point frequency $D$, and their union may induce edges. Suppose its induced maximum degree is at most $\Delta$. There is an absolute $K_0$ such that if
$$
                  w/(\Delta+1)\ge K_0\log(2wD),                          \tag{6}
$$
we can keep $u=\lfloor w/(32(\Delta+1))\rfloor$ points of **each** set with independent total union. Thus if each selection of deficit $d<u/2$ misses at most $d$ points of some proposed set, the resulting sets still meet it, and (2) applies with this $u$. No common initial independent set is needed.

Fix an order of the union. Independently flag points with probability $p=1/(4(\Delta+1))$. Keep a flagged point if no earlier neighbour was flagged. For one $A$ let $b_x$ count the later neighbours of $x$ in $A$. The number of points in $A$ spoiled by earlier flags is at most $Z=\sum_x b_x{\bf1}_{x\text{ flagged}}$. With $B=\Delta+1$ we have $b_x\le B$ and $\sum b_x\le w\Delta$. Thus
$$
             \mathbb E e^{Z/B}\le \exp((e-1)pw\Delta/B)
$$
by the chord bound on $[0,1]$. Hence $Z>w/2$ has probability at most $\exp(-\Omega(w/B))$ since $(e-1)/4<1/2$. Whether a point of $A$ is unspoiled is known before exposing its own flag. The flags on the first $\lfloor w/2\rfloor$ unspoiled trials are fair Bernoulli trials of parameter $p$ in the sense of predictable sampling, extending the sequence with fresh trials if it runs out. This follows successively by conditioning on the past just before each chosen trial. No conditioning on $Z$ is used. By the binomial lower tail, failure to keep $u$ points therefore has probability $\exp(-\Omega(w/B))$.

Each event reads at most $wB$ flags and each flag affects at most $BD$ events. The same local lemma and (6) now give the claim. This second use of the lemma is separate. After fixing the independent contacts, apply §2 to the retained subsets.

## 5. A first-failure consequence

At the least failing cap take order $N=L(C)>M(C)$ and minimize marks there. Use any four-clique-free host $H$ of order $N-p$ with fewer marks and cap $c\le C$, including the intermediate graph after retained roots in [PinRelease](PinRelease.md). The number of additional bare sites is at most
$$
          E=\begin{cases}p-1&c=C,\\ p-N+M(c)&c<C.\end{cases}
$$
The first line uses order and mark minimality, the second smaller-cap comparison. Thus (2) is a profitable recovery if its lower bound exceeds $E$.

More concretely, take any independent $R$ whose avoidance costs at least $2u$ relative to $c$. For each inclusion-maximal safe $T$ of deficit below $u/2$, $|T\cap R|\ge 2u-d(T)$ by deleting the intersection. Consider a maximal packing of their traces at pairwise symmetric difference greater than $z$. Take any $u$ points per packed trace. Every relevant safe set extends to a relevant maximal one. Its deficit pays for the points lost in extension backwards, so these $u$-sets satisfy $|A-T|\le z+d(T)$ for every relevant $T$ and some $A$.

For large $u$ suppose $E=o(u^2/\log u)$. The independent sites seeing the entire row already force $E\ge 2u$. Put
$$
  z=\lfloor\theta u^2/E\rfloor,\qquad D=\lceil\exp(\theta' u^2/E)\rceil
$$
for sufficiently small absolute constants $0<\theta\ll\theta'$. **For every such packing and every choice of representatives, more than $E$ distinct physical points must each occur in more than $D$ representative sets.** In particular the packing has at least $(E+1)(D+1)/u$ traces. Count the representatives with their packing indices, allowing repetitions.

Indeed delete the set $Y$ of all points of frequency above $D$, assuming $|Y|\le E$. Keep the same cap parameter $c$ and pay at most $2E$ in total. Put $u'=\lfloor u/4\rfloor$. Discard those representative sets with fewer than $\lceil 3u/4\rceil$ remaining points and trim the others arbitrarily to $u'$ survivors. Frequencies are now at most $D$.

Every intrinsically safe $S$ in $H-Y$ of deficit $d<u'/2$ was safe in $H$, since deleting vertices cannot create new support. Extend it there to a maximal safe selection. The **original** packing therefore supplies a representative set $A$ missing at most $d+z$ points from $S$, meaning $|A-S|\le d+z$. Thus $|A-Y|\ge u-d-z\ge 3u/4$ since $z\le u/8$. Its trimmed set still satisfies (4) at $u'$ provided $\theta\le\eta\theta'/2$ and $\theta'$ is small. No new packing or coincidence of maxima is required.

Now $\log(2u'D)=(\theta'+o(1))u^2/E$. The absolute lower bound in (2) at $u'$ exceeds $2E$ for sufficiently small fixed $\theta'$, a contradiction. Mark loss persists throughout since deletion cannot increase marks and the new edges are bare.

**Concentration within one family.** Fix the packing and representatives above. Even after any $|Y|\le E$, discard sets with fewer than $\lceil 3u/4\rceil$ survivors, then repeatedly remove a set having at least $u'$ surviving points of current frequency at most $D$. This process must leave a nonempty family. Otherwise use $u'$ such points at each removal. Every point is chosen at most $D$ times, counting from its first use, so the same recovery proof applies. Consequently every remaining set has fewer than $u'$ low-frequency survivors and at least $\lceil 3u/4\rceil$ survivors overall. Each contains **more than $u/2$ points each occurring in over $D$ remaining sets**. These are concurrent incidences among the original separated traces. In particular the proof also applies after deleting the most recurrent points of the initial family within budget.

This forces physically recurrent, separated traces at the scale $u^2/E$ or gives an order gain. It does not prove that a row of sufficient avoidance loss exists in an actual first failure, or that the required concentration is impossible.

[Checks](neighbourhood_codes.py) test neighbourhood assignments, the small-subset extension, independent thinning and the sharp-host counting rule.
