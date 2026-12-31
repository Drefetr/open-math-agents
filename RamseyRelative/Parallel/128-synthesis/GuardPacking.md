# Reusing shallow guards inside a single deep row

One safe row can supply a linear gain at **any fixed multiplier**. It suffices to pack enough shallow guards inside it. For a row of depth $p$ and guards of depth $h$ at or above the logarithmic scale, the sufficient number is $O(p/h)$. Section 5 shows that this order of growth is necessary in general for the attachment method. There is also a weighted test allowing intersections between guards.

In [PrivateDepth](PrivateDepth.md) each colour needed its own private control of the small selections. Here even the contacts used for that control become available to sites of other colours. Only neighbours of the sites actually assigned a guard are prevented from reusing it.

## 1. A test on the original blockers

In a four-clique-free graph $H$ at safe cap $C$, fix a safe row $A$. Safety forbids bare edges and triangles. List as blockers the isolated vertices of $H[A]$ as singletons and all edges of $H[A]$ as pairs. Write $B$ for their number. For $J\subseteq A$ put
$$
 f(J)=C-\max\{|U|: U\text{ safe in }H,\ U\text{ contains no listed blocker contained in }J\}.
$$
The list stays fixed, so we get no credit for new isolates on shrinking the row. For independent $A$, $f(J)$ is the deficit when avoiding $J$. For $A=N_H(x)$, $f(A)$ is the deficit through $x$ by the insertion test of [CommonRequests](CommonRequests.md).

**Theorem.** Fix $a\ge2$. There are constants $K,L$ depending only on $a$ such that the following holds for sufficiently large integer $p\le f(A)$. Take an integer
$$
             K\log(2+B/p)\le h\le p/2.
$$
A guard is any $J\subseteq A$ with $f(J)\ge h$. If there are at least $Lp/h$ pairwise disjoint guards, we can add $\lceil ap\rceil$ sites at cap $C$. The template is triangle-free, with adjacent sites seeing disjoint subsets of $A$. Old marks are unchanged. In particular if $H$ comes from any $k<ap$ deletions in a [maximum-order first failure](DistanceRecovery.md), this packing is impossible.

For a more flexible test take a fixed triangle-free graph $F$ of order $q$ and independence number $s$ with $q>4as$, using the [Ramsey growth in RankLoss](RankLoss.md). Take $\Delta\ge1$ its maximum degree. A layout assigns a guard to every vertex of $F$, with disjoint guards across edges only. It suffices that some probability law on layouts satisfy
$$
        \Pr(v\text{ belongs to the union of the guards})\le \eta h/p
                         \qquad(v\in A) .                           \tag{1}
$$
Here $\eta>0$ depends only on $F,a$. Indeed sample $q$ distinct guards without replacement from the disjoint packing and take $L\ge q/\eta$. Empty guards may be repeated if they qualify.

## 2. Reserving contacts without exhausting them

Use $\lceil ap/q\rceil$ disjoint copies of $F$, trimming the last to the required order $m=\lceil ap\rceil$. Their total independence number is at most $p/2$ for large $p$. Give the copies independent draws from (1). At each site require the entire assigned guard. For a point $v$ let $D_v$ be the sites assigned it. These form an independent set in the template $Q$.

We can arrange that fewer than $p/16$ points are exceptional, where an exceptional point has
$$
                          |D_v|>h/(8\Delta).
$$
Indeed the number of copies using $v$ has mean at most $(a+1)\eta h$. Each contributes at most $q$ sites. Choose $\eta$ so that the mean is at most $h/(32q\Delta)$. The exponential moment at one bounds the exceptional probability by $\exp(-c h)$ for $c=1/(16q\Delta)$, since $e-1<2$. There are at most $2B$ points. The lower bound on $h$, with $K$ large enough, makes the expected number below $p/16$. Fix such a layout. Even the exceptional points keep all their guard obligations.

For each $v$ take an independent random order of the sites. Attach $v$ to $D_v$ and to the local minima of its order outside $D_v\cup N_Q(D_v)$, testing minima against all template neighbours. The resulting sites at $v$ are independent. Consequently template edges are bare and no four-clique is formed. Every old row edge already had a tip. At a site a listed singleton that is attached gives a bare contact, and an attached pair gives a triangle. Thus any selected site excludes every blocker it sees in full.

## 3. Covering every long list simultaneously

An excess of size $C+1$ uses an independent selection $I$ of $j$ sites and a safe old part $U$ of deficit $j-1$. Even one selected site forces $j>h$ by its guard. Also $j\le p/2$. A cover of the blockers in $U$ has size at least $p-j+1$, by removing that cover and using $f(A)\ge p$. A maximal disjoint list therefore has at least $p/4$ members. After discarding members touching exceptional points keep $b=\lfloor p/8\rfloor$.

Fix this many disjoint blockers avoiding exceptional points and a candidate $I$. For any one blocker at most $2\Delta h/(8\Delta)=h/4$ sites are unavailable because of a neighbouring reservation at one of its points. Among the others greedily choose at least $j/(2(1+\Delta^2))$ sites at pairwise distance at least three. Each sees the entire blocker with probability at least $(1+\Delta)^{-2}$, counting a required attachment as certain. These tests are independent by disjoint closed neighbourhoods. The tests for different blockers use independent orders even though the layout is common. Thus the probability the list escapes all sites of $I$ is at most
$$
               \exp(-\gamma jb),\qquad
               \gamma=1/(2(1+\Delta^2)(1+\Delta)^2).
$$
The probability of any long escape is at most
$$
            2^m\binom{B}{b}\exp(-\gamma hb)<1
$$
for sufficiently large $K$ and $p$, by $\binom{B}{b}\le(eB/b)^b$ when $B\ge b$. This joint test of [LogSlack](LogSlack.md) therefore pays the entire order bill. The choice of reservations is made **before** looking for the escaping selection.

## 4. What must concentrate in a first failure

Suppose $k<ap$ and layouts exist. There is a probability measure $\mu$ on $A$ with
$$
 \max_v\mu(v)\le 64/p,\qquad
 \mu\left(\bigcup_{i\in V(F)}J_i\right)>\eta h/p
                    \quad\text{for every layout}.                  \tag{2}
$$
In particular the guards of mass at most $\eta h/(pq)$ cannot even label $F$ with disjointness on edges. If there is no layout the disjointness requirement itself fails.

**Support and depth of the measure.** Use records $(U,j,X)$ where $h<j\le p/2$ is integral, $U$ is safe of size $C+1-j$, and $X$ consists of one point apiece from $\lfloor p/32\rfloor$ disjoint listed blockers in $U$. For any common payment $Z$ with $|Z|<m-k$ we may additionally require $U$ to avoid $Z$.

For every law on layouts some record has all points of $X$ of inclusion probability **greater** than $\eta j/p$ in the layout union. Otherwise take the same independent draws as before. For every point $v$ and integer $j\ge h$ where its probability is at most $\eta j/p$, the chance of $|D_v|>j/(8\Delta)$ is at most $\exp(-cj)$ as in Section 2. Sum over $j$ from $h$ onward and increase $K$ if needed. Fewer than $p/16$ points fail at any eligible level in a common choice. In any possible excess delete list members meeting those points. Fewer than $\lfloor p/32\rfloor$ remaining members can touch points above the probability threshold at its own $j$, since otherwise we have a record. Thus $b$ disjoint blockers remain with reservations at most $j/(8\Delta)$ per point. Section 3 applies unchanged with $j/4$ unavailable sites per blocker. Test all lists at their respective sizes, then physically delete $Z$. An excess after deletion was safe before it and avoids $Z$, exactly as required. This would gain order. In particular records exist.

Apply finite minimax with payoff $|X\cap W|/(j|X|)$ for a record against a layout of union $W$. What we proved gives a distribution on records with
$$
                 \mathbb E\frac{|X\cap W|}{j|X|}>\eta/p
$$
for every layout at once. Taking $\mu$ to be the mixture of uniform laws on these sets $X$ proves (2), since $j>h$. Thus the measure can use actual simultaneous blocker lists with the specified exclusions. Different records need not coexist. The measure may depend on $Z$.

An unweighted formulation also supplies actual witnesses. Take any maximal disjoint packing $J_1,\ldots,J_l$ of guards. Then $l<Lp/h$. Off their union the row has price below $h$, so some safe selection of deficit below $h$ has **all** its row blockers meeting their union. They need at least $p-h+1$ points there in this one selection. The same statement holds for every maximal packing. In particular it can be applied to inclusion-minimal guards. The cost of a guard is measured against the original list, even if every blocker at the witness crosses its boundary.

## 5. An upper bound on any attachment and a sharpness family

The following counting observation uses no graph order estimate. Colour any graph $Q$ properly, with classes $V_i$, and let $N_i$ be the union of the neighbourhoods of $V_i$. Then
$$
                  |Q|\le\alpha(Q)+\sum_i\alpha(Q[N_i]).            \tag{3}
$$
Order the colours uniformly at random and take every vertex whose colour comes first among its own and its neighbours' colours. The result $I$ is independent. A vertex with $d$ distinct neighbour colours occurs with probability $1/(1+d)$ and lies in $d$ of the $N_i$. Thus the expectation of $|I|+\sum_i|I\cap N_i|$ is exactly $|Q|$.

For any large $p$, take $1\le h\le p/2$ and $l\ge2$. Set
$$
          b=\max(h,\lceil p/l\rceil),\qquad M=4p^2.
$$
Use $l$ disjoint bundles of $M$ independent contacts each, with union $A$ of size $N=lM$. Prescribe two kinds of traces $(T,d)$.

* Take any $b$ contacts per bundle, at deficit zero.
* Take any $p-h$ contacts of any single bundle, at deficit $h$.

Use the [selector construction](RowHomomorphisms.md#3-realizing-an-arbitrary-target-at-every-depth-through-b). For each trace make a group of $N-|T|-d$ independent selectors adjacent to $A-T$. Join each pair of selectors from different groups by a separate length-three path. Let $P$ count paths. The graph is triangle-free. At $C=N+P$ the exact price is
$$
                f(J)=\min\bigl(|J|,\min_{(T,d)}(d+|T\cap J|)\bigr). \tag{4}
$$
Each path pays one interior point unless both ends occur. If more than one group occurs, dropping one selected selector refunds at least one interior point. Repeat, then use either all available contacts or one complete group with its allowed contacts and one interior point per path. This proves (4), and each prescribed trace is realized with exactly the stated deficit.

Thus $f(A)=p$ and each bundle has price $h$. Even a price-one subrow has to miss fewer than $b$ points in some bundle, or a zero-deficit trace avoids it. Therefore the maximum disjoint guard packing has size exactly $l$.

Now allow **any** triangle-free site graph $Q$ with rows in $A$ disjoint across edges, preserving cap $C$. Its independence number is at most $p$ by (4) on the whole row. Each site needs positive price, so colour it by a bundle in which it misses fewer than $b$ points. This is proper. Every neighbour of that class uses fewer than $b$ contacts in this bundle. Any $h+1$ independent such neighbours together miss at least $M-(h+1)b\ge p-h$ points there. A prescribed deficit-$h$ trace on missed points would accompany them, impossible. Thus (3) gives the bound
$$
                             |Q|\le p+lh .                          \tag{5}
$$
To reach $ap$ one needs at least $(a-1)p/h$ disjoint guards on this family. For $h$ a sufficiently large multiple of $\log p$ and $l$ of order $p/h$, the theorem gives the matching scale up to constants since $B=lM$. This shows why controlling the number of disjoint guards independently of their depth cannot suffice.

**Separation from the earlier sufficient tests.** On this same row every subrow of price above $h$ misses fewer than $p$ points in **every** bundle, by the second kind of trace. Given two such rows neither private part hits every zero-deficit trace. Thus the direct private-depth condition on high rows fails. Moreover in the [layered certificate](LayeredRecovery.md) restricted to this pool, all levels ending at or below $h$ together have at most $M_{\rm tf}(h)$ sites by disjoint union of templates, where $M_{\rm tf}$ denotes triangle-free Ramsey order. Each level ending above $h$ has no possible edge by the intersection just proved. For thresholds through $p$ the total is at most $p+M_{\rm tf}(h)=p+o(p)$ when $h=\Theta(\log p)$. The new construction can still reach $ap$ by taking the constant in $l=\lceil Lp/h\rceil$ sufficiently large.

The examples are below Ramsey order. The upper bound concerns attachments on this row with the old graph kept, not all possible recoveries. It remains open whether a first failure must provide a suitable row and layout or violate a different recovery price. [Checks](guard_packing.py) test the finite identities and the reservation rule. This is a paper proof.
