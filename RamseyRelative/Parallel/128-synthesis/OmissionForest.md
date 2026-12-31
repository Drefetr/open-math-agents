# Shared omissions at the full opening

The $13/14$ limitation in [OmissionRecords](OmissionRecords.md) comes from charging a site as soon as it exposes an omission. In a minimal failure **every omitted point must serve at least two sites**. We use this twice. Connected groups can be counted along trees. In a small group, the last site must be admitted by points already exposed by other sites. A packing lemma bounds how many centres can repeatedly use such short requests.

This reaches the full opening $k=C$ at an effective deficit of order $b\log\log C/\log C$. For every fixed sublinear power of $C$ the threshold can be a polynomially small fraction of $b$.

## 1. Statement

Take a four-clique-free graph $G$ of maximum order $n=L(C)>M(C)$ at a least failure, where $M$ denotes triangle-free Ramsey order. Delete any $\sqrt C\le k\le C$ points to obtain $H_0$. Put $b=\min\{s:M(s)>k\}$ and $l=\log C$. Take any further deletion $Z$ of size $p\le b$, giving $H=H_0-Z$. Safety excludes bare edges and triangles of the indicated graph.

Use the inclusion-maximal safe sets $T$ of $H_0$ with
$$
                       a(T)=C-|T-Z|<b .
$$
Optionally discard all sets covered by one [weighted list](WeightedTemplate.md#1-the-weighted-theorem) with the same $Z$ and total weight strictly below one. Explicitly, a set is discarded if $|A_i\cup T|\le C+|A_i\cap Z|-s_i$ for some listed safe set of deficit at most $b$, with the margins and weights of that theorem. Use its sufficiently small constant $\lambda<1/32$. All conclusions below concern the remaining family.

There are absolute constants $K,c>0$ such that for large $C$ the following holds. Choose
$$
 \log l\le F\le l/(2K),\quad |W|\le C e^F,\quad W\subseteq V(H),
 \quad h=\lceil KbF/l\rceil,\qquad R=\lfloor c h F/l\rfloor .
$$
At least one of these outcomes occurs.

* Some $T$ has $a(T)<h$ or $|T-(Z\cup W)|>b e^F$.
* At one common pair $(C-|T|,|T\cap Z|)$ with $h\le a(T)<b$, at least $\exp(c h F)$ sets have pairwise symmetric differences **outside $Z$** greater than $R$.

For example $F=\log l$ allows $|W|\le C\log C$ and gives $h=\Theta(b\log\log C/\log C)$ with the second outcome of size $\exp(\Omega(b(\log\log C)^2/\log C))$. Section 6 gives the sublinear-power version. Neither outcome has been excluded.

## 2. Removing popular short requests

Let $D$ be safe of deficit $A=C-|D|$ in a four-clique-free graph of safe rank at most $C$. Given an integer $s\ge1$, there is an exceptional set of at most
$$
                            |D|+4CA                            \tag{1}
$$
vertices such that for **every** $P\subseteq D$ of size at most $s$, fewer than $4s$ nonexceptional vertices can join $D-P$ as an independent group. Moreover fewer than $O(s^3)$ nonexceptional outsiders can join it individually.

Include $D$ itself in the exceptional set. Greedily remove disjoint groups of $4s$ independent outsiders each, each group admitted after some one common request of size at most $s$. Give that group its request. Stop when no group remains. For each request the remaining individually admissible outsiders have independence below $4s$, since independent outsiders can join simultaneously. Their neighbourhoods are triangle-free of independence below $4s$, hence have $O(s^2)$ points by the elementary triangle-free Ramsey bound. Greedy colouring gives the claimed $O(s^3)$.

If $r$ groups were removed, retain each group independently with probability $1/(2C)$. The expected number of surviving vertices minus surviving edges is at least
$$
                 4sr/(2C)-(4srC/2)/(2C)^2=3sr/(2C).
$$
All edges run between groups and maximum degree is at most $C$. Delete an endpoint of each surviving edge. The remaining independent set can join $D$ after the union of the retained requests, so its expected size is at most $A+sr/(2C)$. Hence $sr\le CA$. This proves (1) with the same $D$ for all groups, including overlapping requests.

In particular, any menu of $p$ requests of size at most $s$ admits at most
$$
                      4CA+O(p s^3)
$$
distinct outsiders. The exceptional set can even be fixed before the menu is chosen. In the forest proof the menu depends on the other sites, so this order of quantifiers is useful.

## 3. Conditioning on all other sites

Use a triangle-free template $Q$ of order $m=M(b)$ and independence $b$. Use the matched labels $X$ and graph of [RegionalRows](RegionalRows.md#1-finite-test). The following change to the sampling allows the sites of any independent group to be examined in arbitrary order.

Choose the $p$ independent labels first. Require closed incidence at most $L=\lceil K_0 e^F l\rceil$ on $W$ for each label and centre. This loses at most $n/8$ choices for large absolute $K_0$ by total incidence $(C+1)|W|$ and $n=\Omega(C^2/l)$. Without a weighted list choose labels uniformly with this restriction and avoidance of earlier closed neighbourhoods. Use as centres the pool satisfying the incidence cutoff. With a weighted list use the eligible label choices and fixed centre lists of [WeightedTemplate, Section 3](WeightedTemplate.md#3-one-assignment-at-all-prices), imposing this extra cutoff. As in [RegionalRows, Section 4](RegionalRows.md#4-the-same-assignment-can-handle-a-partial-cover), each label draw has $\Omega(n)$ choices and the common centre pool has size $\Omega(n)$ for every label history. The weighted lists already avoid $X\cup N_H(X)$.

For each candidate centre $x$ fix its row to be
$$
       (N_H(x)\cap W)-(X\cup N_H(X))
               \quad\text{together with its weighted blocker lists.}
$$
All these contacts lie in $N_H(x)$. Only the first part will be used for the regional estimates. The row size is at most $L'=L+O(C^\lambda l)$, since there are fewer than $C^\lambda$ indices. Take $K$ large enough that $bL'C=o(n)$, using $b=O(\sqrt{Cl})$.

Conditional on the labels, use the **uniform distribution on all assignments** of pool centres with disjoint rows at adjacent sites. Repetitions are allowed. Assignments exist by greedy choice because at most $bL'C$ candidates are excluded by earlier neighbouring rows. For any independent group, conditional on every other site, its centres are independent uniform choices on their respective allowed domains. Each domain has size at least half the original pool by the same exclusion bound. Thus even after this conditioning, a specified centre has probability $O(1/n)$, and joint point probabilities on a group of $j$ sites are at most $2^j$ times those of uniform independent pool draws. The weighted record estimate therefore still applies and fails with probability $o(1)$.

Install these rows, the matched contacts and the additional vertices as in RegionalRows. The same graph checks apply because each row lies in one old neighbourhood, avoids labels and their neighbours, and adjacent rows are disjoint. In an excess the decoder gives a safe $U$ of $H$ and independent counted sites of two types. Actual sites were selected. Each additional site requires its distinct matched label in $U$. The total number of counted sites exceeds $C-|U|$. When the weighted tests pass, $U$ cannot extend to a discarded maximal selection.

## 4. A minimal failure and its forest

Assume neither outcome holds. In each pair of values from Section 1 take a maximal list separated by more than $R$ off $Z$. A decoded $U$ extends in $H_0$ to a remaining maximal set when the weighted tests pass. Thus for some listed $T$, writing $B=T-Z$ and $a=a(T)$,
$$
                |U-B|\le R,\qquad |B-U|\le C-|U|-a+R .
$$
Fix this representative before estimating probabilities. Remove any additional sites whose labels lie outside $B$, at most $R$ such sites. Set
$$
 D=(B\cap W)-(X\cup N_H(X)),\qquad A=C-|D|\le b+b e^F+bL .
$$
Use safety and blockers on $D$ in $H_0$, where it is a subset of $T$. At each actual site with centre outside $D$, list **all** blockers on $D$ at that centre. These are bare neighbour singletons or the other pairs of triangles. Give an empty list to centres inside $D$ and to additional sites. Every listed singleton gives a bare contact and every pair gives a triangle at its site. Indeed all the required points survive and are installed, and a bare neighbour is isolated within the whole row. Hence $B-U$ meets every blocker.

For a group $J$ write $\tau(J)$ for the minimum number of points meeting its lists. Among the remaining counted sites take a minimal subfamily with
$$
                         |J|-\tau(J)>a-2R.                         \tag{2}
$$
It exists by the preceding size bounds. Write $j=|J|$. Then $b\ge j> a-2R\ge h/2$. Integrality and minimality give $\tau(J)=j-1-a+2R$ and $\tau(J-v)=\tau(J)$ for every $v\in J$.

Take a minimum hitting set $P$. Each point of $P$ occurs in blockers at **at least two distinct sites**, since otherwise dropping one site would allow that point to be removed. Join sites sharing such a point. For each connected component of size $d$ the number of its points of $P$ is at most $d-1$. Indeed deleting the component gives a proper subfamily of deficiency at most $a-2R$, hit by the remaining points. Each actual centre $x$ outside $D$ in the component can therefore join $D$ after omitting at most $d-1$ points, all in the footprints of other sites. The footprint of a centre $y$ means $N_H(y)\cap D$. Additional sites are isolated.

## 5. Counting the forest

Take $s=\lfloor l/(100F)\rfloor$, increasing $K$ so $s\ge2$. Apply Section 2 to $D$ after fixing the labels. Conditional on the labels and all sites outside a proposed independent $J$, the following probability bounds hold, with common upper bounds independent of the history.

* A child along a tree edge has to see a point of its parent's footprint. This costs probability at most $p_1=K_1 LC/n$, since the footprint has at most $L$ points.
* For a component of size at most $s$ with an exceptional centre, root its tree at such a centre. This costs at most $p_0=K_1 (1+A)C/n$ by Section 2. An isolated additional site costs at most $O(C/n)$ at the earlier label draws since its label must belong to $B$. For these bounds use the deterministic upper bound for $A$ from Section 4.
* For a component of size $2\le d\le s$ with no exceptional centre, root a spanning tree at any vertex and designate a nonroot leaf to be exposed last. The other $d-1$ sites cost at most $p_1^{d-2}$ in total. The last centre must be admitted after deleting at most $s$ points from a union of at most $sL$ points already exposed. Thus its probability is at most
$$
                     K_2 s^3(1+sL)^s/n\le p_0 p_1 .                \tag{3}
$$
Indeed $\log(1+sL)\le 4F$ eventually, so the numerator is at most $C^{1/10}$. Taking $A$'s upper bound in $p_0$, $p_0p_1 n$ is at least a constant times $bL C^2/n$, growing faster than $C^{1/10}$ since $b\ge C^{1/4}$ and $n\le C(C+1)$. An isolated actual centre must be inside $D$ or admissible without deletions. For the latter the nonexceptional count is $O(s^3)$ by the empty request, so the same root bound applies.
* For components larger than $s$ leave the root free. There are at most $j/s$ such roots.

Specify roles and tree types in at most $K_3^j$ ways, including designating last leaves by a subset of the vertices. Choose the root set and, for $r$ roots, the parent of each other vertex in at most $2^j j^{j-r}$ ways. The forest specifies a valid exposure order without a factorial cost. The additional-site requirements can be bounded first over the labels, then the actual-site bounds hold conditionally for every admissible label history. For each small component the cost is at most $p_0p_1^{d-1}$, including the last-leaf case. Thus for a fixed independent $J$, summing over these records gives at most
$$
        K_4^j\,\max(p_0,jp_1)^{j-j/s}
                 \le \big[(b/C)\exp(K_5 F)\big]^j .                \tag{4}
$$
For the last inequality use $j\le b$, $n=\Omega(C^2/l)$, $L=O(e^F l)$ and $l/s=O(F)$.

The independent group count from [SharedTemplate](SharedTemplate.md#2-counting-independent-site-groups) is $(K_6m/j)^j\exp(-\gamma j^2 l/b)$ as an upper bound. Since $m\le2C$ and $j\ge h/2$, multiplying by (4) gives at most
$$
                  \exp\big(j[K_7F-\gamma j l/b]\big).
$$
Choose $K$ sufficiently large compared with $K_7/\gamma$. The sum over $j\ge h/2$ is then at most $\exp(-h F)$ for large $C$. This beats $(b+1)^2\exp(c h F)$ for small $c$. The weighted failure probability is separately $o(1)$. Hence with positive probability the output has order $n-k+m>n$ and cap at most $C$, impossible.

## 6. Every fixed sublinear power

For any fixed $1/2\le\kappa<1$ and $\sqrt C\le k\le C^\kappa$, the same alternative holds with
$$
  F=\xi l,\qquad h=\lceil b C^{-\xi}\rceil,\qquad R=\lfloor \xi h\rfloor
$$
and list size $\exp(\xi h l)$, for sufficiently small $\xi>0$ depending on $\kappa$. Indeed use (4) and the crude group count $(em/j)^j$. For $j\ge h/2$ their product is at most
$$
               \big[O(C^{\kappa-1+(K_5+1)\xi})\big]^j,
$$
which suffices by choosing $(K_5+5)\xi<1-\kappa$ and $\xi<1/(2K)$. All conditioning and minimality arguments are unchanged.

The full-opening result still allows effective deficits smaller than $K b\log\log C/\log C$, many escaped points outside the region, or the large separated family. It gives no contradiction to all three and no new numerical threshold. [Finite checks](omission_forest.py) test the new packing, minimality and conditional exposure steps.
