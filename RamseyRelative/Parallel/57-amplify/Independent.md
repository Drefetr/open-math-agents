# Paying for a nonadjacent pair

This file proves the extra claims for family II of the [main theorem](README.md). The cap proof needs to allow even a single outsider on a boundary support. One prescribed independent pair on a five-cycle alone does **not** decrease its independence number.

Write $p=|V(J)|$ and $\eta=1/(10000p)$. All constants in the proof, including $p$, are fixed before increasing $m$. The boundary $H$ has $l_i=m-O(1)$ cycles per index. Use the terminology of README §2 and choose $m$ sufficiently large for all the strict inequalities below, including $m/10>h$ and $\eta m>1$. A large class has size at least $m-O(1)$ and at most $2m$. All classes prescribing to a private part have index outside $S$ and are large.

## 1. Prescriptions

On every five-cycle fix two disjoint independent pairs as the first and second new rows' contacts there. For each $i\in H$ let the prescribing points be all of $W$ and every point of every $U_j$ with $j\in N_J(i)$. Prescribe one independent pair per cycle to each such point. The following conditions can be met simultaneously.

1. For each large class, every allowed private point specified in one neighbouring private part, or two such points in **distinct** neighbouring parts, occurs in the corresponding covers of at least $h$ points of the class. This includes private points of $Y_i$ and cycle points. Each individual point of a neighbouring $Y_i$ occurs in at least $c_*m$ covers for some fixed $c_*>0$ common to the construction.
2. For every neighbouring class of a boundary index, each vertex of each cycle there occurs in at least $m/4$ prescriptions from that class. Every subset of at least $\eta m$ points of the class covers all five vertices in all but at most $\eta m$ of the cycles there.
3. At a boundary index any two distinct prescribing points have disjoint prescribed pairs in at least $m/10$ cycles and intersecting prescribed pairs in at least $m/10$ cycles. Each prescribing point has disjoint pairs from each fixed new row in at least $m/10$ cycles, counted separately for the two rows.

For existence use independent choices, uniform among the five independent pairs on each cycle, and uniform on a fixed finite list of private covers of each $Y_i$ covering its points. Use independent choices also across the different parts of each prescription. For condition 1 the specified events have probabilities bounded below by a positive constant, independent of $m$, even for two points in different parts. There are $O(m^2)$ specifications. For a particular cycle point the probability is $2/5$. Two independent pairs are disjoint with probability $2/5$ and intersect with probability $3/5$, also when one is fixed. For all multiplicity requirements the failure probability per requirement is exponentially small in $m$ by the elementary binomial lower-tail bound. For example for $N$ trials of probability $p_0$ the probability of at most $\rho N$ successes, $\rho<p_0$, is at most
$$
 [e^{s\rho}(1-p_0+p_0 e^{-s})]^N
$$
by Markov for any $s>0$, with base below one for small positive $s$. Take $c_*$ sufficiently small. The polynomial number of requirements is harmless.

For the subset assertion, fix a class and a neighbouring boundary index. If it fails, choose $\lceil\eta m\rceil$ class points and $\lceil\eta m\rceil$ cycles with a specified missed vertex on each. The probability for a fixed choice is at most $(3/5)^{\lceil\eta m\rceil^2}$. There are at most $2^{2m}6^m$ choices for this class and index. A union bound proves simultaneous existence for all sufficiently large $m$. One may use the first table satisfying 1–3 in a fixed ordering. This is an existence proof without a randomised verification step.

## 2. Recovering the support

Allow either the original graph or the star erasures of README §6. Consider a selection of at least $C-3$ **old** points respecting all remaining bare constraints and the original core safety constraints. This includes safe selections before deletion and old parts independent on either terminal side after the specified erasures. Write $R$ for the large classes contributing at least $\eta m$ points. Their indices are independent since a star erasure affects just the representatives. Form
$$
 B=R\cup\{i\in H:N_J(i)\cap R=\varnothing\}.
$$
This is independent in $J$. The total outside the large classes and five-cycles is a constant $D_0$ independent of $m$. The large classes outside $R$ contribute at most $p\eta m$. For $i\in H\setminus B$ some represented large class covers all points of all but at most $\eta m$ cycles by condition 2. Such indices contribute at most $2p\eta m$ cycle points in total. Therefore the entire selection has size at most
$$
 m\lambda(B)+3p\eta m+D_0,\qquad
 \lambda(B)=\sum_{j\in B}\lambda_j.
$$
Since the weights are integers this forces $\lambda(B)=2r$ for sufficiently large $m$. In particular $B$ is a maximum support. The same estimate subtracts every missing point of any class indexed by $R$ from its nominal size $m\lambda_j$. Thus omissions there are at most $3p\eta m+D_0+3<m/4$. Condition 2 now excludes **all** off-support cycles, because each cycle vertex sees at least $m/4$ points of a represented class.

Here one must also exclude off-support points of $Y_i$ despite possibly very sparse frequencies of their covers. A large-class point outside $R$ will be called a stray. If it occurs, its index $j$ has a neighbour on $B$ by maximality and none in $R$, since even a star representative cannot coexist with $\eta m$ points of a neighbouring class. Thus it prescribes at some $i\in H\cap B$. Two distinct strays sharing such an $i$ cost at least $m/10$ cycle points by condition 3. In each disjoint-pair cycle at most one point remains. This loss in the previous upper estimate contradicts size at least $C-3$. Hence there are at most $p$ strays, with disjoint nonempty sets of boundary neighbours on $B$.

With all off-support cycles excluded and at most $p$ strays, the same nominal count gives at most $p+D_0+3$ omissions in each represented large class. Each off-support $i\in S$ has a neighbour on $B$, necessarily in $R$ since $S$ is independent. Condition 1 excludes its entire $Y_i$ for large $m$. Any off-support boundary singleton is excluded by the same represented class. These conclusions do not rely on equating a tiny positive cover frequency to $\eta$.

## 3. Charging all outsiders

If $B\in\mathcal B$, there are no boundary indices on it, hence no strays. Only its represented classes and $Q\cup W$ can occur. Matching gives the bound $C-2-b'$ for $b'$ actual large-class omissions.

Now let $B\in\mathcal A$. Count selected points of $W$ alongside the strays as outsiders. If $B$ meets $S^+$ then a represented high class excludes $W$. Otherwise $B=B(z)$ with $|z|=t+1$ and the boundary extensions of $z$ all occur as indices. Hence each possible outsider from $W$ sees a boundary singleton there. It also prescribes on every boundary cycle. Condition 3 and the same $m/10$ loss show that no two outsiders, including markers, can share a boundary index there at which both prescribe.

Every stray also sees a boundary singleton on $B$.

* For a split class this follows because the partition in Geometry §2 excludes either split class whenever the centre has size at least $t+2$. For smaller allowed centres use $f(z)$.
* For a nonzero stray index $j$, the intersection $B(z)\cap B(\bar j)$ is nonempty and entirely in $H$, since any other neighbour would be a represented large class. By the intersection fact it comprises all boundary extensions of a $(t+1)$-set $z'$. Thus it includes $f(z')$.

Consequently the selected outsiders cost **distinct** omitted boundary singletons. Write $o$ for their number, $b'$ for large-class omissions and $b_H$ for omissions of represented boundary singletons. Summing the bounds on core layers for $T\cap B$ (at least one), the individual cycle bounds and the class sizes gives
$$
 |\text{old selection}|\le C-b'-b_H+o,\qquad b_H\ge o.
$$
This proves the full old cap, including the case where one outsider consumes exactly one singleton. The host-independent sets consisting of the represented classes and private covers attain $C$ on every $\mathcal A$ support.

## 4. All ranks and the upper star

Each of the two new rows in README §3 is independent. Classes in $S$ have no contacts to cycles. The rows share all boundary singletons, and the new sites are nonadjacent. The third row when used is the separate star of README §6, with no edges to those sites.

For the star, even with the erasures a selection of at least $C-3$ old points cannot contain both endpoints of any erasure. The selected leaf excludes all but the representative of the centre class, so the centre index is off $B$. But Geometry §4 then gives a nonboundary neighbour of the centre on $B$, whose represented class excludes the selected centre. This is a contradiction. Thus all large selections under consideration obey the original constraints as well.

Only old selections of size at least $C-3$ can matter for the three sites. On $\mathcal B$ the two units of slack pay for the original pair. Selecting the third site forces a large-class omission by Geometry §4. On $\mathcal A$ the same separate omission pays for the third site, if used, since its representatives avoid the two original rows.

For either original site to occur on $\mathcal A$, there can be no outsider. Indeed each outsider prescribes at some represented boundary index, and condition 3 against that site would cost at least $m/10$ cycle points, impossible in §2. If a high class is represented, the original sites selected cost distinct omissions in that class. Otherwise the centre has size $t+1$, and one selected site costs the omission of the singleton at $f(z)$. Selecting both excludes four points of every cycle there, costing at least one further unit (there is at least one cycle). These costs are separate from the third site's omission. This verifies the empty, singleton, pair and triple tests on the final graph, as well as the original unedited nonadjacent pair.
