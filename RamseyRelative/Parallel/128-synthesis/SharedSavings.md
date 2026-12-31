# Shared savings on two prescribed selections

[ComplementarySwitches](ComplementarySwitches.md) compared individual insertion costs after moving blocks. Here the two sides can stay fixed. Even when every individual price agrees, **the savings from inserting two candidates together must also agree** unless there is a paid insertion. This forces a linear matching of high common-neighbour pairs across the two sides, with actual disjoint blockers at both ends. There is no loss depending on a block size and no need to assume a three-edge allocation failed.

## 1. The comparison

Let $S,T$ be disjoint originally safe selections of deficit at most $d$ in a four-clique-free graph of safe cap $C$. Let $P$ be candidates outside both, each with at most $A$ neighbours in their union. For an independent group $Y\subseteq P$ let $c_F(Y)$ be the least number of omissions permitting $Y$ to enter $F$, for $F=S,T$. This is the transversal number of the union of the blockers of its members on $F$ (original bare singletons and triangle pairs). Write $c_F(x)$ for singleton prices. Suppose candidates sharing a neighbour in $S$ are nonadjacent, as on the cleared cut.

**Cleaning lemma.** For any positive integer $q$, one of the following holds.

* In one direction $(F^+,F^-)=(S,T)$ or $(T,S)$ there are $q$ groups of one or two candidates, with independent union $X$, whose neighbourhoods on $S\cup T$ are disjoint between groups. Each group costs strictly more on $F^+$.
* After excluding at most $4q(1+C+AC)$ candidates, all singleton prices and all independent pair prices agree across $S,T$ on the remaining pool.

Greedily take groups with unequal prices, discarding their closed neighbourhoods and all candidates touching the same points of $S\cup T$. Each chosen candidate costs at most $1+C+AC$ since degrees are at most $C$. Stop at $2q$ groups and retain a common direction, or run out of discrepancies.

In the first outcome prices add across the retained groups. Insert $X$ into $F^-$ at minimum cost to obtain $V$, disjoint from $F^+$. Thus
$$
 \boxed{\quad c_{F^+}(X)-(C-|V|)-|X|\ \ge q-d,\qquad
             C-|V|\le d+2Aq .\quad}                               \tag{1}
$$
Every subcollection of whole groups gives the same inequality with its own count and insertion. In contrast to the logarithmic individual gap of ComplementarySwitches, the guaranteed gain here is one per group. Neither comparison has to mix the two sides before insertion.

## 2. Transporting savings without overcounting

Work on the remaining equal-price pool $P_0$. For every $x$ choose any minimum transversal $D_x$ on $S$. On $T$ choose an inclusion-minimal subfamily of blockers still having transversal number $c_T(x)$, and let $K_x$ be its support (union of points). All choices are fixed at once.

For each pair $x,y$ with $D_x\cap D_y\ne\varnothing$ we have
$$
 |D_x\cap D_y|\le c_S(x)+c_S(y)-c_S(\{x,y\})
      =c_T(x)+c_T(y)-c_T(\{x,y\})\le |K_x\cap K_y|.                \tag{2}
$$
The first inequality uses the union of the two covers and the independence assumption. For the last one restrict a joint optimal cover to each support. Both restrictions pay at least the corresponding singleton price. The double count is at most the intersection size.

For each unordered pair fix an injection from the left intersection to the right intersection. For each $i$ on the left with image $t$ record both ordered quadruples $(x,y,i,t)$ and $(y,x,i,t)$. These assignments need not agree between different pairs. Put $n_i=|\{x:i\in D_x\}|$, $B=\sum_i n_i$, $N=|P_0|$. The number of records is
$$
                     R=\sum_i n_i(n_i-1)\ge B^2/C-B.             \tag{3}
$$
Each $i$ costs at most $C^2$ records. Crucially, each $t$ also costs at most $C^2$, by injectivity for each candidate pair and the degree bound. For a fixed first candidate $x$, each $i$ or $t$ costs at most $C$ records.

Let $m_{it}=|\{x:i\in D_x,\ t\in K_x\}|$. Removing all records with $m_{it}<u$ loses at most
$$
                  \sum_{m_{it}<u}m_{it}^2\le u A B.              \tag{4}
$$
Indeed $\sum m_{it}=\sum_x |D_x||K_x|\le AB$. The remaining records give at least $(R-uAB)/(2C^2)$ disjoint pairs $i,t$ by greedy selection. Each pair has at least $u$ common candidates, independent because they see $i$. These are active contacts even when a candidate has other neighbours on $T$ irrelevant to its price.

## 3. Reserving full blockers on both sides

Each point of $K_x$ occurs in some minimum transversal of the chosen subfamily. For an edge or singleton containing the point, remove that constraint. Minimality lowers the price by exactly one, since adding the point back to a cover fixes that constraint. This gives the claimed minimum transversal, possibly different for different points.

We use the following elementary fact for any family of singletons and pairs. Let $U$ consist of points each lying in some minimum transversal. If $J\subseteq U$ contains no whole constraint, its neighbours via pairs number at least $|J|$. Otherwise take an inclusion-minimal deficient subset $J'$. Some minimum transversal $D$ meets it. All neighbours of $J'-D$ are already in $D$, numbering at least $|J'-D|$ by minimality (also true for the empty set). Replace $D\cap J'$ by the missing neighbours of $J'$. Fewer points are added than removed, and no singleton or internal pair is lost, a contradiction.

Fix $x$ and a matching of $k$ pairs $(i,t)$ with $i\in D_x$, $t\in K_x$. One can keep at least $k/8$ pairs and for each reserve a blocker at $x$ containing $i$ on $S$ and a recorded blocker containing $t$ on $T$, all disjoint. Take a maximal such choice of $l$ pairs. On either side at most $2l$ points are used. The unused endpoints on that side with no available blocker form a set containing no constraint, with all neighbours among the used points. By the fact just proved there are at most $2l$ of them. Thus at most $4l$ indices on each side are unavailable, counting used points too. Every one of the $k$ pairs is unavailable on at least one side by maximality, so $k\le8l$.

## 4. A simultaneous conclusion at Ramsey order

Use the cleared exterior $O$ of a safe maximum $S$ at the least failing cap. Take **any** originally safe $T\subseteq O$ of deficit $d=O(C^{1-\epsilon})$, $0<\epsilon<1$. Fix $0<\delta<\epsilon$. On any pool of at least $\eta C^2/\log C$ candidates in $O-T$, the following alternatives hold.

1. Equation (1) holds with $q=\lfloor C^{1-\delta}\rfloor$, positive surplus $\Omega(C^{1-\delta})$ and deficit $O(C^{1-\delta}\log C)=o(C)$. The inserting side can be either prescribed selection.
2. There are $\Omega(C/\log C)$ independent candidates, **each** with $\Omega(\log C)$ pairs $(i,t)\in S\times T$ as in Section 3. All the reserved blockers are disjoint within and across candidates. Every pair has $\Omega(C/\log C)$ common candidates of the kind in (4). In particular there are $\Omega(C)$ disjoint pairs, each supported by that many common neighbours.

For the proof trim to $\Theta(C^2/\log C)$ candidates with $A=O_\eta(\log C)$ by the $2C^2$ contact budget. Discard a sufficiently small fraction so every remaining candidate costs $\Omega_\eta(\log C)$ on $S$, by the [cleared matching estimate](ExteriorContacts.md#2-many-simultaneous-requests-in-the-reverse-direction) with its cited preprint independence input. This is the only use of that estimate. The cleaning lemma costs $o(C^2/\log C)$ candidates if the first outcome fails. Thus $B=\Omega(C^2)$ and $R=\Omega(C^3)$. Take $u=c C/\log C$ for a sufficiently small constant, so $\Omega(C^3)$ records remain by (4).

Select candidates greedily. After each choice discard its closed neighbourhood from the possible **first** candidates. This costs $O(C^2\log C)$ records since each first candidate has at most $AC$ records. Reserve the $O(\log C)$ blocker points for the chosen candidate. Let $Z$ be the entire current reservation. Up to a sufficiently small constant times $C/\log C$ choices, at least $\beta C^3$ records remain for a fixed $\beta>0$, and $|Z|$ is an arbitrarily small constant fraction of $C$. We must pay for interference even with the **other** end of each proposed blocker.

If the initial pool has at most $K C^2/\log C$ points, put $v=\beta/(4K)$. First candidates with fewer than $v C\log C$ records cost at most $\beta C^3/4$. Those with $|Z\cap N(x)|>v\log C/32$ cost at most
$$
                    \frac{32C|Z|}{v\log C}\, AC
$$
records since $\sum_x |Z\cap N(x)|\le C|Z|$. This is less than $\beta C^3/4$ by choosing the constant in the number of choices small. At a remaining candidate, greedily match at least $v\log C/2$ pairs by the $C$ capacity per endpoint. Section 3 gives at least $v\log C/16$ disjoint full reservations before accounting for $Z$. All their points are neighbours of $x$. Discarding reservations touching $Z$ leaves at least $v\log C/32$. This completes the induction.

The common-neighbour lists certify support in the original equal-price pool. They can overlap and are not claimed to belong to one safe set across different pairs. Only the selected first candidates and their disjoint reservations are simultaneous.

## 5. A common list across many selections

Take pairwise disjoint $T_1,\ldots,T_h$ in $O$, all with deficits $O(C^{1-\epsilon})$, and candidates outside all of them. One can take
$$
            1\le h\le \alpha\log C/\log\log C,\qquad 0<\alpha<1.
$$
Either (1) holds for some comparison with $S$, or there are $\Omega(C/(h+1))$ disjoint tuples $(i,t_1,\ldots,t_h)$ with $i\in S$, $t_j\in T_j$. Each tuple has at least
$$
                       c C/(K\log C)^h
$$
common candidates for constants $c,K>0$ independent of $h$. In particular the lower bound is at least $C^{1-\alpha-o(1)}$. For each such candidate every tuple point lies on a blocker on its own side. These lists are independent individually.

Indeed trim by the contact budget to $O(\log C)$ contacts on $S$ and $O(h\log C)$ in the union of all $T_j$, retaining a fixed positive fraction. Clean sequentially against each $T_j$ with the same $q$ as in Section 4. The total exclusion bound is $O(qCh^2\log C)=o(C^2/\log C)$. Retain the same base price lower bound as before. Use (2) for each comparison on the final pool, with one common choice of $D_x$. For each pair $x,y$ and each common cover point $i$, keep all $h$ images in a single record. Each point in any role still costs at most $C^2$ records.

For each possible tuple count the candidates having $i$ in their base cover and every $t_j$ in their corresponding support. The sum of those counts is
$$
             \sum_x |D_x|\prod_{j=1}^h |K_{x,j}|
                   \le B (K\log C)^h
$$
by the arithmetic–geometric mean inequality on the total contact budget. As in (4), tuples below the claimed threshold cost at most $c C B$ records. Choose $c$ small and greedily match the remaining $\Omega(C^3)$ records. This uses actual joint membership rather than intersecting lists from separately chosen matches.

In the cleared regime $n-|O|=O(C^{1+g})$, $0<g<1$, such disjoint selections exist for any fixed $\epsilon<(1-g)/2$. Repeatedly take an intrinsic maximum in what remains of $O$ and remove its points. The total deleted order before any step is $O(C^{1+g}+hC)$. By [smaller-cap comparison](FreeExchanges.md#2-at-first-failure-order) the deficit is $O(C^{(1+g)/2}\sqrt{\log C})$. Each selection is originally safe. No equality between the induced extremizers is needed.

## 6. Scope

The finite argument uses no estimates on Ramsey jumps. The second outcome improves the contact multiplicity of the block count when blocks are large and simultaneously matches a linear number of points on the two sides. It forces actual triangle or bare witnesses even on an uncleared representative side. The first outcome compares transversal costs, which need not be matching numbers. Its surplus is additive and may be a vanishing fraction of the total payment. Neither outcome yet gives an order gain.

[Checks](shared_savings.py) exercise both outcomes, the support lemma and disjoint reservations. These are paper proofs.
