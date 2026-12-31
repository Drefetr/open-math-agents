# Exact exterior neighbourhoods on many selections

[TwoWaySwitches](TwoWaySwitches.md) obtained two path packings. There is another way to use the comparison behind them. On a common large pool, every small independent group has the **same strictly increasing price function** on polynomially many prescribed selections. This includes triangle blockers. When the blockers are bare, the actual exterior neighbourhoods agree with multiplicity, and every independent group, of any size, must have private neighbours. This gives vertex-disjoint complete bipartite graphs with polynomially many points on one side and nearly linear order on the other.

## 1. The extra candidate in a group

In a four-clique-free graph of safe cap $C$, use original bare edges and triangles throughout. Write $d_F=C-|F|$ and let $c_F(B)$ be the minimum omissions admitting independent $B$ into a disjoint safe $F$. This is the cover number of the union of the bare singletons and triangle pairs on $F$ at those candidates. Suppose no disjoint safe selections $V,E$ and independent $X\subseteq V$ give
$$
                  c_E(X)-|X|-d_V-d_E>h                              \tag{1}
$$
for a fixed $h\ge0$. Let $S_0,\ldots,S_{r-1}$ be pairwise disjoint safe selections, $r\ge2$, of deficits at most $d$. Take an exterior pool $P$ where $c_{S_0}(x)\le A$ for every candidate, with $A\ge1$.

For any positive integer $k$, one can exclude at most
$$
 (r-1)(\lfloor 2d+h\rfloor+1)
   \left[2\{k(C+1)+2(kA+1)C\}+\{k(C+1)+2kAC\}\right]             \tag{2}
$$
candidates so that on the remainder, for every independent $B$ of size at most $k$,

* all the prices $c_{S_j}(B)$ agree;
* deleting any member of $B$ strictly decreases this common price.

Here and below empty groups have price zero. The bound does not require any degree truncation on the later selections.

To see this, for two different selections $F,E$ take a group $B$ and a test $X\subseteq B$. Inserting $B$ into $F$ costs $c_F(B)$ and credits $|B|$. Its contribution to (1) before the initial deficits is
$$
                  c_E(X)-c_F(B)+|B-X|.                             \tag{3}
$$
For several groups with independent union the insertion costs are subadditive. On the test side it suffices to record **disjoint supports** of blocker subfamilies giving the required lower bounds. A lower bound of $w$ needs at most $2w$ points by [the small support lemma](SparseCutPayments.md#small-supports-for-exact-prices). Every recorded point is an original neighbour of a tested candidate.

Compare $S_0$ to each later selection in both directions. Greedily choose discrepancies with $X=B$ and $c_E(B)>c_F(B)$. Record price $c_F(B)+1\le kA+1$ on $E$, since the cheaper side costs no more than the base price. Exclude the closed neighbourhood of the group and all neighbours of the recorded points. Degrees are at most $C$ by neighbourhood safety. Subsequent groups can therefore use disjoint supports. More than $2d+h$ groups in one direction would prove (1) by summing (3). Run until no such discrepancy remains, retaining all earlier exclusions.

Now use $F=S_0$, $E=S_1$ and seek $B$ with $X=B-\{x\}$ of equal price to $B$. Record that common price on $E$, at most $kA$. Equation (3) gives one unit per group even for price zero. The same greedy argument proves strict increase. This last pass is needed only once, so (2) is conservative.

## 2. Bare blockers determine the actual columns

Restrict the cleaned pool to any $P'$ where no candidate completes a triangle with two vertices of any single prescribed selection. Marked contacts that never block entry are harmless. Assume $k\ge\max(A+1,2)$ with $A$ integral. For $v\in S_j$ write
$$
                L_v=\{x\in P':xv\text{ is originally bare}\}.
$$
Each such list is independent, since an edge within it would mark both contacts. Every row has at most $A$ entries on each selection by singleton agreement. On independent groups the price counts columns hit.

**Reconstruction.** The multiset of nonempty lists $L_v$ is identical on every selection. In fact this conclusion alone only needs $2^{k-1}>A$.

For every nonempty set of at most $k$ rows the number of columns containing them all agrees. For independent rows this follows by inclusion-exclusion from union sizes. For other rows it is zero. If a discrepancy exists, choose a smallest nonempty set $J$ where the intersection counts differ, with difference $b\ne0$ between two selections. Such a set exists by inversion on nonempty subsets if the nonempty multisets differ. For every nonempty $R\subseteq J$, inversion on $J$ gives difference $(-1)^{|J|-|R|}b$ in the number of columns meeting $J$ exactly in $R$. Fix one row of $J$. Of the patterns containing it, $2^{|J|-2}$ have positive difference, since $|J|>k$. This exceeds $A$, impossible.

Consequently one may align the active columns across all selections simultaneously. Each aligned tuple has a common list. All its points are pairwise nonadjacent, since a shared bare neighbour forbids an edge. The tuple and its list induce a complete bipartite graph. These alignments are **nonedges** across the selections, so they cannot be substituted for the contact matching in TwoWaySwitches.

**Private neighbours of unrestricted groups.** In every independent subset of $P'$, each member $x$ has a column containing no other member. Otherwise pick one other member covering each of its at most $A$ columns. Together with $x$ they violate strict increase. This also handles a row with no entries. In particular, for every distinct nonempty list $L$ of size at least two, each $x\in L$ has a different list $L'$ with
$$
                              L\cap L'=\{x\}.                      \tag{4}
$$
The witnesses $L'$ are distinct as $x$ varies for fixed $L$. Thus if there are $m$ distinct lists then $|L|\le m-1$ whenever $|L|\ge2$. This tests distinct neighbourhoods even when the same column is repeated many times.

## 3. Scale and disjoint realizations

At the least failing cap take $n>M(C)$ and $h=\lfloor\sqrt{C\log C}\rfloor$. Start with any original maximum and take successive intrinsic maxima after deleting earlier selections. Fix $\alpha,\beta>0$ with $3\alpha+2\beta<1$ and set
$$
             r=\lfloor C^\alpha\rfloor,\qquad k=\lfloor C^\beta\rfloor .
$$
By [smaller-cap comparison](SparseCutPayments.md#2-consequence-at-the-least-failing-cap), every positive deficit $d_j$ satisfies $M(d_j)<rC$, so $d=O(\sqrt{rC\log C})$. In any exterior pool of order at least $\eta C^2/\log C$, for fixed $\eta>0$, retain at least half by imposing $A=\lceil K\log C\rceil$ on base contacts with $K$ sufficiently large. There are at most $C^2$ such contacts in total. Equation (2) then costs
$$
             O(r^{3/2}k C^{3/2}\log^{3/2} C)=o(C^2/\log C).
$$
Thus unless (1) holds, Section 1 applies on a common pool at this scale. The same conclusion holds for any prescribed disjoint selections with these deficit bounds.

Suppose the original exterior pool of that order has only bare blockers on all the selections. Equivalently one can start with such a subpool of the stated order. Write $N=|P'|=\Omega(C^2/\log C)$ after cleaning. There are
$$
       \Omega(C/\log\log C)\quad\text{vertex-disjoint induced copies of}\quad
       K_{r,\lfloor c C/(\log C\log\log C)\rfloor}                  \tag{5}
$$
for a sufficiently small fixed $c>0$. Each left part meets every selection exactly once and all cross edges are originally bare. Edges between different copies are unrestricted.

Here is the counting step. Most rows must see many **distinct** lists, even allowing repeated columns. On a chosen base selection group identical nonempty lists into classes of their full multiplicities. For rows seeing at most $b=\lfloor(\log C)/(4\log\log C)\rfloor$ classes, colour the classes independently with $q=\lceil K'\log C\rceil$ colours, padding each row privately to $b$ requests. Keep a row in its bin if monochromatic. Adjacent rows share no requested class. If there are $N_0$ such rows and $\rho=q^{1-b}$, expected total occupancy is $\rho N_0$ and twice the expected within-bin edge count is at most $\rho^2 N_0 C/q$. In each bin any independent group can enter after deleting **all copies** of the classes of that colour. Thus the sum of bin independence numbers is at most $C+qd$, allowing for the base deficit in each bin. The random ordering bound and Cauchy-Schwarz over bins and outcomes give
$$
                     C+qd\ge \frac{\rho N_0}{1+\rho C/q}.
$$
Since $\rho=C^{-1/4+o(1)}$, and $qd=o(C)$, we have $N_0\le 3C^2/q\le N/2$ for large fixed $K'$. This works with any of the prescribed selections as base.

Therefore the sum of distinct list sizes is $\Omega(C^2/\log\log C)$. By (4) there must be $\Omega(C/\sqrt{\log\log C})$ distinct lists. Also at least $\Omega(C/\log\log C)$ lists have size at least $c_0 C/\log\log C$ for small fixed $c_0$, since there are at most $C$ lists of size at most $C$. Retain one tuple per such list. Each candidate lies on at most $A$ lists, so every collection of $j$ retained lists has union of size at least $j c_0 C/(A\log\log C)$. Hall with repeated slots gives (5).

## 4. A simultaneous alternative with no assumption on the blockers

Fix $0<\lambda<\alpha$ and put $l=\lfloor C^\lambda\rfloor$. Under the same no-payment hypothesis and on the same $r$ selections, one of the following holds.

* Equation (5) holds with $l$ replacing $r$, on one common subcollection of $l$ selections.
* There are $\Omega(C/(r\log^2 C))$ independent candidates from the original pool. Each completes a triangle on at least $r/(2l)$ different selections. The two selection points of every recorded triangle are disjoint from those of every other record, including records of other candidates. The common strictly increasing prices of Section 1 hold for subgroups of these candidates of size at most $k$ on **all** $r$ selections.

Indeed work on the common cleaned pool of Section 1. If at least half its candidates have triangle blockers on fewer than $r/(2l)$ selections, sample $l$ selections uniformly without replacement. For each such candidate the expected number of hit selections is below $1/2$. Some sample therefore leaves at least a quarter of the cleaned pool without any triangle blocker there. The existing price agreement with the original base gives the bound $A$ on its bare entries per sampled selection, even if that base was not sampled. Apply Sections 2 and 3 to this restriction.

Otherwise retain the candidates with at least $r/(2l)$ active selections. The total number of contacts on the union is at most $r C^2$. Trim to $O(r\log C)$ contacts per candidate keeping a positive fraction. Greedily exclude the closed neighbourhood of a chosen candidate and the neighbours of all its contacts on the union. This costs $O(r C\log C)$ per step. The selected candidates have disjoint contact sets there, so choose one actual triangle per active selection at each candidate. No compatibility of independently chosen maxima is used.

For example $\alpha=1/4$, $\lambda=1/8$, $\beta=1/10$ are admissible. In the second outcome the total number of reserved triangle pairs is $\Omega(C^{7/8}/\log^2 C)$. The selections of occurrence may vary by candidate.

## 5. A positive payment from a large independent set

There is a regime where (1) itself is forced. Let $I$ be any independent set of size $C-a$, and $T$ any disjoint originally safe selection of size $C-b$. Let $N>0$ count vertices outside both. Under failure of (1),
$$
 \boxed{\displaystyle
 \frac{N^2}{(C+1)N+2C^3}\le b+4(a+b+h)+M(a).}                     \tag{6}
$$
In particular an independent maximum forces a net margin of order at least $C/\log^2 C$ at the least failing cap.

Indeed greedily reserve price two at owners in $I$ on the shrinking $T$, removing at most four support points per step and allowing repeated owners. For $q$ steps the set of distinct owners is independent and has price at least $2q$ on the original $T$. Equation (1) with $V=I,E=T$ therefore forces $q\le a+b+h$ under the no-payment hypothesis. Write $T'$ for the remainder.

At most $M(a)$ points of $T'$ have no bare neighbour on $I$. Their induced graph is triangle-free by safety of $T$, and any independent subset of these points can join $I$. For every other $t$ choose a bare neighbour $i_t\in I$. These neighbours are distinct since every owner now has price at most one. Moreover no $i_t$ can tip an edge in $T'$. Such a triangle would avoid its bare neighbour $t$, giving a second disjoint blocker. Hence **every choice of one representative per pair** is originally safe. The number $m$ of pairs is at least $C-b-4(a+b+h)-M(a)$.

Apply the [free exchange count](FreeExchanges.md#inserting-outsiders-simultaneously) directly. On the $N$ exterior points keep original edges and for each pair add all edges between the two exterior neighbourhoods. These neighbourhoods are disjoint by bareness. An independent set in this auxiliary graph admits a representative from every pair anticomplete to it, so it has size at most $C-m$. The random ordering argument gives a lower bound of $N^2/((C+1)N+2C^3)$, since each pair adds at most $C^2$ edges. This proves (6).

At the least failing cap choose an intrinsic maximum after removing $I$ for $T$. Then $b=O(\sqrt{C\log C})$ and $N=\Omega(C^2/\log C)$. Thus if $M(a)=o(C/\log^2 C)$, in particular if $a=o(\sqrt{C/\log C})$, (6) fails for $h=c C/\log^2 C$ with a sufficiently small fixed $c>0$. The resulting payment already uses $V=I,E=T$, since only this direction was tested. Equivalently failure at the smaller threshold of Section 3 requires $C-\alpha(G)=\Omega(\sqrt{C/\log C})$.

## 6. Boundary

Triangle blockers really do change reconstruction. Take two disjoint triangles $xab$ and $ycd$ with two disjoint bare edges $xu,yv$ attached to the triangle tips. On $\{a,b,c,d\}$ and $\{u,v\}$ the prices agree strictly on every subset of $\{x,y\}$, yet the first selection has no bare columns and the second has two. This is a local control, not a graph at failure order.

The structural alternative holds without a preprint independence estimate. It remains open whether either the aligned contacts or the distributed triangle witnesses permit a cap-preserving recovery. The two-way paths need not form common directed cycles. [Finite checks](exterior_profiles.py) cover the paper's local claims.
