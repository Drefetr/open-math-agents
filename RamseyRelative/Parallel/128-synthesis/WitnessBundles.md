# One selection per label for a whole bundle of routes

[FullStarts](FullStarts.md) found disjoint routes with an actual witness for each route. Now **all routes assigned to a label have the same witness**. It can vary between labels. We prove this for the private blockers on one prescribed maximum in [ChoiceLayers](ChoiceLayers.md) and for the much larger sample of [MovingBases](MovingBases.md). The latter gives $\Omega(C\sqrt g/(\log g)^3)$ disjoint routes with $g=\log C/\log\log C$, using no four-clique-free independence preprint.

The proof gives an order gain if a packing fails. The price of insisting on a common selection within each bundle is a larger multiplier in the activity test. The near-maxima still have sublinear deficit in both applications.

## 1. A finite disjointness lemma

Here is the alternating-tree argument for the hypergraph matching bound, included to specify the certificate we use. Each label offers a family of sets of $s\ge1$ physical resources each. Either we can choose one set per label, pairwise disjoint, or some nonempty label set $B$ has all its offers hit by a set $Z$ with
$$
                       |Z|\le 2s(|B|-1).                             \tag{1}
$$
Distinct labels may have equal offers.

Take a largest partial assignment and an unassigned root. Build a list of candidate offers. Each uses the root or the label of a currently assigned set blocking an earlier candidate. A blocker is any assigned set intersecting that candidate. Require each new candidate to avoid all earlier candidates and all their blockers. Thus blocker lists are disjoint. Keep only candidates having at least one blocker.

More precisely, among maximum assignments and lists with this root unassigned, minimize the sequence of blocker counts lexicographically, padding by infinity. There are finitely many choices since each list entry has a new blocker. No eligible next candidate can have a blocker, since appending would improve the sequence. Nor can one have none. In that event install it, releasing its label's old assigned set if present. Reaching the root increases cardinality. Otherwise the released set blocked a unique earlier candidate. If that candidate still has a blocker, truncate just after it. Earlier counts are unchanged and its count fell. If it has none, install it in turn and repeat backwards. Each installed set misses all earlier candidates and all their blockers, so these changes preserve the retained prefix and its label justifications. This proves the claim.

Take $B$ to consist of the root and all blocking labels. The union $Z$ of candidates and blockers meets every offer from $B$. There are $|B|-1$ blockers and at most that many candidates, proving (1).

## 2. Paying for failure

Use a four-clique-free $G$ of order $n$ and safe cap $C$. Fix a label set $I$. For a maximal safe selection $S$ put $A=S\cap I$, $d=C-|S|$. Call it active for multiplier $h$ if $d<h|A|$. If some nonempty $D\subseteq I$ and $Y\subseteq V(G)-I$ satisfy
$$
 |Y|<h|D|,\qquad |Y\cap S|\ge h|A\cap D|-d
                     \quad\text{for every active }S,                 \tag{2}
$$
delete $Y$ and give each label in $D$ another $h$ independent twins, expanding edges completely. This gains order at cap $C$. Indeed any safe output projects to an originally safe set, since original bare edges stay bare on their surviving fibres and triangles lift. Extend that projection to a maximal $S$ in $G$. Output size is at most $|S|-|S\cap Y|+h|A\cap D|$. This fits also for inactive selections. Four-clique exclusion follows by projection. Thus at maximum order $L(C)$ the payment (2) is impossible.

## 3. A prescribed maximum and its layers

Fix an original maximum $T$ of size $C$ and labels $I$ outside it. Suppose each label has $k$ blockers on $T$ (bare neighbours or pairs forming triangles with the label), disjoint **over all lists**. For each active $S$ pick one omitted point per blocker of each label present. These points are in $T-S$. Project each original forbidden clique in $T\cup S$ to any pair between $T-S$ and $S-T$. Every such clique meets both differences. A matching of projected pairs covers all but at most $d$ points of $T-S$, since returning any subset after removing its projected neighbours is safe. This is Hall with $d$ dummy points. Fix any such matching.

For a present label $i$, keep routes $i,x,y$ where $x$ is its picked point and $xy$ a matched pair with $y\in S-(T\cup I)$. Suppose at most $p$ labels see any of the points on $i$'s list, counting the union over its list. Thus at most $p$ of its matches end in $I$. Arbitrarily prune at most $u$ more routes per occurrence. Fix $b\ge1$ and set
$$
                  h=2b,\qquad k\ge 3b+p+u-1.                        \tag{3}
$$

**Theorem.** At maximum order every label gets $b$ routes from one active selection, with all internal points and terminals distinct globally. This holds after all the choices above.

Offer for each label every $b$-subset of its retained terminals on any one occurrence. The internal points are already separated by ownership and lie in $T$, outside the terminal domain. A failure gives (1) with $s=b$. On each active $S$, for each label in $A\cap B$ at most $b-1$ retained routes miss $Z$. The uncovered starts in the original matching cost at most $d$ **in total**. Terminals are distinct within this selection. Hence
$$
             |Z\cap S|\ge(k-p-u-b+1)|A\cap B|-d.
$$
Discard any unused resources from $Z$ so it avoids $I$. This gives (2) with $D=B,Y=Z$, a contradiction. The total deficit allowance in this argument is essential when a single occurrence may have far fewer than $b$ routes at some of its labels.

**At Ramsey order.** Apply [ChoiceLayers, Sections 1–4](ChoiceLayers.md) with $T$ prescribed and the stronger lists there, using the independence input only for this application. In each layer take **all** corners as labels. Private blockers see only the labels of their own group, so $p\le3$. To separate lists within a group of at most three corners, start with $5k$ private records per corner and keep $k$ greedily per corner. At most $4k$ records of a later list meet previously used points. Thus $k=\Omega(g)$ is possible. Choose $b=\lfloor k/5\rfloor$, $u=\lfloor k/5\rfloor$. Layers of order $\Theta(C/\log C)$ cover all but an arbitrarily small fixed fraction of the vertices. Within each layer the theorem gives $\Omega(C/\log\log C)$ physically disjoint routes. Deficit is below $2b|I|=O(C/\log\log C)$ taking $k=\Theta(g)$. The theorem applies separately per layer. Each selected entrant is outside the entire layer and the prescribed maximum.

## 4. Moving starts outside a common maximum

Suppose instead each occurrence $(S,i)$ on every active selection offers at least $t$ disjoint pairs $x,y$ with $x\notin S\cup I$ and $y\in S-I$. The possible first points belong to fixed disjoint pools indexed by the labels. A terminal can be another label's potential first point. Let $a\ge1$ bound $|A|$. Take
$$
               h=8b,\qquad t\ge ha+9b.                              \tag{4}
$$
At maximum order each label gets $b$ pairs from one occurrence with **all** physical resources distinct across both roles.

Indeed offer the $2b$ points of any $b$ pairs in one occurrence. Failure gives $|Z|\le4b(|B|-1)$ in (1), using only resources outside $I$. Discard from $B$ labels whose pools contain at least $8b$ points of $Z$. Fewer than half are discarded, leaving $D$ with $h|D|>|Z|$. On an active selection meeting $D$ use just one such label. At most $b-1$ of its pairs avoid $Z$, and fewer than $8b$ hit $Z$ through the first point. Therefore $|S\cap Z|\ge t-9b\ge ha$. This suffices in (2) with $Y=Z$. This step handles the possible coincidence of the two roles across selections.

For the [MovingBases sample](MovingBases.md#2-finding-the-pools-at-ramsey-order) in any fixed positive-density region, at maximum order of a least failure take
$$
 m=\lceil Cg^{1/8}\rceil,\quad
 a=O(C\log g/\sqrt g),\qquad r=\Omega(C/(g^{1/8}(\log\log C)^2)).
$$
Here $r$ is the common number of disjoint blockers in the separated pools and $m$ counts labels. The construction of these lists and the bound on $a$ are independent of the multiplier. By [the local matching proof](FullStarts.md#1-a-local-matching-on-each-occurrence), on each occurrence any projection there gives at least $r-|A|-d$ disjoint pairs. Indeed the omitted starts within one neighbourhood are safe, and a cover of the projected pairs allows all uncovered starts to accompany the uncovered part of $S-A$.

Choose $b=\lfloor c g^{3/8}/(\log g)^3\rfloor$ with $c>0$ sufficiently small. Then $(8b+1)a+9b\le r/4$ eventually, since $\log g\sim\log\log C$. Thus one may even prune to $t=\lfloor r/2\rfloor$ arbitrarily before applying (4). Each witness has deficit below $8ba=O(C/(g^{1/8}(\log g)^2))$. This proves the stated total $mb$ and common-witness assertion. Neither the maximal selections nor their remaining vertices have to be disjoint.

## 5. A common deletion and a common seed

**Robust form of Section 4.** Pay $K$ vertices $Y$ up front and use the surviving labels $I'=I-Y$. Use maximal intrinsic selections $S$ in $H=G-Y$ and $A=S\cap I'$, still measuring $d=C-|S|$. Assume the occurrence lists of (4), allowing deleted first points in those lists. Then at most
$$
                           l=\lfloor K/(2b)\rfloor
$$
surviving labels need be missed, with **no deleted point used in any chosen route**.

Drop offers touching $Y$. Add $l$ dummy options of size $2b$ to every label, the same disjoint sets of fresh points for all labels. A full assignment proves the result. In the proof of (1), for a failure on $B$ at least $l$ of the blocking assignments must be dummy options. Indeed every dummy option has to be met and a dummy candidate must itself be blocked by the identical assigned option. Thus the real part $Z$ of that certificate satisfies
$$
           |Z|\le4b(|B|-1)-2bl .
$$
Discard labels in $B$ whose pools contain at least $8b$ points of $Z\cup Y$. The surviving $D$ satisfies
$$
  8b|D|-|Z|-K\ \ge\ 8b|B|-2|Z|-2K\ \ge\ 8b+4bl-2K>0.
$$
For any active $S$ meeting $D$ the Section 4 count applies with $Z\cup Y$ on first points. Terminals already avoid $Y$, hence $|Z\cap S|\ge ha$. Applying the payment in $H$ gains more than $K$ points, contradicting maximum order of $G$. This also proves robustness when no active selection meets some labels.

For the moving sample the occurrence hypothesis persists. Intrinsic selections in $H$ are originally safe. Use the original blockers and original projected cliques to match the omitted points, allowing first points in $Y$ until the packing step. The local lower bound still holds since the cap comparison there is in $G$.

**Shared seed.** For any originally safe $P$, take $Y=N_G[P]$, so $K\le(C+1)|P|$. All resulting witnesses take back the same $P$. There are at least
$$
             m-(1+L)|P|-\lfloor (C+1)|P|/(2b)\rfloor
$$
successful labels, where $L=O(g^{1/8}\log C)$ bounds sampled neighbours at every vertex by the construction in MovingBases. This estimate holds for each choice of seed with the same sample. For $|P|=o(\sqrt g/(\log g)^3)$ the missed fraction tends to zero, and at a sufficiently small constant times that scale at least half the labels still succeed. Each selected witness has $|P|\le d<8b|A|$. Its $b$ distinct terminals coexist with the seed and its label, with all assigned pairs across the successful labels physically disjoint and outside the closed neighbourhood of the seed.

## 6. Boundary

A route-by-route assignment does not itself yield this conclusion. For example give two labels the respective terminal options $\{1,2\},\{3,4\}$ and $\{1,3\},\{2,4\}$, one option per occurrence. Both can get two distinct terminals by mixing occurrences, but every pair of whole options intersects. This is an abstract obstruction to pooling, not a first failure. [Checks](witness_bundles.py) exercise the disjointness certificate, both payments and a graph example.

The proof uses order to force simultaneous compensation within each label. It does not show that all labels use one common maximum, or that one can always find the deficient family needed to gain order.
