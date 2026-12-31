# Local label costs and a cover bound at every deficit

[OmissionForest](OmissionForest.md) needed a lower cutoff on the effective deficit. Two changes allow the test to include exact maxima. Each site gives up contacts only near its own matched labels, and the count averages this cost over the possible root sites. At a last leaf we count requests using the size of that leaf's component. This also removes the need for a cutoff on component sizes.

The resulting obstruction applies whenever the opening is $o(C/\log^3 C)$. Section 5 gives a consequence with no deficit condition on the input family. The proof uses the actual bare edges and triangles of one graph.

## 1. The bound

Use a four-clique-free graph $G$ of maximum order $n=L(C)>M(C)$ at a least failing cap. Here $M$ is triangle-free Ramsey order, and safety excludes bare edges and triangles of the indicated graph. Delete any $0\le k\le C$ points to form $H_0$. Put
$$
 b=\min\{r:M(r)>k\},\quad m=M(b),\quad l=\log C .
$$
Choose any further deletion $Z$ of size $p\le b$, put $H=H_0-Z$, and choose $W\subseteq V(H)$ with $|W|\le C\omega$, $1\le\omega\le\max(1,\sqrt{C/(m l^3)})$.

Consider all inclusion-maximal safe $T$ of $H_0$ with $C-|T-Z|<b$. For $k\ge\sqrt C$ we may optionally discard the members covered by one [weighted list](WeightedTemplate.md#1-the-weighted-theorem) of total weight less than one, using the same $Z$ as in [OmissionForest](OmissionForest.md#1-statement).

Cover the remaining family by representatives $B_i$ safe in $H_0$ and disjoint from $Z$, using
$$
 a_i=C-|B_i|<b,\qquad t_i=|B_i-W|,\qquad
 |(T-Z)-B_i|\le u_i,\qquad r_i=a_i-2u_i+1\ge1 ,
$$
where $u_i$ is a nonnegative integer. The covering inequality need hold for only one index per $T$. For an absolute constant $K$ put
$$
        z_i=\frac{K m l}{C}\left(\omega^2 l^2+
                         \frac{a_i+t_i+1}{r_i}\right).
$$
For sufficiently large $C$,
$$
                    \boxed{\qquad\sum_i\sum_{j=r_i}^{b} z_i^j
                                      \ \ge\ 1-o(1).\qquad}       \tag{1}
$$
Without the optional list the lower bound is one. In particular an exact maximum can be tested with $r_i=1$. The estimate is useful when the bases $z_i$ of the powers are small.

## 2. Local restrictions for matched labels

Take a triangle-free template $Q$ of order $m$ and independence $b$. Match $p$ independent labels $x$ of $H$ to distinct independent sites $y_x$ in $Q$. Let $X$ be the labels, $Y$ their sites. As in [OmissionForest, Section 3](OmissionForest.md#3-conditioning-on-all-other-sites), use labels and candidate centres with closed incidence at most $L=\lceil K_0\omega l\rceil$ on $W$. We may exclude $W$ from both pools since $|W|=o(n)$. Each label draw has $\Omega(n)$ choices after earlier closed neighbourhoods are removed, and the centre pool has size $\Omega(n)$. This follows by total incidence at most $(C+1)|W|$, degree at most $C$, $b=O(\sqrt{C l})$, and $n=\Omega(C^2/l)$. With a weighted list use the same uniform eligible label draws and prescribed lists at each candidate centre as in that reference. Excluding $W$ still costs $o(n)$ choices. The prescribed lists avoid $X\cup N_H(X)$.

For a site $v$ use
$$
 X_v=\{x:y_x\in N_Q[v]\},\qquad h_v=|X_v|.
$$
Its row at centre $w$ consists of
$$
               (N_H(w)\cap W)-N_H(X_v)
$$
together with its prescribed lists if present. Here $N_H(X_v)$ is the union of the open neighbourhoods. All rows avoid the labels themselves. Use a uniform assignment with disjoint rows at adjacent sites. As before, each row has size at most $L+O(C^\lambda l)$ with $\lambda<1/32$. Neighbour restrictions exclude at most $bC(L+O(C^\lambda l))=o(n)$ choices at any site. Conditional on all labels and on sites outside an independent group, the centres in the group are independent and each atom has probability $O(1/n)$. This remains true for site-dependent rows. For the upper end of the allowed range of $\omega$, use $b=O(\sqrt{m l})$ to obtain $b\omega l^2/C=O(l/\sqrt C+l^{5/2}/\sqrt C)$. The weighted tests still pass with probability $1-o(1)$ by the same joint bound relative to independent pool draws.

**Graph check.** Install the rows, add $xy_x$ and a new vertex $z_x$ with neighbourhood $N_H(x)\cup N_Q(y_x)$. The row at $y_x$ avoids $N_H(x)$, so $xy_x$ stays bare. Every site adjacent to $y_x$ also avoids $N_H(x)$, so there is no crossing edge within the neighbourhood of $z_x$. Matched edges cannot violate this since labels and their matched sites are independent. Thus its only internal edges are old ones already tipped by $x$. Rows lie in single neighbourhoods and adjacent rows are disjoint. Consequently the graph is four-clique-free, old bare edges persist, template edges stay bare and contacts from $z_x$ to template sites are bare. Every old bare contact at $x$ is copied as a bare contact at $z_x$.

The [matched decoder](MatchedContacts.md#1-the-finite-construction) therefore applies. A chosen $z_x$ restores $x$ if absent, otherwise counts $y_x$ as additional. Restored labels preserve old safety and do not belong to any row. An excess gives a safe $U$ in $H$ with more than $C-|U|$ independent counted sites. When the weighted tests pass, $U$ cannot extend to a discarded maximal set. The additional sites charge the prescribed label blockers, which are still disjoint from the **prescribed** site blockers. No avoidance by the extra regional contacts is needed for that charge.

The saving is the identity
$$
                  \sum_v h_v=\sum_{y\in Y}(1+\deg_Q y)
                      \le b(b+1)=O(m l).                         \tag{2}
$$
This uses [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex) and holds also for bounded $b$ after enlarging the constant.

## 3. Minimal groups with different domains

Fix an index and omit its subscript. If $U$ extends to a maximal set covered by $B$, then $|U-B|\le u$ and $|B-U|\le C-|U|-a+u$. Discard additional sites whose labels are outside $B$, at most $u$ of them. At each actual site $v$ take all blockers of its centre on
$$
     D_v=(B\cap W)-N_H(X_v),\qquad C-|D_v|\le a+t+Lh_v .
$$
Use the forbidden cliques of $H_0$, in which $D_v$ is safe. Their required points survive and are installed. A bare singleton is isolated in the whole row, and a pair forms a triangle at the site. Additional sites have empty lists. Thus $B-U$ hits every blocker.

For a group $J$ write $\tau(J)$ for the minimum number of points meeting its lists. Choose a minimal subfamily with $j-\tau(J)>a-2u$, where $j=|J|$. It exists by the preceding bounds. Then $j\ge r$, $\tau(J)=j-r$, and removing any site preserves $\tau$. Exactly as in [OmissionForest, Section 4](OmissionForest.md#4-a-minimal-failure-and-its-forest), each point of a minimum hitting set occurs at two or more sites. Join sites sharing such a point. In every component of size $d$, at most $d-1$ hitting points are used. In particular any actual centre can join its own $D_v$ after at most $d-1$ omissions from the union of the other footprints in that component. A footprint at $v$ is the intersection of its centre's neighbourhood with $D_v$, of size at most $L$. These facts use the same hitting set even though the domains differ.

## 4. Averaging the roots

Fix an independent group $J$ and its roles. Apply the [popular request lemma](OmissionForest.md#2-removing-popular-short-requests) at each $D_v$ separately with request length $d$, the size of its proposed component. These exceptional sets may be fixed before the centres of $J$ are drawn. Write $P_*=C/n$ and $A_v=1+a+t+Lh_v$.

* An exceptional root has probability at most $K_1 P_* A_v$. A child in a spanning tree has probability at most $K_1 P_* L$ because it must see a point of its parent's footprint. Isolated additional sites cost $O(P_*)$ at the earlier label draws, since their labels must lie in $B$. An isolated actual site must be admitted with no omissions, costing $O(P_* A_v)$ by the same lemma.
* In a component of size $d\ge2$ without an exceptional centre, choose a rooted spanning tree and expose a nonroot leaf last. It must be admitted by a request of size at most $d-1$ from at most $(d-1)L$ exposed points. The number of requests is at most $(eL)^{d-1}$ by the binomial sum bound. Each admits $O(d^3)$ nonexceptional centres. Thus the entire component costs at most
$$
        (K_1P_*L)^{d-2}\,K_2d^3(eL)^{d-1}/n
                    \ \le\ K_3^d P_*^d (L^2)^{d-1}.              \tag{3}
$$
Here $1/n=O(P_*^2)$ by $n\le C(C+1)$. The estimate absorbs $d^3$ into a constant to the power $d$. It needs no division into small and large components.

Specify roles, root types, designated last leaves and the root set at a cost at most constant to the power $j$. Each nonroot can choose its parent in at most $j$ ways. Given a forest, its exposure order can be fixed deterministically. Conditional independence gives the product bound, including in (3) where the root was free. The additional-site probabilities can be multiplied first since the remaining bounds hold for every admissible label history. Hence the probability for a given $J$ is at most
$$
                   (K_4 P_*)^j\prod_{v\in J}(A_v+jL^2).
$$
Sum over independent groups, bounding the elementary symmetric sum of nonnegative weights by the $j$th power of their sum divided by $j!$. By (2) the resulting bound is
$$
 \left[K_5 P_*m\left(\frac{1+a+t}{j}
                      +\frac{L l}{j}+L^2\right)\right]^j
                          \le z^j .
$$
This is where a site with many neighbouring matched labels is paid for by its actual frequency. Summing over $j$ and representatives proves (1), since a smaller failure probability together with the weighted tests would allow order $n-k+m>n$ at cap at most $C$.

## 5. A consequence without a shallow exception

Put $D=C/(m l^3)$ and suppose $D\to\infty$. Fix any $Z$ as above and choose $|W|\le C D^{1/4}$. Either some remaining maximal selection has
$$
                |(T-Z)-W|>(a(T)+1)\sqrt D\,l^2 ,
$$
or at one effective deficit $0\le a<b$ there are at least
$$
                             D^{(a+1)/10}
$$
remaining maximal selections with traces off $Z$ pairwise at symmetric difference greater than $\lfloor a/4\rfloor$.

Indeed if the escape fails, take a maximal separated list at each $a$, using $B=T-Z$ and $u=\lfloor a/4\rfloor$. These lists cover and $r\ge(a+1)/2$. With $\omega=D^{1/4}$ we have $z\le K_6/\sqrt D$. If every list were smaller than displayed, the sum in (1) would be at most
$$
              2\sum_{a\ge0}D^{(a+1)/10}(K_6/\sqrt D)^{(a+1)/2}
                     =o(1).
$$
This includes $a=0$, where the result requires distinct traces. For $k\le C^\kappa$ with fixed $\kappa<1$ the base $D$ grows polynomially. At $k=C$ the factor $m l^3/C$ in this estimate is too large. The full-opening small-deficit obstruction and the general comparison remain open.

## 6. Choosing the region and the deletion from the family

Use the whole family of maximal safe sets of $H_0$ of deficit below $b$, without any optional list. Continue to assume $D\to\infty$.

First, any cover as in Section 1 with $Z$ empty and $u_i\le\lfloor a_i/4\rfloor$ has at least $\Omega(D^{1/3})$ representatives, with **no prescribed region**. Indeed an empty cover is excluded by (1). For $1\le q\le D^{1/3}$ representatives use their union for $W$ and $\omega=q$. Since $a_i+1\le 2r_i$, $z_i=O(q^2/D)$ and (1) gives $1\le O(q^3/D)$.

There is a stronger tradeoff when $b$ grows. For sufficiently small absolute $\eta>0$ take any integer
$$
  1\le q\le\eta\sqrt D,\qquad h=\lfloor b/(8q)\rfloor\to\infty,
  \qquad f=\eta h D l^2 .
$$
Then at least one of the following occurs.

* There is a list of $q$ maximal selections, each contributing more than $f$ points outside the union of the earlier ones.
* There are at least $\exp(h/4)$ maximal selections pairwise at symmetric difference greater than $\lfloor h/4\rfloor$.

Here all selections are from the original family before $Z$ is chosen. In particular for $\sqrt C\le k=o(C/l^3)$ one can take $q=\lfloor\eta\sqrt D\rfloor$. Indeed $m>k$ and $b=\Omega(\sqrt m)$ give $b/\sqrt D=\Omega(l^{3/2})$. Thus even at the largest such $q$, the second alternative alone supplies more than $q$ selections.

**Proof.** If the first outcome fails, greedily stop with a union $W_0$ of at most $qC$ points such that every selection has at most $f$ points outside it. The family is nonempty by (1). We have $f=o(C)$ since $b D l^2/C=b/(m l)=o(1)$. Each selection meets $W_0$ in at least $C/2$ points.

Suppose the second outcome fails too. Take a maximal list separated as there, of size less than $\exp(h/4)$. A uniform $b$-subset $Z$ of $W_0$ meets each fixed list member in expectation at least $b/(2q)\ge4h$. The hypergeometric lower-tail bound gives probability at most $\exp(-h/2)$ of fewer than $2h$ hits. Fix a single successful $Z$ by the union bound. By maximality every selection meets it in at least $2h-\lfloor h/4\rfloor$ points.

Now use $W=W_0-Z$ and $\omega=q$. Among selections still satisfying $C-|T-Z|<b$, take a new maximal list separated at the same distance **before** removing $Z$. This list also has size less than $\exp(h/4)$. Use its traces $B=T-Z$ as representatives with radius $\lfloor h/4\rfloor$. They cover since deletion cannot increase distance. Each has $a\ge7h/4$, $r\ge h$, $a+1\le 2r$ and $t\le f$. Hence
$$
                 z\le K\left(\eta^2+2/(D l^2)+\eta\right)\le 1/4 .
$$
The left side of (1) is at most $(4/3)\exp(h/4)4^{-h}=o(1)$, a contradiction.

This leaves a concrete obstruction at sublinear openings. The same graph must supply widely spread selections or large separated families even when all initial deficits could be zero. Neither type has been excluded.

[Finite checks](local_label_costs.py) exercise the localized graph construction, the decoder and the root sum.
