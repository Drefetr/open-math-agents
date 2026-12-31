# Two lost contacts per unrepeated site

The insertion argument has another direction. Among excesses using the fewest sites, maximize the number of sites whose labels are already present. This forces **strict Hall expansion into the original old selection**, even for dense links. With a sublinear payment at Ramsey order it gives two disjoint lost contacts per unrepeated site, without the link moment assumption of [LabelReturns](LabelReturns.md). Some losses can still be witnessed by triangles using other sites.

## 1. The exchange

Use [MatchedOverlay](MatchedOverlay.md). The old four-clique-free graph $R$ has order $n-k$ and safe rank at most $C-a$, $a\ge1$. Old safety excludes bare edges and triangles in $R$. The $m$ sites have distinct labels $y_i$. They carry both the induced label graph $B$ and a triangle-free graph $Q$ disjoint from $B$, with no triangle using a $Q$ edge. Retained rows $K_i\subseteq N_R(y_i)$ are disjoint across template edges. All contacts to sampled labels are retained. These properties suffice for the exchange. In particular rows may be thinned beyond the isolate convention if sampled contacts are protected.

Fix any exclusions, excluding a site whenever its label is excluded. Use the installed graph **before** physical deletion. If there is an avoiding safe $(C+1)$-set, choose $U\cup J$ minimizing site count $j=|J|$ and then maximizing repeats $r=|U\cap y(J)|$. Here $U$ is old and $J$ is independent in $Q$. Put $J_0=\{i\in J:y_i\notin U\}$. For $i\in J_0$ keep only losses $x\in U\cap(N_R(y_i)-K_i)$ witnessing at least one of

* $y_ix$ is bare in $R$,
* $y_ixz$ is a triangle of $R$ with $z\in U$,
* $y_ixh$ is a triangle of the installation with $h\in J$ a site,
* $ih\in B$ for some $h\in J_0$ also losing $x$. This records a triangle with two candidate labels.

Denote the resulting set by $D_i$. It contains no sampled label. Then
$$
 \boxed{\qquad \left|\bigcup_{i\in I}D_i\right|\ge |I|+1
                  \qquad(\varnothing\ne I\subseteq J_0).\qquad}       \tag{1}
$$

**Proof.** Remove $X=\bigcup_{i\in I}D_i$ from $U$ and insert $y(I)$ while initially keeping all sites, including their own copies. No old repeat is lost. Check the new conflicts.

* A new old bare edge to a point of $U-X$ would have been bare at the corresponding site if retained, since no triangle uses $Q$ and all other edges project to old edges. Hence that point was a recorded loss. A new old triangle with two such points likewise needs a lost contact and was covered.
* A new triangle with one inserted label, one remaining old point and one site needs a missing contact at the inserted label's copy by safety before the move. This is the third record.
* For a triangle with two inserted labels $y_i,y_h$ and $x\in U-X$, both contacts to $x$ cannot have been retained. If exactly one was lost, the other site gives a third record. If both were lost, the fourth record covers it. This last case is vacuous with unique losers below.

* Triangles involving only inserted labels and sites would occur on the original sites. An edge between a label and its own copy does not exist. Between distinct indices every new edge among labels and sites is supported whenever the corresponding site edge was supported. Indeed its old tip continues to see the replaced endpoints. A site tip sees their labels since sampled contacts are protected and template edges lie in no triangle.

This exhausts the possibilities. If $|X|<|I|$, discard $|I|-|X|$ sites to contradict minimality. If $|X|=|I|$, keep every site to contradict maximality of repeats. This proves (1). In particular there is a matching of all $J_0$ into its recorded losses avoiding any one prescribed point, by Hall.

## 2. The price of unique losers

Use ordinary ownership, with isolates kept. Pay for every old point whose user graph in $Q$ has two or more edges. These points cannot be sampled labels. For a single edge choose one owner however desired. Then on the unpaid points each loss belongs to just one site. By (1) we can simultaneously choose **two** recorded points for each $i\in J_0$, distinct throughout and disjoint from the $r$ repeats. Thus the very same $U$ carries
$$
                       2j-r\le |U|=C+1-j                              \tag{2}
$$
distinct witnesses. Each loss is seen by a rival outside $J$. The argument does not assert two different rivals, or two disjoint blocking triangles.

In the independent sampling regime of [LabelReturns, Section 4](LabelReturns.md#4-cost-at-ramsey-order) the expected payment is at most
$$
 |R|(m_{\rm in}\Delta^2\rho^3+m_{\rm in}^2\Delta^2\rho^4),
 \qquad \rho=C/N ,
$$
where $m_{\rm in}$ is the original site count, $N$ the sampling region size and $\Delta$ the template degree bound. Count pairs of template edges sharing an endpoint and disjoint pairs before cleaning. This is $o(m_{\rm in})$ when $N=\Omega(n)$, $n\ge M(C)$, $m_{\rm in}=O(C(\log C)^A)$ and $\Delta\le C^\gamma$ with fixed $\gamma<1/2$, by the Ramsey estimate used there. No triangle count occurs.

## 3. Recovery with a half charge

Write $Z$ for the payment and any further exclusions, with $m>k+|Z|$. For each avoiding old safe $U$ of depth $d=C-|U|<\alpha(Q)$ put
$$
 R_U=\{i\text{ unpaid}: y_i\in U\},\quad
 L_i(U)=U\cap(N_R(y_i)-K_i),\quad
 F_U=\{i\text{ unpaid}: y_i\notin U,\ |L_i(U)|\ge2\}.
$$
It suffices for recovery that $\alpha(Q[R_U\cup F_U])\le d$ for every such $U$. A minimum-site, maximum-repeat excess would need $d+1$ independent sites in this list by (1). Physical deletion cannot create safe sets. The list can be filtered further by requiring each retained row to pass its exact singleton test with $U$.

A simpler sufficient upper bound on the size of the selected site set is
$$
             \alpha(Q[R_U])+\left\lfloor |U\cap P|/2\right\rfloor,
                   \qquad P=\bigcup_{i\text{ unpaid}} L_i(V(R)-Z).
$$
Indeed (2) charges only unpaid lost points. One may restrict $P$ to losses at sites outside $R_U$. This gives an orientation-independent half charge if one uses all surviving contested points. It is a bound for the extremally chosen excess, not for arbitrary selections.

One can choose owners jointly to enforce the list test. For example, if $\alpha(Q[R_U])\le d$ throughout, forbid every pair of losses at the same site occurring in any such $U$ with its label absent. Each prohibition is a binary clause on the two ownership decisions. Satisfiability suffices. The full list test allows several such pairs whenever the template still controls the independence number.

## 4. Removing even the mixed records

There is a separate deterministic option when one needs actual old blockers. For each old $x$, partition its users into connected components of **$B$** on those users. Retain whole components so that no template edge has both ends retained. For instance discard every component incident to a template edge within the users. No sampled contact is lost because the user graph of a sampled point has no template edge.

If $i$ loses $x$, every label neighbour $h$ seeing $x$ loses it too. Hence third records disappear. For a singleton in (1) the jointly lost case cannot arise in the insertion proof. Thus every nonrepeat has at least two losses belonging to actual old blockers. For joint expansion one must still include triangles with two inserted labels. In this option a lost point can belong to several sites, so (2) need not follow. A losing user need not itself have a template rival at that point, so the direct rival probability estimate of MatchedOverlay cannot simply be imported.

[Checks](double_losses.py) exercise both the repeat exchange and sharpness of the two-point requirement. At maximum order the outstanding obstruction is a surplus installation in which every orientation still leaves a sufficiently large independent list. Failure of the list test alone does not certify an actual excess. The comparison remains open.

**Sharp control.** Take $s\ge2$ old copies of the bipartite graph with labels $i,l$ both seeing $x,y$, and $l$ also seeing $w$. Each module has unique maximum $\{x,y,w\}$. Give the two labels adjacent sites and give both contested points to the site of $l$. Then the site of $i$ is empty towards old vertices. At $C=4s-1$ the old deficit is $s-1$. An excess must use all three old leaves and one site per module, necessarily the site of $i$. There are no repeats and exactly two losses per site. Splitting the two contacts instead gives no site with two losses. Every repeat-bearing module costs at least one unit of old rank, so the list test now succeeds. These are local installations below Ramsey order.
