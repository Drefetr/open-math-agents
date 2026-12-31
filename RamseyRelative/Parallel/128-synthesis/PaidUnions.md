# One paid deletion across all comparison sets

The matched sites of [MatchedContacts](MatchedContacts.md) can pay for an arbitrary further deletion **without raising the depth of the simultaneous escape theorem**. This credits a deleted point once in the order bill and in every union containing it, including unions where it belongs only to the new selection. The same statement holds when the comparison sets overlap arbitrarily.

## 1. A depth chosen independently of the opening

Use a maximum-order four-clique-free graph $G$ of order $n=L(C)>M(C)$ at a least failing cap. Safety excludes bare edges and triangles in the indicated graph. Intrinsic safety in an induced subgraph implies safety in its parent. Write $l=\log C$. Choose $b\ge1$, $m=M(b)$, where $M$ is triangle-free Ramsey order. Delete any $D$ with
$$
                           |D|\le m+b-1.
$$
In $H=G-D$ prescribe $q$ sets $B_i$ safe in **$G$**, of deficits $a_i=C-|B_i|$. For sufficiently large $C$ and a sufficiently small absolute $c>0$ use either range

* **A.** $m\le2C^{15/14}$, integers $t_i\ge4$ and
  $\sum_i(a_i+t_i^2 C^{1-1/t_i})\le cC/l$.
* **B.** $m\le2C$, $t_i=2$, $q\le c\sqrt C/l^{5/2}$ and $\sum_i a_i\le cC/l$.

Then one inclusion-maximal intrinsically safe $T$ in $H$ has
$$
           C-|T|<b,\qquad |B_i\cup T|>C+t_i\quad(1\le i\le q).       \tag{1}
$$
In particular the least $b$ with $M(b)+b>|D|$ works in these ranges. The point beyond a rank bound is simultaneous separation at this same depth.

### Reserving the additional payments

Take a triangle-free template $Q$ of order $m$ and independence $b$. Put $p=\max(0,|D|-m+1)\le b$. Match $p$ independent sites $y_j$ to independent old labels $x_j$ in $H$ outside $W=\bigcup_i B_i$. We choose the labels successively. Just before each choice the current bases are
$$
             R_i=B_i-\bigcup_{\text{earlier }j} N_H(x_j).
$$
Require that admitting the next label on **each** $R_i$ in $G$ needs at least $1+t_i$ omissions. Equivalently, the minimum hitting set of its bare neighbour singletons and opposite triangle pairs there has this size or larger. Also require $\sum_i |N_G(x_j)\cap B_i|\le K q l$, counting incidences with multiplicity.

Here and below we use the Ramsey growth estimates of [SupportedPools](SupportedPools.md), so $n=\Omega(C^2/l)$ and $b=O(\sqrt{m\log(2+m)})$. Degrees are at most $C$ by neighbourhood safety. The incidence cutoff costs at most $C^2/(Kl)$ candidates for $q>0$, since total incidence is at most $qC^2$. Fix $K$ large enough to lose at most $n/8$. The opening, $W$ and the closed neighbourhoods of earlier labels cost $o(n)$. At every step, including the last trim,
$$
                \sum_i(C-|R_i|)\le\sum_i a_i+K b q l.
$$
In A, $q=O(C^{1/4}/l)$ and the extra term is $o(C/l)$. In B it is $O(Kc C/l)$. Thus the [outsider bound](OmissionRecords.md#1-a-deletion-price-for-outsiders) excludes at most
$4C\sum_i(C-|R_i|+512t_i^2 C^{1-1/t_i})$ more points, below $n/8$ for small $c$ and large $C$. In B use $q\sqrt C=O(c C/l^{5/2})$. This proves existence. With no comparisons just take independent labels greedily.

For any fixed $i$ the label blocker families on the successive bases have pairwise disjoint supports. All are disjoint from the final trimmed base $R_i$. Every blocker used here persists in $H$.

### One simultaneous assignment on the final bases

We detail the parameter checks because applying the conclusion of a previous escape theorem after $D$ could increase the depth. Use the **assignment proofs** on $G$ with the final $R_i$. Centres lie outside $W,D$ and the closed label neighbourhoods. Exclude the [joint exceptions](JointReturns.md#2-excluding-large-joint-returns) and centres admitted with at most $t_i$ omissions on each final base. The extra joint exclusions cost at most $4C\sum_i(C-|R_i|)$. Keep the incidence cutoff as well. The pool still has order $N=\Omega(n)$.

Give each site a centre from this pool and the row of its neighbours in $\bigcup_i R_i$. We require adjacent rows disjoint and, for each nonempty independent group of $d$ sites and each $i$, a joint blocker hitting price at least $d+t_i$ on $R_i$. All blockers are measured in $G$. Here are the estimates guaranteeing this assignment.

* In A take $\zeta=1/14$, $\lambda=1-3\zeta+\zeta/1000$, $L=Kql$. A request of size $1\le s\le b+t_i$ admits at most $O(s^2+s^{9/4}L^{1/4}+s^2L)$ centres by [SupportedPools, (4)](SupportedPools.md#1-a-density-lemma-with-no-ramsey-assumption), with joint bound $4s$. Dividing by $s$ gives at most $C^{o(1)+\max(5(1+\zeta)/8+1/16,(1+\zeta)/2+1/4)}<C^\lambda$. Here $t_i=O(l/\log l)$. Thus [the estimate (9)](SupportedPools.md#3-forcing-a-large-request-family-in-every-large-remaining-pool) applies with $mC/N=O(C^\zeta l)$, total weighted group cost $o(1)$ through each site and intersection cost at most $4bLC/N=o(1)$.
* In B the exclusions imply [ShortRequests, Section 2](ShortRequests.md#2-a-local-supply-bound-after-one-exclusion), since joint returns include independent returns. The proof uses only original safety and blockers in the host $G$. The intersection cost is at most $4bqC(C/N)^2=O(c)$. In [Section 6](ShortRequests.md#6-simultaneous-assignment) bounded sizes cost $o(C^{-1})$ per index through a site and both tails cost $o(C^{-2})$ each. The size split there uses only $m=O(\sqrt C)$ in the small-template case, and the independent group count with $b^2=O(Cl)$ otherwise. Equivalently take the reference opening size $m-1$ for that split. All bounds use $m\le2C$ and pool order $\Omega(n)$, regardless of $|D|$.

The same local avoidance argument gives the required simultaneous rows. For $q=0$ use empty rows.

### Installation and decoding

Keep $H,Q$, add all row contacts and $x_jy_j$, and add independent new points $z_j$ seeing exactly $N_H(x_j)\cup N_Q(y_j)$. Each row is contained in a surviving neighbourhood. Thus any old edge in the row already has a tip in $H$. Rows avoid the labels and their neighbours. As in [MatchedContacts, Section 1](MatchedContacts.md#1-the-finite-construction), the old and template parts of each new point's neighbourhood have no contacts to one another. The former is triangle-free and the latter independent. Adjacent full rows are disjoint. Hence there is no four-clique, old bare edges stay bare, and template edges, matched edges and new point to template edges stay bare. A bare contact of a centre to its row gives a bare site contact, and each opposite pair gives a triangle.

For a safe output selection restore $x_j$ for each selected $z_j$ with $x_j$ absent. If $x_j$ is already present count $y_j$ as a virtual site instead. Restorations are safe simultaneously by label independence and the copied bare contacts and triangles. Virtual sites were absent and together with actual selected sites are independent. Let $U$ be the restored old part and $d,v$ the actual and virtual site counts. Total size is $|U|+d+v$ with $d+v\le b$.

An excess implies $C-|U|<d+v$. Extend $U$ to a maximal safe set in $H$. If (1) fails there must be an $i$ with $|B_i-U|\le C-|U|+t_i$. But actual sites force omissions on the final base, and virtual sites have their labels in $U$, so
$$
            |B_i-U|\ge d+t_i{\bf1}_{d>0}+v(1+t_i)\ge d+v+t_i .
$$
This is impossible. The graph would gain $m+p-|D|>0$ at cap $C$, contradicting maximum order.

## 2. Spending the same deletion in every union

Fix an original opening $Y$ of size $k$ and $H_0=G-Y$. Choose $b$ least with $m=M(b)>k$, in either range above. Then
$$
                 b\le r=m+b-1-k\le 2b .
$$
Indeed deleting a closed neighbourhood in a triangle-free extremizer gives $m\le M(b-1)+b+1$. Prescribe sets $A_i$ in $H_0$ safe in $G$ under the same budgets with $a_i=C-|A_i|$, reducing $c$ by a fixed factor. For **every** $Z\subseteq V(H_0)$ of size at most $r$, one maximal intrinsically safe $T$ of $H_0$ satisfies
$$
       |T-Z|>C-b,\qquad |(A_i\cup T)-Z|>C+t_i\qquad\text{for all }i.       \tag{2}
$$
Apply (1) to $D=Y\cup Z$ and $B_i=A_i-Z$. The extra deficit is at most $2bq=o(C/l)$ in both ranges. Extend the result back in $H_0$. In particular a subset of $T-Z$ of size above $C-b$ already works intrinsically in $H_0-Z$ with all the union bounds.

Thus any $q$ previously chosen near-maxima of deficit below $b$ permit one more with union above $C+t+\lfloor r/q\rfloor$ with **each** earlier one, taking a common allowed margin $t$ and deleting $\lfloor r/q\rfloor$ points of each. Iterate up to $q+1$ sets using this fixed increment. The deficit budget holds since $bq=o(C/l)$. At $k=C$, range B gives $\Theta(\sqrt C/l^{5/2})$ sets with pairwise union exceeding $C$ by $\Omega(l^3)$. Shared points can improve this guarantee further.

## 3. A simultaneous fractional obstruction

The price also tests covers much larger than the comparison list. Fix $Z_0$ of size at most $r$, let $E=V(H_0)-Z_0$, $R=r-|Z_0|$. For a maximal safe $T$ in $H_0$ form constraints
$$
   D_0(T)=T-Z_0,\quad D_i(T)=(A_i\cup T)-Z_0,\qquad
   h_i(T)=|D_i(T)|-c_i,\quad c_0=C-b,\quad c_i=C+t_i\ (i>0).
$$
Keep the family $\mathcal F$ with $h(T)=\min_i h_i(T)>0$. Cover it by representatives $T_j\in\mathcal F$ with integer radii $u_j\ge0$, meaning each $T$ has some $j$ with $|(T-T_j)\cap E|\le u_j$.

For **any** fractional deletion $x\in[0,1]^E$ of mass $R$ and any $\theta>0$, put $\beta=1-e^{-\theta}$. Then
$$
 \boxed{\displaystyle
  \sum_j \min_{0\le i\le q}
   \exp\!\left(\theta(h_i(T_j)+u_j-1)-\beta x(D_i(T_j))\right)\ge1 .}       \tag{3}
$$
The constraint can be selected separately for each representative after seeing the fractional deletion.

Indeed fix any such choices $i_j$. For each integral deletion $Z'\subseteq E$ of size $R$, use (2) on $Z_0\cup Z'$. Its successful $T$ has a representative $j$ with
$|D_{i_j}(T_j)-Z'|+u_j>c_{i_j}$. Thus at an integral vector the sum with the chosen terms and $e^{-\beta x(D)}$ replaced by $\prod_{w\in D}(1-\beta x_w)$ is at least one. This product sum is concave along every two-coordinate mass transfer, since each quadratic coefficient is nonpositive. Rounding to an endpoint without increasing the sum and iterating proves the same lower bound at fractional $x$. Now use $1-z\le e^{-z}$ and take the minimizing choices.

For example, take an integer $s\ge1$, $R\ge16s$, $\eta C\ge16s$ and a nonempty region $W$ with $|W|\le\eta C R/(16s)$ in $E$. Then at least one of the following holds.

* Some $T\in\mathcal F$ has **all** margins $h_i(T)>s$.
* Some $T\in\mathcal F$ has $|D_i(T)\cap W|<\eta C$ for **every** constraint with $h_i(T)\le s$.
* There are at least $\exp(4s)$ members of $\mathcal F$ pairwise at symmetric difference greater than $s$ on $E$.

Otherwise use a maximal such separated list as a cover of radius $s$. Load $W$ uniformly up to mass $R$ or saturation and distribute any remainder outside. Every representative has a constraint of margin at most $s$ receiving mass at least $16s$. With $\theta=1$ even $\exp(4s)$ such terms sum to less than one in (3).

This is a conditional way to force many separated selections after a common preliminary deletion. A dispersed family or large simultaneous margins can still escape. Nothing here forces supported groups from [SupportedPools](SupportedPools.md) to return jointly, or gives a universal order gain. These are paper arguments. [Finite checks](paid_unions.py) exercise mixed label and site payments and fractional covers.
