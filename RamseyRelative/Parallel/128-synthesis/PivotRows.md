# Returning the pivots that a site selection actually uses

The one-site exception of [PairedSites](PairedSites.md) can be handled without finding a single small blocking row for an exact maximum. Delete one old pivot per template colour and give its surviving neighbourhood to the sites of that colour. A safe selection using a site can return its pivot. For multiple sites this forces the exterior pattern used in the star argument to contain **all used pivots simultaneously**.

At Ramsey order this gives a test at almost every vertex, including vertices far outside the deficient link. The obstruction involves length-three paths subject to actual availability in the same remainder. No iteration over cap values is needed.

## 1. Setup and conclusion

Use one four-clique-free remainder $H$ of safe rank at most $c$, with bare edges and triangles forbidden. Let $E$ be a bound on possible net order gain at cap $c$. For $H=G-Y$ in a maximum-order first failure take $c=C$, $E=|Y|$ or, at $c=s(H)<C$, $E=M(c)-|H|$ by smaller-cap comparison. Define
$$
 N=N_H(x),\quad L=H[N],\quad O=V(H)-(N\cup\{x\}),\quad
 d=c-\max_{S\ni x}|S|.
$$
Fix $A,D$ and suppose $E\le Ad$, $\Delta(L)\le D$, with $d$ sufficiently large. Write $U=T\cap O$ for the exterior of an inclusion-maximal safe $T$ of deficit below $d/4$, and
$$
 A_U=\{v\in N:U\cup\{v\}\text{ safe}\},\qquad
 F_U=\{vw\in E(L[A_U]): N_H(v)\cap N_H(w)\cap U\ne\varnothing\}.
$$
As in [the conditional calculation](ExteriorTraces.md), $T$ misses $x$, $|A_U|>3d/4$, $T\cap N$ is independent in $F_U$ and $|U|+\alpha(F_U)\le c$. Include all these exterior patterns, retaining their actual tips.

For $p\in O$ let $\mathcal U_p$ consist of these patterns containing $p$, and put $B_p=N_H(p)\cap O$. There exist constants $\gamma,\delta>0$ depending only on $A,D$ such that, except for $O_{A,D}(c+c^2/d)$ vertices $p\in O$, one of the following holds:

* $|\mathcal U_p|\ge\exp(\gamma d)$.
* For **every** $Z\subseteq B_p$ of size at most $\delta d$, some $U\in\mathcal U_p$ has
$$
           |A_U\cap N_H(B_p-Z)|>\delta d.                            \tag{1}
$$

Here $N_H(B)$ denotes the union of open neighbourhoods. In (1), more than $\delta d$ distinct first contacts $v$ occur on paths $x,v,y,p$ with $y\in B_p-Z$. All these $v$ can individually be added to the same $U$ containing $p$. In particular a subset of size at least their number divided by $D+1$ can be added simultaneously by greedy independence. The middle points $y$ need not be in $U$ or distinct.

**Simultaneous selection.** We can moreover take $\Omega_{A,D}(d)$ of those first contacts together with $p$ in an actual maximal selection of deficit below $d/4$. To see this, run the theorem with the smaller pattern cutoff $d/8$ throughout. The proof below still works since $\beta<1/8$ and all counts and availability bounds remain valid. The large-pattern alternative for that cutoff implies the original one. Otherwise take the resulting $T$ and choose an independent set $J$ of the first contacts of size $\lfloor\delta d/(16(D+1))\rfloor$. Keep its entire exterior $U$, remove at most $D|J|$ selected link neighbours of $J$ and insert $J$. This is a completion in $F_U$ and loses at most $d/16$. Extend it to maximality. The pivot and all these first contacts remain, and the paths still avoid $Z$ at their middle points. The extension itself need not avoid $Z$.

There is also a disjoint version. In the bipartite graph between $\bigcup_{U\in\mathcal U_p}A_U$ and $B_p$ use the actual edges of $H$. Its matching number is greater than $\delta d$, since otherwise a minimum vertex cover gives a choice of $Z$ from the $B_p$ shore with at most $\delta d$ remaining neighbours on the other shore. Thus there are more than $\delta d$ internally disjoint length-three paths. **Their exterior witnesses may differ.** The common-pattern and disjoint-path assertions have different quantifiers.

For $H=G-Y$ with $|Y|=O(d)$ and $c=C$, the exceptional fraction including $N\cup\{x\}$ is $O_{A,D}(\log(2C)/d)$ by [Ramsey order](https://arxiv.org/abs/1302.6279), since $|G|\ge M(C)$, $d\le C$ and $|N|\le C$. In particular for $d/\log C\to\infty$, if the global exterior count is subexponential in $d$, the path conclusion applies to a proportion tending to one. No assertion of a small exceptional fraction is made for arbitrarily small $d$.

## 2. Choosing pivots and paying once

Take $\sigma=1/(4(1+D)^4)$ and $\beta=\sigma/8$. As in [PairedSites, Section 3](PairedSites.md#3-simultaneous-construction) use a triangle-free template $Q$ of order $m=\lceil(A+2)d\rceil$, bounded maximum degree $D_Q=D_Q(A,D)$ and independence number at most $\beta d$. Such templates follow by deleting high degrees and triangles from a sparse random graph. Fix a proper colouring using at most $q=D_Q+1$ colours. Take $\delta>0$ small enough that
$$
       (2q+\tbinom q2)\delta\le 1/2,\qquad q(D+1)\delta\le1/8 .
$$
The choice of $\gamma$ will be made below.

Suppose there are $q$ independent pivots $p_i\in O$ violating both alternatives, with
$$
       |N_H(p_i)\cap N|\le\delta d,\qquad
       |N_H(p_i)\cap N_H(p_j)|\le\delta d\quad (i\ne j).
$$
Use one per used colour. Choose one witnessing $Z_i\subseteq B_{p_i}$ for each failure of (1), **common to every pattern through that pivot**. Pay the union $P$ of all pivots, all $Z_i$, all $N_H(p_i)\cap N$ and all pairwise intersections of pivot neighbourhoods. Thus $|P|\le q+d/2$.

Install the sites over $H-P$. Give each site of colour $i$ the fixed row
$$
 R_i=N_H(p_i)-P\subseteq O
$$
and permit additional contacts only in
$$
 W_i=N-N_H(R_i).
$$
These latter rows may be computed on the old link and restricted to surviving vertices for installation. The $R_i$ are disjoint. Within each site the two parts are anticomplete. Original edges internal to either part already had a tip in $H$ (possibly now deleted). Make the additional rows disjoint on template edges. Then every template edge is bare, every original bare edge remaining stays bare and no four-clique occurs. A newly bare edge of $H-P$ can regain support. All restorations below are in $H$.

**Restoration.** Let $S$ be the old part of a safe output and $I$ its selected sites. It follows that $S$ is safe in $H$. For each colour represented in $I$, return $p_i$ to $S$ in $H$. Every old bare neighbour still present would be isolated in $R_i$, have no edge to the additional row and have no supporting site across a template edge. Thus the corresponding bare site contact excludes it. Both ends of a selected link edge at $p_i$ would form a triangle at a selected site. Independence of the pivots excludes conflicts using two of them. Hence
$$
                 S\cup\{p_i:i\text{ represented in }I\}
                  \text{ is safe in }H.                              \tag{2}
$$
This settles every selection using at most one site per colour, in particular the previous exact-maximum exception.

## 3. Completing the simultaneous rows

For each $v\in N$ and site take independent fair bits. At a site of colour $i$ use $v$ only if $v\in W_i$, its bit is one and every adjacent site's bit there is zero. Then restrict to $N-P$. This ensures the required disjointness even if some rows have different permitted domains.

For each pattern $U$ through at least one pivot define $J(U)=\{i:p_i\in U\}$. Put $B(U)=A_U-\bigcap_{i\in J(U)}W_i$. The price choice gives $|B(U)|\le q\delta d$. Remove from $A_U$ this set and its neighbours in $F_U$, losing at most $d/8$ points. Thus more than $d/2$ available centres have their entire **conditional** closed star inside every $W_i$ for $i\in J(U)$. Choose $k=\lfloor\sigma d\rfloor$ of these at mutual distance at least five in $L$ by the radius-four ball bound. Do not delete centres just because they belong to $P$. They are being used to bound a completion in $H$.

For a nonadjacent pair of sites with colours in $J(U)$, at each chosen centre $v$ prescribe just $v$ on its radius-two ball at the first site and just $N_{F_U}(v)$ there at the second. Set competing bits to zero. The prescribed points are permitted. The second list is independent in $L$ by triangle-freeness. Thus the star points still present have bare site contacts, while points in $P$ are already absent. The entire conditional star is excluded whenever the pair is selected and this prescription occurs. Its probability is at least a constant $\rho>0$ depending only on $D,D_Q$. The trials at the $k$ centres use disjoint bits.

For precision, at most $q\exp(\gamma d)$ patterns need testing. A fixed pair misses the target of $\rho k/2$ successes with probability at most $\exp(-\rho k/8)$. Choose $\gamma<\rho\sigma/32$ and union bound over pairs and patterns. This handles independent $I$ of size two through $\rho k/2$. For larger $I$ with all its colours in $J(U)$, greedily keep at least $|I|/(1+D_Q)^2$ sites at distance at least three and pair them, dropping at most one. Their trials are independent at a centre, so the probability of no success there is $\exp(-\Omega(d))$. Across centres the bits are independent. Missing at least half the centres costs at most $2^k\exp(-\Omega(dk))$, enough for all $2^m$ choices and all tested patterns. The remaining $k/2$ successes suffice since $|I|\le\beta d$. Fix a simultaneous outcome.

If an excess remains, $|I|\ge2$ and the old deficit is below $\beta d$. Extend (2) to a maximal $T$ in $H$. Its exterior $U$ contains **all** represented pivots and was tested. The link portion of $S$ is independent in $F_U$ as a subset of the completion in $T$, even if $S$ itself omits some tips. At least $|I|$ mutually nonadjacent available centres can now be added to that independent set because their conditional stars are absent from $S$. This is a rank comparison only, not an assertion that the centres can be added to $T$. Thus
$$
                        |S|+|I|\le |U|+\alpha(F_U)\le c.
$$
The output gains $m-|P|>Ad$ for large $d$, a contradiction.

## 4. The global count

Every degree in $H$ is at most $c$ by neighbourhood safety. For every vertex $u$,
$$
                  \sum_p |N_H(p)\cap N_H(u)|\le c^2 .
$$
Consequently at most $c^2/(\delta d)$ pivots fail the first codegree screen with $x$. After choosing one pivot at most $1+c+c^2/(\delta d)$ candidates are excluded by equality, adjacency or the second codegree screen. If more than
$$
           c^2/(\delta d)+(q-1)(1+c+c^2/(\delta d))
$$
vertices of $O$ violated both alternatives, the construction would apply by greedy choice. This is the only place where the proof needs an abundance of available pivots.

## 5. Localizing the degree assumption

Let $W\subseteq N$ be fixed with induced maximum degree $D$. Put
$$
             A_U^*=\{v\in A_U\cap W:N_{F_U}(v)\subseteq W\}.
$$
Suppose each relevant exterior has at least $\eta d$ vertices in $A_U^*$, for fixed $0<\eta\le1$. Then (1) and the disjoint-path conclusion hold with $A_U\cap W$ replacing $A_U$, with constants depending also on $\eta$. Use random contacts only in $W$. Bound the union of $A_U\cap W\cap N_H(R_i)$ over the represented pivots, remove that union and its neighbours in $L[W]$ from the eligible centres, and take $\delta$ so $q(D+1)\delta<\eta/2$ and $\sigma=\eta/(4(1+D)^4)$. All trials use induced balls in $W$, and every chosen conditional star lies there. The original codegree count is unchanged.

If at least $\eta d$ centres even have their entire conditional closed stars inside $A_U^*$, the same argument gives (1) with $A_U^*$ itself. Remove only the contaminated eligible points and their neighbours. Now the simultaneous selection strengthening also applies, removing just conditional neighbours of $J$ instead of full link neighbours. The extra condition matters because a neighbour of an eligible centre need not itself be eligible.

The open case includes abundant exterior patterns and a dense supply of interfering paths. Mere diameter three does not certify the latter since the pivots have to occur in actual near-maximum selections with the appropriate available first contacts. [Checks](pivot_rows.py) verify the simultaneous restorations, the two kinds of paid support change and the distinction between common-pattern paths and disjoint paths.
