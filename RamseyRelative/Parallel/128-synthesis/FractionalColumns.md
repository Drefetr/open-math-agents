# From failed columns to fractional order and separated traces

Fix **one** maximum-order graph $G$ at the least failing cap $C$, with the mark and bare-edge tie-breaks of [ColumnLoads](ColumnLoads.md). Write $n=L(C)>M(C)$. Safety excludes original bare edges and triangles unless a different host is specified. Define
$$
 \Gamma=\max\{\textstyle\sum_v w_v-n:\ w\ge0,\quad w(S)\le C
                   \text{ for every safe }S\}.
$$
The integer optimum is zero. Replace each vertex by an independent fibre of the indicated order with complete adjacency over edges. This preserves four-clique-freeness. Safe sets project to originally safe sets, since bare edges stay bare when present and a surviving triangle lifts completely. Unit weights attain zero gain. The real optimum can be positive. By finite LP duality $n+\Gamma$ equals $C$ times the minimum fractional cover of vertices by safe sets. In particular $\Gamma=0$ exactly when there is a probability law on maxima giving every vertex marginal $C/n$ (sum the cover inequalities to see equality everywhere).

## 1. A uniform bound, including at full demand

Use the induced matching, disjoint private pools $P_x$ of $r$ blockers per endpoint, and demands of [ColumnLoads, Section 1](ColumnLoads.md#1-setting-and-quantitative-result). There are $m$ columns, row and column sums at most $b=r/1024$, and $2m\le r/32$. Take $r=\Theta(C)$ and $m=\lfloor\kappa n/C\rfloor$ with $\kappa$ sufficiently small after fixing the lower bound on $r/C$. This scale inherits the independence estimate used in [RestorationTable](RestorationTable.md). The finite tests below only need the indicated supply and inequalities.

For any integer $1\le D\le r/8$, **every** allowed demand matrix has a simultaneous packing with core deficits at most $D$ if
$$
                 Dn/2>(C-D)\Gamma+2C(C+1).                    \tag{1}
$$
Each core admits either endpoint separately. The records keep whole blockers and are disjoint globally, with all endpoints vetoed. Replacement cores need not be actual erasure witnesses.

Thus $\Gamma=o(n)$ suffices for $o(C)$ loss even at total demand $\Theta(n)$, with no assumption on how much demand needs replacement. Indeed take the first integer strictly above $2C\Gamma/n+4C(C+1)/n$, using $n=\Theta(C^2/\log C)$. At zero gap this costs $O(\log C)$. Conversely if a fixed linear allowance in the stated range fails, even a fractional assignment with only two possible positive weights gains $\Omega(n)$.

### Proof

Run the enlarged option minimization of [ColumnLoads, Section 2](ColumnLoads.md#2-choosing-actual-witnesses-before-changing-any-column) at deficit $D$. If there are no changed columns, its Section 3 packing proof applies directly. Otherwise for every changed column $j$ no option can avoid $Z$ on its allowed terminals, by (2) there. Set
$$
 N=N[E_j],\qquad T=(Z\cup\bigcup_{x:b_{xj}>0} P_x)-N,\qquad
 X=V(G)-(N\cup T).
$$
Here $E_j$ consists of the two endpoints. We have $|N|\le2(C+1)$ and
$|T|\le mC/3+4mr\le5\kappa n$, by the load bound and $r\le C$.

Every originally safe $R$ avoiding $N$ satisfies
$$
             d(R)=C-|R|>D\quad\text{or}\quad |R\cap T|>r/8.   \tag{2}
$$
Otherwise $R$ admits either endpoint. For each demanded row $x$, the whole-record hitting cost before the endpoint veto is at least $(|P_x-R|-d(R))/2$. Indeed close any hit under blocker partners in the pool. This at most doubles its size and removing it makes $R\cup P_x$ safe, since both sets separately are safe. This argument still works if another row's root, or even $x$, belongs to $R$ before the veto. Restricting outside-pool terminals to $R-Z$ loses at most $|R\cap(Z-P_x)|$ hits. The remainder is at least
$$
 (r-D)/2-|R\cap P_x|/2-|R\cap(Z-P_x)|
 \ \ge\ (r-D)/2-|R\cap T|\ \ge\ r/4 .
$$
Thus $(R,R-Z)$ would be an option avoiding $Z$, proving (2).

Put $p=8D/r$. Give weights zero on $N$, $1-p$ on $T$ and one on $X$. Applying (2) to $R=S-N$ bounds every safe weight by $C-D$. Scaling by $C/(C-D)$ gives
$$
           (C-D)\Gamma\ \ge\ Dn-C|N|-Cp|T|.                  \tag{3}
$$
Choose $\kappa$ so $40\kappa C/r\le1/2$. This contradicts (1). The exact test (3) uses just the pools requested in this column.

## 2. What must prevent integer recovery?

Retain this same failed column. Put $H=G-N$, **recomputing** safety in $H$. Its safe sets remain originally safe, so (2) still applies. Set
$$
 y=\lceil p|T|\rceil,\qquad a=|N|+y+1,\qquad \mu=aC/|X|.
$$
Assume $a\le|X|$ and $\mu\le D/16$. These hold for $D\ge A\log C$ at the linear pool scale for sufficiently small fixed $\kappa$ and sufficiently large fixed $A$, by $|X|\ge n-2(C+1)-5\kappa n$ and $a\le2(C+1)+2+40D\kappa n/r$.

Take inclusion-maximal safe sets $S$ of $H$. On $T$ consider their traces only for $d(S)\le D$, and on $X$ consider all their traces. For each family choose any maximal packing at pairwise symmetric difference **greater than** $D/4$, of sizes $q_T,q_X$ respectively. Then
$$
 \boxed{\quad 1\le q_T e^{-D/32}
                   +q_X(4e\mu/D)^{D/4}.\quad}                 \tag{4}
$$
In particular one side has exponentially many separated traces in $D$. The near-maximum restriction applies only on the paying side $T$.

Indeed delete any $y$-set $Y$ of $T$ and double any $a$-set $B$ of $X$. The resulting order is $n+1$. By maximality and projection to $H$, some maximal safe $S$ of $H$ satisfies
$$
                   |S\cap B|>d(S)+|S\cap Y|.
$$
Extension to maximality is valid because the fibre weights are nonnegative. Either $|S\cap B|>D/2$, or $d(S)\le D$ and $|S\cap Y|<D/2$. By maximality of the trace packings, some representative on $X$ then meets $B$ more than $D/4$ times, or some representative on $T$ meets $Y$ fewer than $3D/4$ times.

Sample $Y,B$ uniformly at their prescribed sizes. Each paying representative has expected hits at least $D$ by (2). The hypergeometric lower tail at three quarters of the mean is at most $e^{-D/32}$. Each recipient representative has expected hits at most $\mu$. A union bound on $\lceil D/4\rceil$ specified hits gives the second factor of (4), since $4e\mu/D<1$. For completeness, the lower tail follows by averaging products of the population values $e^{-t1_{\rm hit}}$ without replacement. Their mean product is at most the corresponding power of their mean (averaging two unequal entries at fixed sum increases the elementary symmetric sum). For mean hit count $h$ the exponential moment is thus at most $\exp(h(e^{-t}-1))$. Use $t=1/4$ and $e^{-t}\le1-t+t^2/2$. Union bounding over representatives proves (4).

There is a further smaller-cap test. If $|N|+y<n-M(C-\lceil D/2\rceil)$ then **the first term alone** is at least one. For every $Y$, smaller-cap comparison in $H-Y$ gives a safe set larger than $C-\lceil D/2\rceil$. Extend it in $H$. Its deficit plus its hits on $Y$ is strictly below $\lceil D/2\rceil$, hence below $D/2$ by integrality. The paying-side argument now needs no copies or assumption on $\mu$.

The obstruction left by these tests is simultaneous. A failed table requires a fractional gain in the range where (3) is positive, and actual traces capable of blocking rounding in (4). Maximum order rules out integer gain but does not currently bound $\Gamma$ by $o(n)$ or exclude that trace diversity. The conclusions concern the restoration table. Even a successful table alone does not settle the Ramsey comparison.

[Finite checks](fractional_columns.py) test the weight, rounding and tail arguments. They do not certify the asymptotic supply or establish existence of a first failure.
