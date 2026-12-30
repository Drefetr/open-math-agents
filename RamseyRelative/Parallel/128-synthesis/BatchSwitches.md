# Matching batches and blocked rectangles

**Result.** Inserting a matching can repair a strict single-cell plateau. The exact deficit change counts disrupted edges once per certificate and credits vertex-disjoint augmenting paths of unrestricted length. At any deficient batch minimum, even after discarding a demand's own certificate, the other certificates must block an entire rectangle of combined size greater than $C$. This gives a construction by removing demands in reverse order and a separate charge from Ramsey order. I do not prove that a suitable cut always exists.

## 1. The batch ledger

Use [whole-cut rewiring](CutRewiring.md) on one marked cut $A,B$. Keep the two induced graphs unchanged. A cell is a possible crossing edge. Two cells clash if they share an endpoint and their other endpoints are adjacent in their shore. A contact set $F$ is legal exactly when it contains no clash. Internal witnesses are recomputed on the two shores. Use **inclusion-maximal** safe sets, including those below maximum size. For each pair $R=(X,Y)$ with $r_R=|X|+|Y|-C>0$ put
$$
 h_R=\min\{r_R,\nu(F[X,Y])\},\qquad
 \Phi(F)=\sum_R\lambda_R(r_R-h_R),\qquad \lambda_R>0 .
$$
Bipartite matching and cover duality gives the exact safe rank inside the rectangle as $|X|+|Y|-\nu(F[X,Y])$. Thus zero deficit gives same-order strict mark descent.

Choose **one matching** $K$ anywhere across the cut. Delete the union $D$ of the old contacts clashing with some member of $K$, and set $F'=(F-D)\cup K$. This is legal. Choose any certificate matching $M_R$ of size $h_R$ per rectangle, let $L_R=M_R-D$ and $\ell_R=|M_R\cap D|$. A contact threatened from both ends counts just once here. A contact used by different demands may affect each of their deficits.

For a graph $J$ in the rectangle containing $L_R$, let $p_R(J)$ count a maximum family of **vertex-disjoint** augmenting paths relative to $L_R$ in $J$. Define
$$
 a_R(J)=\min\{p_R(J),r_R-|L_R|\}.
$$
Then
$$
 \Phi(F)-\Phi(F')=\sum_R\lambda_R\big(a_R(F'[X,Y])-\ell_R\big).          \tag{1}
$$
Indeed the matching number is $|L_R|+p_R(J)$. Flip disjoint paths for one inequality. For the other, take the symmetric difference with a maximum matching. Its path components with one more new edge supply at least the difference in cardinalities. The truncation limits credit to the actual demand, including the cost of replacing any disrupted certificate edges.

Using just $J=L_R\cup K[X,Y]$ on the right gives a **lower bound** on improvement. That union decomposes into alternating paths and cycles plus shared edges. Only paths with two unmatched ends earn credit. The full calculation permits other surviving contacts as well. The paths in different rectangles need not be disjoint from one another, since they certify the same installed graph.

### Six-vertex control

Take $A=\{0,1\}$, $B=\{2,3,4,5\}$ with triangle 234 inside $B$, no internal edge in $A$, and original crossings 03, 04, 05, 12, 15. This graph is $K_4$-free of cap three. The three demands pair $A$ with 235, 245, 345 in that order, each requiring two edges. The [single-cell weights](CutRewiring.md) are all $1/4$.

Starting from 05, 12 the matching sizes are $(2,2,1)$. Testing all eight cells leaves the weighted deficit unchanged. The batch 03, 15 deletes nothing and augments the last rectangle along $1,5,0,3$ through the old contact 05. Neither inserted edge joins two previously unmatched vertices there. The final four contacts give $(2,2,2)$ and cap three. The graph has six vertices, below first-failure order at this cap.

## 2. Freeze the other certificates

Suppose no matching batch strictly improves $\Phi$. This includes a global minimizer. Choose the $M_S$ simultaneously in the one current $F$. For any deficient $R=(X,Y)$ put
$$
 P_R=\bigcup_{S\ne R}M_S,\qquad
 \Gamma_R=\{xy\in X\times Y:xy\text{ clashes with no member of }P_R\}.
$$
The cells of $\Gamma_R$ need not be jointly legal. Every matching in them is a legal batch protecting all the other certificates.

**Blocked rectangle theorem.** For every such choice,
$$
             \nu(\Gamma_R)=h_R .
$$
The lower bound holds because $M_R$ is present. A larger matching can be inserted all at once without damaging any other certificate, a strict improvement. Equivalently take an augmenting path relative to $M_R$ in $\Gamma_R$ and insert just its forward edges. Even if they displace old path edges, the flipped matching survives. No unchanged matching edge off the path shares a vertex with an insertion. For a gain of several units use vertex-disjoint augmenting paths.

Remove a minimum vertex cover of $\Gamma_R$ from $X,Y$ to get $U,V$. Then
$$
 |U|+|V|=C+(r_R-h_R),\qquad
 \text{every cell of }U\times V\text{ clashes with }P_R.              \tag{2}
$$
Both sides are nonempty since each shore has rank at most $C$. No contact of $F$ lies there. The blocking contacts lie in $U\times(B-V)$ or $(A-U)\times V$. Hence either every row of $U$ has such a blocker or every column of $V$ does. This obstruction uses none of the contacts exclusive to $R$. A plateau under single cells alone does not imply it.

## 3. A sufficient cut test without a starting wiring

For any remaining demand family $\mathcal D$, try to remove a demand $R$ as follows. For each $U\subseteq X,V\subseteq Y$ with $|U|+|V|=C+1$ give a contact $xy$ the weight
$$
 c_{UV}(xy)=
 {\bf1}_{x\in U,\ y\notin V}|N_B(y)\cap V|
 +{\bf1}_{y\in V,\ x\notin U}|N_A(x)\cap U|.
$$
For this test only consider arrangements with **no** contact inside $U\times V$, since such a contact itself would be an unblocked cell in a legal arrangement. For $S\ne R$ let $b_S(U,V)$ be the maximum total weight of an $r_S$-matching in its rectangle avoiding $U\times V$. If no such matching exists, this particular hole is impossible. Otherwise the following is sufficient to exclude it.
$$
               \sum_{S\in\mathcal D-\{R\}} b_S(U,V)<|U||V|.            \tag{3}
$$
If every candidate hole is excluded, remove $R$. The maxima are upper bounds only. Their maximizers need never coexist.

If the family empties, rebuild in reverse order. For a returning demand freeze one actual certificate for each already restored demand. If the available grid has matching number below $r_R$, cover duality as in (2) gives an unavailable rectangle of combined size at least $C+1$, which can be trimmed to equality. Each cell there must be blocked by an actual frozen contact. Counting with multiplicities contradicts (3). Insert a matching of size $r_R$ and proceed. The final graph is common to all demands.

Thus every marked cut of a first failure leaves a nonempty family resistant to this removal procedure. The numerical test overcounts overlaps. In an inclusion-minimal infeasible demand family one gets actual simultaneous blockers for **each** removed demand by satisfying the others and freezing their certificates. These wirings can differ with the removed demand. Section 2 instead works on one common optimum and concerns its deficient demands.

## 4. A Ramsey order charge on the other certificates

Return to the full family and the common batch minimum. Suppose $|A|+|B|=M(C)+1$ at the first failing cap, where $M(t)=R(3,t+1)-1$. For deficient $R=(X,Y)$ let
$$
 D_{-R}=\max(\{r_S-h_S:S\ne R\}\cup\{0\}).
$$
Only the **other** deficits enter here. For any intrinsically safe nonempty $W\subseteq A$ set $t=C+D_{-R}-|W|$. When $t<C$,
$$
 |N_{P_R}(W)|\ \ge\ |B|-M(t)-\epsilon,\qquad
 \epsilon=
 \begin{cases}
 [|Y|-t]_+ & \text{if }X\text{ is the unique maximal extension of }W\text{ on }A,\\
 0 & \text{otherwise}.
 \end{cases}                                                        \tag{4}
$$
The reverse-shore price holds simultaneously.

To prove this remove the neighbours of $W$ in $P_R$ from $B$. Any remaining selection safe with witnesses in the full shore $B$ of size above $t$ combines with $W$ in the graph using only $P_R$. Extend both projections separately to maximal safe selections on their shores. Every pair other than $R$ has rank at most $C+D_{-R}$ with those contacts, by its certificate. Thus **every** extension pair must equal $R$. In particular $X$ must be unique for $W$, and all such oversized selections lie inside $Y$. In the exceptional case delete at most $\epsilon$ more vertices to leave at most $t$ members of $Y$. No oversized selection remains. Intrinsic safety after deletion implies safety in the original shore. Smaller-cap comparison gives (4).

For example take $W=U$ in (2) when $|U|>D_{-R}$. The blockers must now cover the whole grid while the same other certificates reach at least the number of distinct exterior columns in (4), all outside $V$. An explicit upper bound on this reach is
$$
 \sum_{S=(X_S,Y_S)\ne R}\min\{h_S,|X_S\cap U|,|Y_S-V|\}.
$$
It follows by counting possible endpoints of each actual matching. A violation excludes this candidate obstruction. This charge applies to partial wirings, without assuming a successful output.

### Charging only deficits in the same row and column

There is a second charge that works even with large deficits elsewhere. Put $\delta_S=r_S-h_S$. For the hole (2) set $u=|U|$, $v=|V|$, and let $P$ be the union of **all** the chosen certificates. Then
$$
 |N_P(U)|+\sum_{S=(X,Y')}\delta_S \ \ge\ |B|-M(C-u).                 \tag{5}
$$
Indeed take any set safe in the full shore $B$ missing $N_P(U)$, and extend it in that shore to a maximal $Y'$. In the demand $(X,Y')$ at most $|X|-u$ edges of its certificate start outside $U$. Hence at most $\delta_S$ more points of $Y'$ outside $N_P(U)$ need be discarded to leave at most $C-u$ points. If there is no positive demand, no discard is needed. Make these discards for all $Y'$ by taking one union. Every surviving intrinsically safe set has size at most $C-u$ since it extends in the original shore. Apply smaller-cap comparison. The symmetric bound holds on the other side.

The contacts counted by the two neighbourhoods are disjoint because $U\times V$ is empty in $P$. Thus for $\mathcal L_R$ the demands sharing $X$ or $Y$ with $R$, including $R$ once, the first-failure order gives
$$
 |P|+\sum_{S\in\mathcal L_R}\delta_S+\delta_R
 \ge M(C)+1-M(C-u)-M(C-v).                                          \tag{6}
$$
Only distinct installed contacts count on the left. Reusing one contact in many certificates does not pay multiple units of order. By $u+v=C+\delta_R$ and superadditivity of $M$ the right side is at least $\Delta_{\delta_R}(C)+1$. This does not assume monotonicity of Ramsey jumps.

For an input-only exclusion put $g=a+b-C$ and consider $1\le j\le g$. Every deficient $R$ with $\delta_R=j$ needs
$$
 \sum_S r_S+j\ \ge\
 \min_{\substack{u+v=C+j\\1\le u\le |X|,\ 1\le v\le |Y|}}
 \big(M(C)+1-M(C-u)-M(C-v)\big),                                    \tag{7}
$$
using $|P|\le\sum_S h_S$. If every possible deficient demand and deficit fails this necessary inequality, no positive batch minimum exists. Equation (6) is the sharper constraint when there is actual overlap. Equation (7) alone can be weak for a large demand family.

## 5. Scope

A universal descent still needs a marked cut with a successful construction. The remaining obstruction must resist the removal test, and on a common weighted optimum it must pay (1), (2) and the applicable order charges (4)-(6). Many overlapping demands can make the sum in (3) large. The order charge can also be weak when other deficits are large or the exceptional extension consumes the allowance. I do not rule out their coexistence.

[Finite checks](batch_switches.py) verify the plateau and local identities. The order argument and unrestricted construction are paper proofs.
