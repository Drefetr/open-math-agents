# Coupling pivot failures to paid separator deletions

Continue [Arbitrary openings](ArbitraryOpenings.md) with its notation. Use any graph separator $Z$ with $k\ge2$ nonempty anticomplete pieces $V_i$. All pivots and all deletions refer to **one** minimum-marked first failure $G$. There is no bound on cap, number of pivots or number of demands.

**Result.** The separator and repair tests can share a table of compulsory losses. One can prune possible deletion traces by simultaneous pivot shortages, then feed the surviving deletion traces back into every pivot test. Equations (5) and (6) give a contradiction criterion on every interval of the separator. A contact price turns boundary neighbourhoods into legal rows or certifies a paid deletion. The inherited ordinary merge and singleton matching also exclude separators of size at most three. These criteria do not yet prove the dichotomy in general.

## 1. Losses that can be forced while retaining a Hall test

Write $a_i$ for the ambient cap of piece $i$, $r_i(B)$ for its ambient maximum conditional on safe $B\subseteq Z$, $l_i(B)=a_i-r_i(B)$ and $D=C-\sum_i a_i$. In particular $l_i$ is increasing and
$$
\sum_i l_i(B)\ge |B|-D.
$$
Call equality tight. For any marked pivot $p\in Z$ take $H=G-p$, recompute all marks there, and fix an independent boundary row $J\subseteq Z-\{p\}$. A candidate state is a set $B\subseteq Z-(J\cup\{p\})$ safe in $H$ with
$$
|B|+\sum_i r_i^H(B)=C.
$$
It is tight in $G$, with $r_i^H(B)=r_i(B)$ for every $i$. This equality of sizes does not identify the conditional maximizers.

For each piece choose a nonempty menu $\mathcal L_i$ of independent rows in $V_i$ avoiding $N_H(J)$. For each $A\subseteq B$ define
$$
b_i(A)=a_i-\max_{L\in\mathcal L_i}\max\{|T|:T\subseteq V_i-L,\ A\cup T\text{ safe in }H\}.
$$
The outer maximum is intentional. It gives the loss guaranteed by **every** row in this menu. In particular a useful menu consists of all rows attaining the optimal unconditional reduction of [§6](ArbitraryOpenings.md#6-a-direct-transfer-test-at-a-thin-boundary). If a state $B$ can be missed by some tuple of menu rows, then
$$
 l_i(B)\ge b_i(A)\qquad(A\subseteq B,\ \text{all }i).                 \tag{1}
$$
Indeed the surviving local maximum alongside $B$ also works alongside $A$. The strongest such test uses $A=B$. The smaller sets allow one bound to dispose of a whole collection of states.

Discard every state covered by every row in at least one menu. Equivalently discard it when $b_i(B)>l_i(B)$ for some $i$. For a remaining state, join it to each piece with **some** menu row hitting all its actual conditional maximizers in $H$. Given a matching covering the remaining states, use its rows, choose arbitrary menu rows in unused pieces, and add $J$ for a strict repair. The discarded states stay covered.

There is a stronger necessary shortage. Choose an inclusion-minimal family $Q$ of remaining states that no tuple covers. Then for any nonempty collection $I$ of pieces having neighbours in $Q$,
$$
 |N_Q(I)|>|I|.                                                       \tag{2}
$$
Otherwise take a maximum matching between $I$ and $N_Q(I)$. If it covers $I$ it also covers the other side. If not, follow alternating paths from unmatched pieces. Every reached state is matched to a reached piece, and all neighbours of the reached pieces are reached. Either way a nonempty group of pieces covers all states it touches, leaving a proper subfamily solvable by minimality. The two choices glue because the untouched states have no edge to the group. This contradicts the definition of $Q$. Isolated states are allowed and can form a one-state obstruction. Additionally, no active piece can realize all its incident states of $Q$ by one menu row, by the same gluing argument.

The test uses arbitrary menus. A smaller menu can enforce larger losses while leaving fewer matching edges. No row is assembled by combining its coordinatewise optima.

## 2. The same shortage forces losses at other traces

For one menu test let $\mathcal B$ be the surviving states. Failure implies $\mathcal B\ne\varnothing$. Each such state has a fixed loss vector in $G$. For any safe $Y\subseteq Z$ with $\mathcal B\subseteq 2^Y$, define
$$
 c_i(Y;\mathcal B)=\min_{B\in\mathcal B}l_i(B).
$$
Then $l_i(Y)\ge c_i(Y;\mathcal B)$ by monotonicity. In particular one can take $Y$ containing $Z-(J\cup\{p\})$. With an unconditional optimizing menu this gives at least $\eta_i+\lambda_i(J)$ from the earlier pivot test. There is no need to identify the missed state.

A more selective version uses **all** inclusion-minimal insoluble families $Q$ of the menu test. If every such $Q$ contains a state inside $Y$, take the coordinatewise minima over the surviving states inside $Y$ only. One may also restrict to states capable of participating in a family satisfying (2) and its one-piece extension. It is essential not to discard a state merely because it is absent from one particular Hall shortage.

Define $c_i(Y)$ by taking the maximum of the valid lower bounds from all pivot and menu tests, including zero. Propagate each lower bound to safe supersets. Different pivots can supply different coordinates. They bound the same ambient $l_i(Y)$, so no compatibility of their repairs or surviving maximizers is presumed. This is useful even before the whole ambient table is computed.

Here is a stronger way to use the full table. If $Q$ is a minimal obstruction, $A=\bigcap_{B\in Q}B$, and a piece $i$ can guarantee loss $v_i$ at $A$ by a particular menu row, then either that piece is inactive or it misses at least one of its **incident** states. In the latter case one of those states must have $l_i(B)\ge v_i$. For an inactive piece every state has that bound. More strongly, choosing these rows together gives a **single** $B\in Q$ with $l_i(B)\ge v_i$ for every $i$. This follows from failure to cover $Q$. Thus one can reject proposed shortages by simultaneous dominance, even when the ordinary Hall graph alone allows them.

## 3. The joint contradiction criterion

Use $u_i$ from [the paid deletion test](ArbitraryOpenings.md#1-how-much-each-piece-has-to-cost), or any certified smaller positive lower bound. If no piece deletion pays, choose a maximum of each $G-V_i$ and its trace $B_i$. As before,
$$
 e_i=S(G-V_i)-(C-a_i)\ge u_i,\quad l_i(B_i)\ge e_i,\quad
 e_i+\sum_{j\ne i}l_j(B_i)\le |B_i|-D.                          \tag{3}
$$
In particular each $B_i$ must belong to the list $\mathcal T_i$ of safe $Y$ satisfying
$$
 u_i+\sum_{j\ne i} c_j(Y)\le |Y|-D.                             \tag{4}
$$
One may intersect with any independently proved restrictions, including (3) with the actual losses. If all remaining possibilities for $B_i$ lie inside a safe $Y$, raise $c_i(Y)$ to at least $u_i$. One can also discard a proposed tight pivot state $B$ if $\sum_i c_i(B)>|B|-D$. Empty lists, or a matching after justified discards, certify the corresponding contradiction. With a full table, directly using $l_i$ in place of $c_i$ already includes all such componentwise lower bounds.

For every safe anchor $X$ consider the indices $I_X$ for which **all** remaining $B_i$ contain $X$. Put
$$
 w_i=(u_i-c_i(X))_+,\qquad d_X=D+\sum_j c_j(X)-|X|,\qquad n_X=|Z|-|X|.
$$
For $i\in I_X$ with $w_i>0$, the sum of $w_j$ over $j\in I_X$ with $B_j\subseteq B_i$ is at most $|B_i-X|-d_X$. For $j\ne i$ this follows by charging the larger of $c_j(X)$ and $u_j$ for a contained trace, and at least $c_j(X)$ otherwise. At $i$ charge $e_i\ge u_i>c_i(X)$. This uses (3) and does not charge a loss twice.

Whenever $d_X\ge0$, the random-prefix proof of [the weighted separator inequality](ArbitraryOpenings.md#2-a-weighted-separator-theorem), now on $Z-X$, gives
$$
 \boxed{\sum_{i\in I_X:w_i>0}
 \frac{w_i}{(|B_i-X|-d_X)\binom{n_X}{|B_i-X|}}\le1.}           \tag{5}
$$
In particular take $c_i(X)=l_i(X)$ when known, giving $d_X\ge0$ automatically. The nonempty residual traces may coincide. To see the estimate directly, condition on the largest positive-weight prefix of size $r$ and total weight $w$ there. Each proper positive-weight subtrace occurs with probability at most $1/r$. The conditional expectation is at most $w/(r-d_X)+(r-d_X-w)/r\le1$.

For a computable sufficient contradiction replace each denominator in (5) by the largest positive value for $Y\in\mathcal T_i$ in place of $B_i$. If no positive denominator exists for a positive weight, the test already gives a contradiction. In particular with $m_X$ the maximum size of a safe extension beyond $X$,
$$
 \boxed{\sum_{i\in I_X} w_i\le
 \max_{d_X<r\le m_X}(r-d_X)\binom{n_X}r.}                       \tag{6}
$$
An empty maximum is zero. The anchor is arbitrary. The same inclusion argument works for any subset of the indices whose chosen traces contain the anchor. Thus mandatory losses at a shared subtrace can consume the budget for many different deletion witnesses. The bound at the empty anchor alone need not detect this.

## 4. Turning a failed separator price into a repair row

This is a way to generate the Hall edges without enumerating local maximizers. For nonempty $I\subseteq\{1,\ldots,k\}$ let $V_I$ be the union of the pieces, $n_I=|V_I|$, and $Z_I=N_G(V_I)\cap Z$. For any safe boundary selection $B$ take actual selections $T_i\subseteq V_i$ simultaneously safe alongside $B$. Put $T=\bigcup_{i\in I}T_i$ and $d=|T|>0$. Then
$$
 n_I+|(N_G(T)\cap Z)-B|\ge1+\Delta_d.                          \tag{7}
$$
Delete $V_I$ and just the displayed boundary contacts. Every selection in the induced remainder can take $T$ in the original graph. Any forbidden set crossing from $T$ must use remaining boundary neighbours in $B$, where it is already excluded by safety with $B$. So violation pays. One can replace $\Delta_d$ by any certified lower bound on it.

For $0\le d\le\sum_{i\in I}a_i$ write
$$
 h_I(q)=\max\{d:\Delta_d<n_I+q\}.
$$
In particular $l_i(B)\ge a_i-h_{\{i\}}(|Z_{\{i\}}-B|)$. This lower bound can be inserted directly in §2, with no pivot assumption. For a tight trace $B$ it is necessary that **all** the subset inequalities
$$
 \sum_{i\in I}r_i(B)\le h_I(|Z_I-B|)                           \tag{8}
$$
hold. They use one union of boundary contacts, including when several pieces share a neighbour.

Now fix a pivot test from §1. For each piece choose a set $Y_i\subseteq Z$ and use the row
$$
 L_i=N_G(Y_i)\cap V_i
$$
provided it is independent and avoids $N_H(J)$. The row is installed after opening $p$ and may use former contacts of $p$. If a candidate state $B$ escapes all these rows, the escaping maxima can be selected together. They are safe with $B$ in $G$, and none sees its own $Y_i$. Thus for every $I$
$$
 \boxed{\sum_{i\in I} r_i(B)\le
 h_I\left(\left|\bigcup_{i\in I}\big(Z_{\{i\}}-(B\cup Y_i)\big)\right|\right).}       \tag{9}
$$
For a single piece this gives a Hall edge whenever the inequality fails for one legal choice. If the edge is needed in a matching, install that row. Either it hits all conditional maximizers, or an actual avoiding maximizer pays by (7). A matching of these edges suffices. With several pieces (9) can rule out escape even when none of the individual inequalities can do so.

More generally reserve disjoint groups of pieces, each with fixed legal rows. A violation of (9) for a group covers the state or pays. Remove all such states and run the Hall test on unused pieces. Alternatively use menus in the reserved groups and require (9) to fail for every allowed tuple in a group. A menu row chosen to cover another state then still works for this guarantee. These statements require neither common maximizers for different states nor independent choices of incompatible rows.

**A direct contradiction criterion.** For a candidate tight state $B$ and piece $i$ with $r_i(B)>0$, set
$$
 q_i(B)=n_i+|Z_{\{i\}}-B|-1-\Delta_{r_i(B)}.
$$
If negative, the piece pays. Otherwise, if $q_i(B)+1$ boundary labels in $Z_{\{i\}}-B$ together have a legal neighbourhood row in $V_i$, that row covers $B$ or pays. In particular at zero slack any one such label suffices. A failed matching on these certified incidences forces a family of states with fewer available pieces than states. For a piece outside the neighbourhood of that family, **each** state of the family with positive local maximum has legal boundary bundles of size at most $q_i(B)$. This puts a numerical restriction on simultaneous Hall shortages derived from the same deletion prices as (3).

**Arbitrary openings.** For the notation of [the simultaneous test](ArbitraryOpenings.md#4-exact-simultaneous-repair-across-the-same-separator), use fixed legal rows $L_{ip}=N_G(Y_{ip})\cap V_i$. For a selected independent site set $A$ put $Y_i(A)=\bigcup_{p\in A}Y_{ip}$. For every eligible $(A,B)$, any escaping local sizes $x_i$ satisfy $0\le x_i\le r_i^H(B)$ and (9) with $x_i$ and $Y_i(A)$ in place of $r_i(B)$ and $Y_i$. If these inequalities imply $\sum_i x_i\le C-|A|-|B|$ for every pair, the opening works or a deletion pays. If a proposed excess violates a price, its own selected points supply the return. The installed rows are fixed before $A,B$ vary.

## 5. Order consequences using the inherited ordinary merge

Let $a_* =\max_i a_i$, $A_0=\sum_i a_i$, $\sigma_i=M(a_i)-n_i$, $z=|Z|$. Use the [ordinary merge and four-point gain in 111 §2](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs) as inherited paper inputs. For $a_*\ge3$ start with a largest piece rank and successively merge the others in any order. This gives
$$
 z\ge k+(A_0-a_*)+\sum_i\sigma_i+M(C)-M(A_0).                 \tag{10}
$$
Indeed each merge of a rank $a_i$ with a current rank at least $\max(3,a_i)$ supplies $M(a_i)+a_i+1$ more vertices. Only orders are transferred. In particular $M(C)-M(A_0)\ge4D$.

If $D=0$, each boundary vertex incurs a singleton loss somewhere. A maximum matching of size $t$ of these incidences gives $\sum_i\sigma_i\ge t$ by [singleton absorption](ArbitraryOpenings.md#6-a-direct-transfer-test-at-a-thin-boundary). Thus $z\ge k+(A_0-a_*)+t$. This applies to arbitrary graph separators, with no hypothesis that both shores contain unsignable cores.

In particular $z\le3$ is impossible. For $a_*\ge3$, (10) already forces $z\ge3$ and equality would require $D=0$ and $t=0$, impossible at nonempty boundary. If $a_*\le2$, then $n_i\le(5/2)a_i$ by $M(1)=2,M(2)=5$. In the inherited first-failure range $C\ge13$ we have $M(C)\ge8+4(C-3)$, so $z\ge M(C)+1-5C/2>3$. Thus **every such first failure is at least four-vertex-connected**.

At equality $z=k+(A_0-a_*)+1$ with $a_*\ge3$, necessarily $D=0$, $t=1$ and total slack one. All boundary points incur singleton loss in the same unique piece $V_h$. Indeed two distinct neighbours in the matching graph would permit a matching of size two since every boundary vertex has a neighbour and $z>1$. This piece has slack one, and the others have zero slack. For each $p\in Z$, the actual graph on $V_h+p$ has order $M(a_h)$ and cap $a_h$ by singleton absorption and smaller-cap comparison. Every pair $p,q$ in $Z$ must be safe with $l_h(\{p,q\})=1$. Otherwise $V_h+p+q$ still has cap at most $a_h$ by the singleton losses, contradicting its order. Hence some other piece loses on each pair despite losing on neither singleton. These are constraints on one table.

## 6. Forcing an interval by transferring the pivot

The following gives a way to obtain a shared tight anchor rather than postulating it. Work in $H=G-p$ with the actual new bare edges. Fix $U\subseteq W=Z-\{p\}$ and an independent row $I$ in $H$ with the following property for each $q\in U$:

* It contains every bare neighbour of $q$ in $H$.
* It meets every edge of the link of $q$ in $H$.

For one $q$ a bipartite link suffices. Take the isolated link vertices and one shore of every nontrivial component. For several vertices one must find a **common** independent row. All these requirements are unit or binary clauses on row membership, including the prohibitions on adjacent pairs. They thus form a 2-SAT test independent of the number of demands.

Every top of $H$ missed by $I$ contains all of $U$. If $q$ were missing, adding it introduces no bare edge or triangle and exceeds the cap. Consequently every missed trace lies in
$$
 U\subseteq B\subseteq W-(I\cap W).
$$
An unsafe $U$ makes the forcing clauses inconsistent by [Forced shores §1](ForcedShores.md#1-the-forcing-system-and-its-scope). An empty interval after a successful row already repairs $p$. Otherwise put $J=I\cap W$ and use menus of legal rows containing $I\cap V_i$. All the previous shortage and contact tests apply inside this interval. Extra fixed boundary contacts may be added to $J$ if the union with $I$ stays independent.

For example, suppose $J=W-U$ and $I$ forces $U$. Then $U$ itself must be tight with every conditional maximum size retained after opening. In **every** piece, every legal extension of the fixed row must miss some conditional maximum there. Otherwise the row in that piece together with the fixed rows elsewhere repairs $p$. Thus if $Y\subseteq Z_{\{i\}}-U$ has $N_G(Y)\cap V_i$ compatible with the fixed row and $J$, meaning their union is independent in $H$, then
$$
 |Y|\le n_i+|Z_{\{i\}}-U|-1-\Delta_{r_i(U)}
 \quad\text{whenever }r_i(U)>0.                               \tag{11}
$$
A violation pays or repairs by (9). This uses the same prices as the weighted test. When $U=\{q\}$ and $D=0$ the forced equality is $\sum_i l_i(\{q\})=1$. In particular two singleton losses at such a transferable $q$ give immediate descent.

## 7. What can still fail

For a **fixed** $p,J$, a one-state obstruction with full row menus must satisfy all joint contact prices (9). Such an obstruction at one choice of $J$ need not obstruct a different choice. In fact if one minimizes the family of tight states over all boundary rows for a given pivot, a single insoluble state must be the empty trace. Any nonempty state can be hit by taking one boundary representative. At the empty trace one needs $D=0$ and all piece maxima retained in $H$. No piece can admit an independent transversal of its conditional maxima even with $J=\varnothing$.

There is a further restriction on this last possibility. For **every** $q\in Z$ and piece $i$ with $l_i(\{q\})>0$, the link of $q$ restricted to $V_i$ in the original graph must be nonbipartite. Otherwise choose one shore of each nontrivial component and all isolates of that restricted link. This independent row hits every ambient maximum of $V_i$, since each such maximum must conflict with $q$ through a bare edge or triangle. It therefore hits all the retained maxima, impossible. Each $q$ has at least one such piece by (1) of [Arbitrary openings](ArbitraryOpenings.md). Even one boundary vertex without such a link rules out the universal empty-state obstruction at every marked pivot on this boundary.

The remaining alternatives are a persistent empty-state obstruction with these restrictions or multiple states that resist all choices of the boundary row. For each fixed row, a minimal remaining family has (2) when it has active pieces. The interval inequalities and contact prices constrain these alternatives, but I do not prove they are mutually inconsistent. None of the conditions is a construction of a first failure.

**Checks.** [The regression script](coupled_separators.py) uses standard Python with assertions enabled. It tests simultaneous returns and forcing on 252 small graphs, strict expansion on 144 minimal shortages and the prefix bound on 15,098 weight tables. These are checks on the local arguments. The claims for unrestricted sizes are paper proofs.
