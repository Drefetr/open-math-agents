# Simultaneous choices on rotated triangles

[RotatedPins](RotatedPins.md) gave private witnesses for a family of mandatory edges. Here we select whole triangles. In the non-bare alternative we obtain order $C/\log^2 C$ independent choices in the following sense. Any two corners per triangle are safe together with the seed, simultaneously for all triangles. For a fixed centre and leaf in each triangle the pairs are safe together in the original graph and after deleting all their activating pivots. A smaller subfamily works even inside the available exterior. A separate Ramsey comparison forces **both** alternative endpoints of almost every triangle to be blocked on one common near-maximum.

## 1. Selecting the triangles

Use the [conditional surplus](ConditionalSurplus.md) notation. Take a four-clique-free $G$ of safe rank at most $C$ at the least failing cap, of order $n>M(C)$, where $M(k)$ is the largest triangle-free order at independence number at most $k$. Original safety avoids bare edges and triangles. Take a nonempty safe seed $P_0$, $W_0=W(P_0)$ its individually available vertices, $r_0=C-|P_0|$ and $s_0=|W_0|-M(r_0)>0$. Take a safe extension $P$, put $A=P-P_0$, $a=|A|$ and $W=W(P)$. Write $E$ for the set of edges of $G[W]$ with a tip in $A$ but none in $P_0$. Assign each edge to any one such tip. For $i\in A$ write $L_i$ for its assigned edges, on $N_G(i)\cap W$. Each $L_i$ is triangle-free on at most $C$ vertices.

Fix $d\ge2$. Retain edges $uv$ assigned to $i$ on which both ends have degree at least $d+1$ in $L_i$. There are at least
$$
                       |E|-daC
$$
survivors, by charging each removed edge to a low-degree end. Denote their actual number by $N\ge2$. For each survivor fix $d$ other neighbours of $u$ in $L_i$ and $d$ other neighbours of $v$ in $L_i$. Each list supplies exterior tips for the corresponding edge $iu$ or $iv$.

**Selection lemma.** For an integer $m\ge1$ satisfying
$$
           32 C(C+1)(m-1)\le N-1,\qquad 2(C+1)m\le s_0,              \tag{1}
$$
there are $m/2\le t\le m$ triangles $i_j u_j v_j$ with these properties.

* The centres $i_j$ are distinct. The endpoint pairs $u_jv_j$ form an induced matching. No centre sees an endpoint of a different pair.
* Each edge from a centre to its own endpoint has at least $d/2$ listed tips in $W$ outside the selected endpoints, nonadjacent to all endpoints of other pairs.

**Proof.** Sample $m$ distinct survivors uniformly. Given a sampled edge $uv$ owned by $i$, retain a listed tip $z$ if every other sampled edge has both ends outside the closed neighbourhoods of $u,v,i,z$. At most $4(C+1)C$ edges meet that union since every degree is at most $C$ by neighbourhood safety. Each test fails with probability at most $1/8$. Thus some sample loses at most $md/4$ of its $2md$ tests. Discard edges losing more than $d/2$ tests. The others have both promised lists, and even one passing test excludes all forbidden cross contacts. Repeated centres are excluded since both ends of another edge with that centre see it.

## 2. What coexists

Put $B=\bigcup_j\{i_j,u_j,v_j\}$. For every $X\subseteq B$,
$$
 P_0\cup X\text{ is safe in }G
 \quad\Longleftrightarrow\quad
             |X\cap\{i_j,u_j,v_j\}|\le2\quad\text{for all }j.       \tag{2}
$$
Indeed the seed and centres lie in $P$. A forbidden clique using just one endpoint is impossible by availability at $P$. Two adjacent endpoints are partners. Their edge is marked, has no seed tip, and has just its own centre among the chosen centres. Three endpoints cannot form a triangle. This proves the equivalence even when there are edges between centres.

Choose $J$ taking at most one endpoint per pair and set $Q=P_0\cup J$. These choices are independent in $G$ on the endpoint side. As in [the rotation lemma](RotatedPins.md#1-exact-compatibility-of-a-change), $s(Q)\ge s_0-(C+1)|J|\ge s_0/2$. Every centre and every unchosen endpoint is available at $Q$ by (2). Every retained tip $z$ of $iu$ is available as well. It belongs to $W$, misses $v$ by four-clique exclusion, and its edge to $u$ belongs to $L_i$ so has no seed tip. It misses the other chosen endpoints.

Consequently, with $v_j$ designated as the possible activating pivot, the entire set $R=\bigcup_j\{i_j,u_j\}$ has the following joint test for arbitrary $J\subseteq\{v_j\}$.
$$
        Q\cup X\text{ safe in }G\quad\Longleftrightarrow\quad
        \{i_j,u_j\}\not\subseteq X \text{ whenever }v_j\in J
        \qquad (X\subseteq R).                                      \tag{3}
$$
Moreover $P_0\cup R$ is intrinsically safe in $G-J$. An edge losing a tip in $J$ must have both ends adjacent to that tip. Two points of $P$ cannot do so on an edge by availability of the tip at $P$. An edge from the seed to the partner would make a seed tip on the partner-pivot edge, excluded by construction. Cross contacts to other groups are absent. The only remaining possibility is $i_ju_j$, which retains its listed tips. The same assertions hold after swapping endpoint names independently.

Inside $G[W(Q)]$ the edges between centres could have lost support. Choose an independent subset of centres in their triangle-free graph. Then the selected pairs form an induced matching of supported edges **inside the common exterior** $W(P_0\cup\{v_j:1\le j\le t\})$, so their union is intrinsically safe there. This gives at least $\min\{k:M(k)\ge t\}$ pairs. Equation (3) still applies to every subchoice on this fixed exterior.

## 3. A common near-maximum in both directions

Write $n=|G|=M(C)+e$, $e>0$, and assume comparison at every smaller cap. Put $B_d=n-M(C-d)$. Two uses of order have different costs.

**Free choices.** Delete $N_G[B]$ at cost at most $3t(C+1)$. If this is below $B_d$, the remainder has an intrinsic selection $S$ of size $C-d+1$. In $G$ it can accompany all $3^t$ ways to take exactly two corners per triangle by (2) and anticompleteness. Here the seed is omitted. There is no claim that $S$ can accompany the seed. All resulting selections have the same deficit $d-1-2t$.

**Blocked choices.** Delete $B$ and any further veto $Y$ with $3t+|Y|<B_{h+1}$, where $0\le h<t$. The remainder has an intrinsic selection $T$ of size $C-h$. On at least $t-h$ triangles **both** endpoints are individually blocked in $T$. Otherwise one could take one available endpoint per such available group. They are mutually nonadjacent and would exceed the cap. Each block is an original bare neighbour in $T$ or a pair in $T$ completing a triangle with the endpoint. In the latter case the pair has a tip outside $T$ surviving both deletions.

There is a simultaneous assignment on this very $T$. Project every blocking record to any one of its selected points. All but at most $2h$ of the $2t$ endpoints can be matched to projected points with load at most two. Indeed for any set $D$ of endpoints let $g$ count the represented groups and $Z$ their projected neighbours. Removing $Z$ permits one representative per group of $D$ to return together, so $|Z|\ge g-h$. Thus $2|Z|\ge |D|-2h$, giving the assertion by Hall with two copies per point. Only the projected points have this load guarantee. For an independent subset of centres as in Section 2 one may use all three corners per group with load three and deficiency $3h$ by the same proof.

**Distinct points with shared tips.** Add every point of $T$ tipping $u_jv_j$ to the projected neighbours of both endpoints of that pair. Now all but $h$ endpoints can be matched to **distinct** points of $T$. For any $D$, removal of its enlarged neighbourhood allows all of $D$ to return. Indeed conflicts with one endpoint have been hit, and the only conflicts using two endpoints require the very tips just added. Thus the enlarged neighbourhood has size at least $|D|-h$. This argument also gives the following exact tradeoff. For any $D$, the original projections alone must reach at least
$$
 |D|-h-\big|\{j:u_j,v_j\in D,\ N(u_j)\cap N(v_j)\cap T\ne\varnothing\}\big|
$$
points, by omitting one endpoint from each such pair. In particular when no shared tips occur the distinct matches already use individual blocking records. A match via a shared tip alone does not certify individual blockage.

**Conditional version.** Let $Z\subseteq W_0-B$ hit every triangle there having an edge tipped by $P_0$. Then every intrinsic selection in $G[W_0-(B\cup Z)]$ can take back the seed. If
$$
            |W_0|-3t-|Z|> M(r_0-h-1),\qquad 0\le h<t,              \tag{4}
$$
choose an intrinsic selection of size $r_0-h$ there. The same blocked-choice and load statements apply with the seed retained. Additional records are singletons forming a triangle with the endpoint and a seed vertex. No conflict uses the endpoint and two seed points. This gives an affordable reduction if the simultaneous blocks cannot occur, since the remainder then has rank at most $r_0-h-1$. Here $t\le r_0/2$ by (2).

**One exterior for every choice.** There is also a single set on which to test the seed after reserving all the choices. Put $U=W_0-N_G[B]$. If $Z$ hits all triangles of $G[U]$ with an edge tipped by the seed, every intrinsic selection in $G[U-Z]$ can accompany the seed and any two corners per group. Hence
$$
 |Z|\ge |U|-M(r_0-2t)
 \ge s_0+M(r_0)-M(r_0-2t)-3t(C+1).
$$
This remains of order at least $C^2/\log C$ at the scale below. In fact one may enlarge $U$ by replacing $N_G[B]$ by the union of $B$, all vertices of $W_0$ incident to a bare or seed-tipped edge to $B$, and all vertices of $W_0$ in a triangle with two corners. For this enlargement one must **also** hit triangles of the enlarged exterior with an edge tipped by a corner. This accounts for conflicts using one corner and two selected points, just as for the seed.

## 4. Scale and limitation

Under the [large-neighbourhood hypotheses](RotatedPins.md#4-consequence-for-large-neighbourhoods), use the terminal $P$ and assume the dense original bare alternative there does not already apply. Then $|E|=\Omega_\eta(C^3/\log^2 C)$ by [the degree price](ConditionalSurplus.md#3-how-much-expansion-can-the-original-pivots-supply). Since $a\le C$, choose
$$
                  d=\lfloor cC/\log^2 C\rfloor,\qquad
                  m=\lfloor c'C/\log^2 C\rfloor
$$
with sufficiently small positive constants. This leaves $N\ge |E|/2$ and satisfies (1). We obtain $t=\Theta_\eta(C/\log^2 C)$, with $\Omega_\eta(\sqrt{C/\log C})$ groups even in the intrinsic common-exterior version by the [Ramsey bounds used earlier](RankLoss.md#1-the-price-through-a-vertex).

For the free choices take depth $d_{\rm free}=\lceil K C/\sqrt{\log C}\rceil$ with $K$ sufficiently large, since $B_j>M(j)=\Omega(j^2/\log(j+2))$ for growing $j$. Thus the common extensions are within $o(C)$ of the cap. For blocked choices $h=\lfloor t^{2/3}\rfloor$ suffices with $|Y|=O(t)$ by the same bound. These two selections are in different remainders. The common-exterior result handles simultaneous compatibility of the displayed pairs but does not place them all inside a maximum. Neither (4) nor a contradiction from the blocked choices has been forced.

[Checks](triangle_choices.py) exercise simultaneous choices, the distinction between the two exteriors and the projected load test.
