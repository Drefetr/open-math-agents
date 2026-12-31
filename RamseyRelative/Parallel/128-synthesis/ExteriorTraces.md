# Where the maximal selections differ

[Joint shadows](JointShadows.md) force exponentially many maximal selections separated inside a link. Can all this variation occur with the same exterior? It can in a general host, even with exponentially many **maximum** sets. Here we prove an order gain against all completions of an exterior at once, including in that example.

Let $H$ be four-clique-free of safe rank at most $c$, with forbidden bare edges and triangles fixed in $H$. Write
$$
 d=c-\max_{S\ni x}|S|,\quad N=N_H(x),\quad L=H[N],\quad
 O=V(H)-(N\cup\{x\}).
$$
All selections are safe unless specified. Use the [same accounting](JointShadows.md) at maximum order with $H=G-Y$, $c=C$, $E=|Y|$, or $c=s(H)<C$, $E=M(c)-|H|$. A gain above $E$ at cap $c$ is impossible. Assume $E\le Ad$ for fixed $A>0$ and $d$ sufficiently large.

**Two conclusions.**

1. For arbitrary links we can order $\exp(\Omega_A(d))$ inclusion-maximal selections so every earlier selection supplies a fixed disjoint blocker list. Against **each** later selection there are $\Omega_A(d)$ vertex-disjoint actual forbidden cliques using these earlier contacts, points exclusive to the later selection, and exterior vertices of the later selection. Exterior vertices can be common tips.
2. Fix any integer $b\ge1$. If removing at most $\kappa_{A,b}d$ vertices from $L$ leaves components each bipartite or of order at most $b$, there are $\exp(\Omega_{A,b}(d))$ maximal selections of deficit below $d/4$ separated **on $O$** by $\Omega_{A,b}(d/\log(2+c/d))$. This includes unrestricted bipartite links. More generally we give a test by the actual conditional rank gains of the components. The two conclusions can use different families. Section 4 sharpens the general obstruction to require large rank gains and many simultaneously activated pairs on the same pieces.

## 1. Routing by the deficit of the later selection

Use the notation of [JointShadows, Sections 1–3](JointShadows.md#1-the-shadow-certificate). Fix the alphabet size $n$ large enough in terms of $A$ to beat $Ad$, and the corresponding fixed template with shadow constant $B$. Put $r=\lfloor d/4\rfloor$ and $\lambda=r/n^2$. At each maximal $T$ of deficit $j_T=c-|T|<d/2$ we have at least $r$ disjoint blockers at $x$. These are selected bare neighbours and selected pairs in $L$.

Build an ordered list greedily. Each time keep a new $T_i$ and fix any $r$ disjoint blockers there, with union $R_i$. Skip a candidate $T$ whenever some earlier $i$ satisfies
$$
                      |R_i-T|\le j_T+\lambda/2.                      \tag{1}
$$
If the list size $K$ satisfies $K\binom n2 e^{-\lambda/4}<1$, colour the contacts as in JointShadows, with at least $\lambda$ blockers per distinct symbol pair on every listed representative. This assignment works for the same blow-up $h=\lfloor\lambda/(2B)\rfloor$. Indeed let $I$ be the projected independent sites of a nonempty site selection, with shadow size $s\ge1$. Its size before projection is at most $\lambda s/2\le r/4$. If the old part $S$ has deficit below $d/2$, extend it to a maximal $T$. Use an earlier representative satisfying (1), or $T$ itself when listed. Of its $\lambda s$ or more covered disjoint blockers, all must lose a real point in passing to $S$. Thus
$$
        \lambda s\le |R_i-S|\le j_T+\lambda/2+|T-S|
                    = c-|S|+\lambda/2 .
$$
This pays for the sites. Larger old deficits suffice immediately. Therefore maximum order forces $K\ge e^{\lambda/4}/\binom n2$.

For $i<j$ put $D=R_i-T_j$. Every forbidden clique in $T_j\cup D$ meets $D$, meets $T_j-T_i$ by safety of $T_i$, and meets $T_j\cap O$ since $N$ is safe and $x$ is absent. Its transversal number for the whole family is at least $|D|-j_{T_j}>\lambda/2$ by the cap. A maximal disjoint family has more than $\lambda/6$ cliques. One may retain at least half this many with their chosen $D$ points from distinct earlier blockers, since a blocker has at most two points.

In particular either $|(T_j-T_i)\cap O|>\lambda/12$ or more than $\lambda/12$ disjoint triangles have a common-to-both exterior tip, an earlier-only link point and a later-only link point. The latter link edges have both $x$ and the exterior tip as supports. This identifies the precise obstruction to reading exterior separation directly from the routing. If a set of at most $\lambda/12$ points hits all such doubly supported triangles, exterior separation is linear for this same family.

## 2. The conditional rank calculation

Fix $Z\subseteq N$, $|Z|\le d/8$. Write $W=O\cup Z$ and let $K_i$ be the components of $L-Z$. Use a fixed bipartition $P_i,Q_i$ on every bipartite component, putting original bare neighbours on the $P_i$ side. For each safe $U\subseteq W$ put
$$
 A_i=\{v\in K_i: U\cup\{v\}\text{ is safe}\},
 \qquad F_i=\{vw\in E(H[A_i]): N_H(v)\cap N_H(w)\cap U\ne\varnothing\}.
$$
View $F_i$ as a graph on $A_i$. A completion avoiding $x$ consists precisely of independent sets in the $F_i$, independently across components. Indeed new forbidden cliques with one component point determine availability, those with two points determine $F_i$, and three component points cannot make a triangle. There are no edges across components, and all link edges have tip $x$. Define
$$
 a_i=\alpha(F_i),\quad
 b_i=\begin{cases}
 |A_i\cap Q_i|&K_i\text{ bipartite},\\
 \alpha(H[A_i])&\text{otherwise},
 \end{cases}
 \quad g_i=a_i-b_i,\qquad j(U)=c-|U|-\sum_i a_i .
$$
All these gaps and $j(U)$ are nonnegative. The $b_i$ choices can be added to $U-Z$ together with $x$. They are independent in the link and contain no bare neighbour of $x$. Consequently
$$
                        \sum_i g_i\ge d+1-|Z|-j(U).                    \tag{2}
$$

There are two ways to make the gap available to a site.

* On a bipartite component choose a maximum matching of $F_i$. The unmatched available points on $P_i$ number exactly $g_i$ by bipartite matching duality. A row may use any subset of $P_i$. If a selected site thereby excludes $k$ of these unmatched points, the completion bound $a_i$ drops by at least $k$. Indeed the matching still excludes one point per matched pair, disjoint from the $k$ exclusions. The row points are isolated in the row and therefore give bare contacts.
* On any nonbipartite component give the entire component to a row. A selected site forbids selecting both ends of every edge there. Thus the bound drops by at least $g_i$. Other components of the row are anticomplete to it.

All edges and availability tests retain the witnesses of $H$. In particular $F_i$ is not computed by taking the intrinsic safe rank of a component.

## 3. One recovery against all completions

Call an exterior pattern $U$ light if
$$
       \sum_{\rm bipartite}g_i+
       \sum_{\rm nonbipartite}\min(g_i,b)\ \ge\ d/4.                  \tag{3}
$$
Here $b$ is a fixed truncation, distinct from $b_i$. Suppose (3) holds for the restrictions to $W$ of all maximal selections of deficit below $d/4$. For components bipartite or of order at most $b$ this follows from (2). In general failure of (3) at such a pattern puts more than $3d/8$ of excess above truncation on nonbipartite components, by (2).

Let $K$ count **distinct restrictions** of those maximal selections to $W$. Choose a fixed power of two $P$ and for $p=2,4,\ldots,P$ put $u_p=\lfloor d/(32p)\rfloor$, with $u_{2P}=0$. The following is a finite alternative, for $u_P\ge1$:
$$
  KP\exp[-d/(32bP)]\ge1
       \quad\text{or}\quad
  \sum_{p=2,4,\ldots,P} M_p(u_p-u_{2p})\le E.                         \tag{4}
$$
Here $M_p(v)$ is the largest order of a triangle-free graph with independence number at most $v$ and a proper $p$-colouring.

For a given $p$, independently assign each point on a $P_i$ shore and each whole nonbipartite component a uniform colour. Each colour gives one row. For fixed $U$ use the matching choices of Section 2 once. Give weight one to each unmatched available $P_i$ point, and weight $\min(g_i,b)$ to each whole nonbipartite component. A colour receives expected weight at least $d/(4p)$, each independent contribution bounded by $b$. Its probability of weight below $d/(8p)$ is at most $\exp[-d/(32bp)]$. This is the multiplicative lower tail after dividing by $b$, obtained by bounding the negative exponential on $[0,1]$ by the chord between its endpoints and multiplying expectations. If the first inequality of (4) fails, choose a common successful assignment at this level.

A maximal $T$ with $T\cap W=U$ and deficit $j_T<u_p$ has at most $j_T-j(U)$ unused completion points in total relative to the $a_i$. For any subset $S\subseteq T$ compatible with this colour's site, the component portions of $S$ still lie in independent sets of the **original $F_i(U)$**, even when $S$ omits points of $U$. They are subsets of the original completion in $T$. The two charges of Section 2 bound their total size by $\sum_i a_i-d/(8p)$. Hence $c-|S|\ge j(U)+d/(8p)$. This proves success at depth $u_p$ by extending any proposed smaller-deficit $S$ to a maximal $T$. This use of a fixed maximal extension avoids any assumption of stability of the conditional ranks after omitting exterior tips.

Install the [anticomplete levels](LayeredRecovery.md) using the displayed independence budgets. All row edges already have tip $x$, adjacent sites have disjoint rows and every site selection pays at most its highest used depth in old deficit. This proves (4). By the [fixed-colour template estimate](RowHomomorphisms.md#2-fractional-rate-and-finite-tests) each fixed $p$ contributes at least $d/256$ for large $d$. Choose $P=P(A)$ so the sum beats $Ad$.

Thus $K\ge\exp(\gamma d)$ for some $\gamma=\gamma(A,b)>0$. If $|Z|\le\kappa d$ for sufficiently small $\kappa\le1/8$, the restrictions to $O$ alone still number at least $\exp(\gamma d/2)$ since each has at most $2^{|Z|}$ lifts.

**Packing on the exterior.** A bound on $|O|$ is needed to convert the last count to a distance. In the first-failure application with $c=C$ we have $|H|\le C(C+1)$ since every neighbourhood is safe and greedy independent sets are safe. A direct ball count therefore gives separation $\Omega_{A,b}(d/\log(2+C))$. The sharper denominator $\log(2+c/d)$ stated above follows by conditioning on a common exterior representative as follows. In a ball with representative $U_0\subseteq O$ of radius $s$ in symmetric difference, classify each $U$ by the omitted subset $U_0-U$ and by its exact $Z$ pattern. Use as the base in Section 2 only $(U\cap U_0)\cup(T\cap Z)$, **dropping all added points**. For the structural case all components are bipartite or small, so (2) still gives (3) since the new $j$ is at most $j_T+s$. With $s\le d/16$ this is sufficient. In the proof of (4) this base allows at most $s$ uncounted exterior points in $S$. The old deficit bound is now $d/(8p)-s$, still at least $u_p$ for $s\le d/(32P)$. A ball therefore costs at most
$$
                      2^{|Z|}\sum_{i=0}^s\binom ci
$$
assignment tests. With $s=\lfloor\delta d/\log(2+c/d)\rfloor$ and sufficiently small $\delta=\delta(A,b)>0$, the log of the sum is at most $\gamma d/4$ by $(ec/s)^s$ for $s>0$. Take $\kappa$ smaller if necessary. A maximal separated family of balls must have exponentially many members by the same union bound in (4). If $s=0$, distinct patterns already have distance at least one. For general components the ball argument requires (3) for the trimmed bases too.

## 4. Large gains must coexist with activated pairs

There is a simultaneous strengthening for arbitrary links. For fixed $A,b$ there exist constants $\kappa,\delta,\gamma,\theta>0$ such that either there are $\exp(\gamma d)$ maximal selections separated on $O$ by more than $\lfloor\delta d/\log(2+c/d)\rfloor$, or **for every** $Z\subseteq N$ of size at most $\kappa d$ there is a single safe base $U\subseteq O\cup Z$, $j(U)<d/3$, with
$$
 \boxed{\quad \sum_{\substack{K_i\ {\rm nonbipartite},\ |K_i|>b\\
                    \tau(F_i)>\theta g_i}}g_i\ \ge d/4 .\quad}       \tag{5}
$$
Here $\tau(F_i)=|A_i|-a_i$ counts unavailable capacity **among individually available points**. In particular these components contain more than $\theta d/8$ disjoint activated pairs (take maximal matchings), each with a tip in this same $U$. Tips can repeat. Their endpoints also have the tip $x$. Every contributing component has a further loss of $g_i$ when all its link edges are enforced. A large activated component with no further loss contributes zero.

**Proof.** Use the fixed triple template of [JointShadows, Section 3](JointShadows.md#3-a-short-construction-for-arbitrary-constant-gain) with alphabet $n$ and shadow constant $B$ such that $|Q|/(1024Bn^2)>A$. Fix $\theta=1/(32n^2)$. Suppose (5) fails for some $Z$ at all bases with $j(U)<d/3$. Use the exterior ball construction of Section 3 for maximal selections of deficit below $d/4$, so each trimmed base has $j(U)<d/3$ when the radius $s\le d/16$. Require $\kappa\le1/8$. By (2) the components outside the sum in (5) supply total $g_i$ greater than $d/4$.

Assign independent uniform symbols as follows. Give one to each $P_i$ point of each bipartite piece, one per whole small nonbipartite piece of order at most $b$, and one per vertex of every remaining piece. Other points receive none. Give sites the corresponding rows as in JointShadows. **Which components receive which assignment rule is independent of $U$.** Use these tokens at one base:

* For a bipartite piece use $g_i$ unmatched points as in Section 2, each of weight one.
* For a small nonbipartite piece use its one symbol with weight $g_i\le b$.
* For any remaining piece with $\tau(F_i)\le\theta g_i$, take a maximal matching in $H[A_i]$. Its cover number is $\tau(F_i)+g_i$, so the matching has at least $g_i/2$ pairs. Give each matched pair weight one and use its two endpoint symbols.

Pad one-symbol tokens with a fresh independent dummy as before. For each fixed base put $G_0$ equal to the total gain outside (5). These tokens use disjoint random variables and have total weight at least $G_0/2$. For each unordered pair of distinct symbols the expected weight is at least $G_0/n^2$. Since $G_0>d/4$, the probability of less than $G_0/(2n^2)$ is at most $\exp(-d/(32bn^2))$ by the same bounded-weight tail. If there are fewer than $\exp(\gamma d)$ separated exterior representatives, the number of tests is at most
$$
 \exp(\gamma d)\,2^{|Z|}\binom n2\sum_{j=0}^s\binom cj .
$$
Choose $\gamma,\kappa,\delta$ sufficiently small in that order for the union bound to work, with $s=\lfloor\delta d/\log(2+c/d)\rfloor\le d/(64n^2)$. This fixes the symbols simultaneously.

For a nonempty projected site selection $I$ with shadow size $z$, the bipartite and small pieces pay all token weight on its shadow. In a large piece used in the last bullet, if $w$ matched edges are covered, at most $|A_i|-w$ points remain usable. Relative to $a_i$ this pays at least $w-\tau(F_i)$. It also pays at least zero by the original completion bound. Summing over all paying pieces, the total subtraction is at most $\theta G_0$. The extra exterior points cost at most $s$. Hence the old deficit pays at least
$$
              \frac{zG_0}{2n^2}-\theta G_0-s\ \ge\ \frac{zd}{16n^2}.
$$
Blow up each template site by $\lfloor d/(16Bn^2)\rfloor$. The shadow bound covers the selected sites. Even the largest possible site selection has order at most $d/32$, so a maximal extension of the old part of any excess is among the selections tested. For large $d$ the gain beats $Ad$, proving (5).

## 5. An exponential family that the recovery defeats

Take $m$ disjoint four-vertex paths in the link of $x$, with $m$ further independent tips per path adjacent just to the two ends of its middle edge. There are no other edges. All edges are marked and the graph is four-clique-free. With $x$ absent each path and its tips supply at most $m+3$ points, attained using all tips, both outer points and one middle point. With $x$ present take all tips and two independent path points per path. Thus $c=m(m+3)$ and $d=m-1$ for $m\ge2$.

Every maximal selection of deficit below $d/2$ uses all tips. If a tip is omitted, maximality requires both middle vertices, losing the entire tip group and hence at least $m-1$ points of rank. There are $2^m$ maxima with one exterior pattern. They include exponentially many with linear link separation, by greedily packing binary words at Hamming distance greater than $m/4$ (a ball has exponentially small relative size by the binomial tail). Thus the earlier link separation is genuinely insufficient on this family. The bipartite test recovers more than any fixed multiple of $d$ at unchanged cap for large $m$. For a deletion experiment start with $d$ additional independent copies on the full neighbourhood and delete them to obtain this remainder. The example lies below Ramsey order.

The unrestricted difficulty is now to rule out exponential exterior variation or the simultaneous rank and activation obstruction (5). Section 1 is unconditional on the link, but its common tips need not force any change outside. [Checks](exterior_traces.py) test both the common-tip obstruction and the simultaneous conditional bounds.
