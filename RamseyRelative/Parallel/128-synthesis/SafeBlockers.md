# Keeping the simultaneous blockers inside one safe selection

[CommonBlockers](CommonBlockers.md) left a compatibility gap. We can compress **inside any prescribed selection**, retaining the truncated transversal costs of all references at once. This gives a local copy test using actual internal safety on the entire boundary. A connected family needs an unbounded number of simultaneous references to certify a gain by this test. Its decisive constraints are triangles through the copied label.

## 1. One matching preserves all the costs

Use the notation of CommonBlockers. In a four-clique-free graph $G$ of safe cap $C$ delete $D$ of size $k$ leaving $U$. Write $P=N(D)\cap U$. For originally safe $J\subseteq D$ let
$$
 d_J=C-\max\{|S-J|: S\supseteq J,\ S\text{ originally safe}\}.
$$
Trace each original forbidden clique in $J\cup U$ meeting both sides on $U$, dropping traces already unsafe in $G[U]$. These are singleton and pair constraints. Write $\tau_J(S)$ for their cover number restricted to traces contained in $S\subseteq U$. Safety on $U$ always uses supports in $G[U]$. When testing a subset of $U$ we keep these supports fixed.

**Compression theorem.** For any $S\subseteq U$ and integer $R\ge1$, there is $W\subseteq P\cap S$ of size at most
$$
                 b=(4k+e(G[D]))R
$$
such that simultaneously
$$
                 \tau_J(W)\ge\min\{R,\tau_J(S)\}.                  \tag{1}
$$
In particular all compatibility conditions inherited by subsets of $S$ are retained. No Ramsey hypothesis is needed.

Within $S$ split traces into families $H_i$ using just $i\in D$ on the deleted side, and singleton families $P_{ij}$ using $i,j\in D$. The latter require an edge $ij$. For $J$ take exactly the families with deleted indices contained in $J$.

Greedily pack disjoint members of each $H_i$ until exhausted or $R$ are packed. Put their endpoints $Z_i$ into a common set $Z$. Also include up to $R$ points of each $P_{ij}$, taking all when possible. A reference activating a family reaching the cutoff already has $R$ disjoint traces in $Z$. For all remaining references, active singleton traces are contained in $Z$ and every active pair of $H_i$ meets $Z_i$.

For every non-saturated $H_i$ give each $v\in Z_i$ a left vertex $(i,v)$. On the right use $S-Z$. Join $(i,v)$ to $w$ if $\{v,w\}\in H_i$. Keep the right endpoints of **one maximum matching** together with $Z$ as $W$. The order bound follows from $|Z_i|\le2R$.

To verify (1), start alternating searches at all unmatched right vertices. Traverse unmatched edges to the left and matching edges to the right. Every reached left vertex is matched, and every neighbour of a reached right vertex is reached. Fix any remaining reference and any cover on $W$. Remove all reached right vertices from the cover. Insert $v$ for each reached $(i,v)$ with $i\in J$ if missing. Each newly inserted $v$ was missing on an active edge to its matched right vertex, which had to be in the cover and was removed. These payments are distinct, even if one physical $v$ has several left copies. The new cover handles all active pairs touching reached rights, including every omitted right vertex. Nothing else was lost. This gives a cover on $S$ of at most the original cost, proving the claim.

## 2. A local price that certifies actual recovery

Fix any collection $\mathcal J$ of originally safe references, possibly all of them, with $R\ge\max_{J\in\mathcal J}d_J$. Let $s$ be the intrinsic safe rank of $G[U]$ and $z=C-s$ (one may use any upper bound $s\le C$). For any safe prescription $I\subseteq U$ define
$$
 \rho(I)=\min_{\substack{W\subseteq P,\ |W|\le b\\W\cup I\ {\rm safe\ on}\ U}}
      \max\left(\{z\}\cup\{d_J-\tau_J(W):J\in\mathcal J\}\right).     \tag{2}
$$
Removing the size bound gives the same minimum by (1). For every safe $T$ on $U$ containing $I$,
$$
                          C-|T|\ge\rho(I).
$$
Indeed removing a cover from $T$ allows $J$ back in the original graph. Use (1) inside $T$ to witness all these inequalities with the same $W$.

Give labels in $A\subseteq U$ ordinary extra copies and optionally add edges $Q$ among the extras provided they stay bare. Let $p(I)$ be the independence number in $Q$ over all copies of labels in $I$. For a drop $j\ge0$, it suffices that
$$
                  \rho(I)\ge j+p(I)
            \qquad\text{for every safe }I\subseteq A.              \tag{3}
$$
Project a safe output selection to $T$ and use $I=T\cap A$. No added edge makes a triangle, and the number of selected extras is at most $p(I)$. Thus the cap is at most $C-j$. At maximum order in a least failure this contradicts extremality if the extra count exceeds $k$ for $j=0$, or exceeds $k-[|G|-M(C-j)]$ for $1\le j\le C$. Here $M$ denotes maximum triangle-free order at the indicated independence cap.

## 3. Exactness with every internal check meeting the boundary

Relax safety on $T\subseteq U$ by requiring $|T|\le s$, all mixed tests $|T|-\tau_J(T)\le C-d_J$ for $J\in\mathcal J$, and avoidance of **every** forbidden clique of $G[U]$ touching $P\cup A$. For $I\subseteq A$ all these tests still imply $C-|T|\ge\rho(I)$ whenever $I\subseteq T$. Indeed the compressed $W$ is inside $P$ and $W\cup I$ must be safe.

Take a minimizer $W$ in (2) and put $F=W\cup I$. If $|F|\le C-\rho(I)$ and
$$
         X=U-(P\cup A\cup N_{G[U]}[F])
               \quad\text{has at least } C-\rho(I)-|F|\text{ points},
$$
**every** filling of $F$ to size $C-\rho(I)$ from $X$ passes. The mixed costs only increase, all tests touching $P\cup A$ hold by anticompleteness, and the filling avoids $A$. Extra labels of $A$ already in $W$ can only increase the copy payment. Hence a failure of (3) under this size condition defeats this entire relaxed certificate. This does not imply an actual excess.

At a maximum-order least failure, $|G|=\Omega(C^2/\log(2C))$ and one can take $R=O(\sqrt{kC\log(2C)})$ for all references by [CommonBlockers §2](CommonBlockers.md). For $|A|=o(C/\log(2C))$ and
$$
                (k+e(G[D]))^2 k\log^3(2C)=o(C)
$$
we have $|F|=o(C/\log(2C))$ and $\rho(I)\le\max(z,R)=o(C)$ since $z\le k$ for the intrinsic rank. Degree at most $C$ gives $|X|=|G|-o(|G|)$. This works for independent deletions with $k^3\log^3(2C)=o(C)$ and arbitrary deletions with $k^5\log^3(2C)=o(C)$.

In this range, to rescue a failed (3) by adding a fixed list of internal pairs and triples that are cliques of $G[U]$ **disjoint from $P\cup A$**, the list restricted to $X$ must have no avoiding set of size $C-\rho(I)-|F|$. For $N=|X|$ and $d=N/C$, the list version of [MixedConflicts §1](MixedConflicts.md) therefore forces
$$
        \frac{\#\text{pairs}}{Nd}+\frac{\#\text{triples}}{Nd^2}
                 =\Omega(\log C/\log\log C)
$$
inside that same $X$. This is a price on the extra constraints a proof uses.

## 4. A gain requiring exactly a chromatic number of references

Let $D$ induce any triangle-free graph with at least one edge, of odd order $k\ge5$ and chromatic number $r$. Index its vertices $u_i$ cyclically, independently of its edges. Choose $a>k$. Add the following vertices and only the indicated contacts.

* One label $x$. For every $i$ take a public group $A_i$ of $a$ vertices adjacent just to $u_i,x$.
* Two groups $X_i^0,X_i^1$, each of size $a$, adjacent to $u_i,x$. For each bit join groups of that bit completely at successive cyclic indices. Give each group point in the $X$ groups its own private leaf.
* Put $p=3ka$ disjoint edges outside these groups. Join one endpoint of each to one fixed private leaf, so the graph is connected.

The only triangles use $x$ and a ring edge. The two rings are triangle-free, hence the graph is four-clique-free. The cap before and after deleting $D$ is $C=3ka+p$. Each public group together with $u_i$ contributes at most $a$ by bare edges, each leaf pair and each outside edge at most one. If $x$ occurs, all public groups are absent and the $k$ deleted-side vertices plus $x$ contribute at most $k+1\le ka$. All public points, leaves and unlinked outside endpoints attain $C$.

Original safe references in $D$ are exactly independent sets. For each such $J$, $d_J=a|J|$. With $x$ absent one loses $a$ exterior places per prescribed index, attained by taking the corresponding $u_i$ instead of their public groups. With $x$ present the exterior contribution from $x$ and unprescribed indices is at most $1+k-|J|$. This fits $a(k-|J|)$ since $J$ misses at least one index. The retained traces are all singletons in $A_i\cup X_i^0\cup X_i^1$ for $u_i\in J$.

Take $r$ colour classes as references and $A=\{x\}$. A safe $W$ with $x$ misses every public point. On each ring it projects to an independent set of the odd cycle because every selected ring edge would complete a triangle with $x$. Thus the sum of the $r$ cover numbers is at most $(k-1)a$, while the sum of their demands is $ka$. In fact one class loses at least $a$. Round each occupied bit group up to all $a$ points. This preserves safety with $x$, and the cover counts can only increase. All rounded counts and demands are multiples of $a$, so one shortfall is at least $a$. This argument uses the unrestricted form of (2). Conversely omitting one index and alternating bits along the remaining path loses just $a$ in the class of that index. Hence $\rho(\{x\})=a$. Install $h=a$ ordinary copies at $x$. This certifies the original cap and gains $h-k>0$ vertices.

Conversely fewer than $r$ references miss some index, since covering the indices by independent sets gives a colouring. On the represented indices the cycle induces paths. Two-colour these paths and take every point of the corresponding bit group at each represented index. This $W$ is safe with $x$ and meets every selected demand in full. Thus $\rho(\{x\})=0$. Even all internal checks meeting $P\cup\{x\}$ fail to certify the gain, since the outside edges supply at least $C$ vertices anticomplete to $W\cup\{x\}$ for the relaxed filling. The actual gain uses internal triangles through $x$ in combination with the simultaneous demands.

For unbounded $r$, start with a pentagon and iterate the following operation. Keep the old vertices, add independent twins seeing the old neighbours of their originals, and add a point seeing all twins only. No triangle is created. One extra colour suffices by copying the old colours and giving the last point a fresh one. Conversely in any colouring replace each old vertex of the last point's colour by its twin's colour. This gives a proper colouring of the old graph avoiding that colour. Each iteration thus raises the chromatic number by one and preserves odd order.

## 5. A support loss that funds a cap drop as well

Keep the construction with $a>k+1$. Add one vertex $y$ adjacent just to $x$ and all public points. Delete $D^+=D\cup\{y\}$ in the experiment. The old output ground is unchanged. The new triangles are precisely $yxv$ for public $v$, with no four-clique.

The new input cap is $C^+=C+1$. One may add either $x$ or $y$ to the former public maximum. In particular **copying $x$ before opening raises cap**. Selecting both excludes every public point, leaving at most $k+2$ from these two vertices and the indices. Otherwise at most one new place over the group bound is possible. The ground rank is $C$, so the new $z$ is one.

Every safe reference is $J$ or $J\cup\{y\}$ for an independent index set $J$. Its demand is respectively $a|J|$ or $1+a|J|$. Indeed with at most one of $x,y$ the old bound on unprescribed indices applies and one may always use $y$. With both present $k-|J|$ remaining indices and two special points give no improvement because $a(k-|J|)\ge k-|J|+1$. The extra mixed traces from $y$ are discarded since $xv$ is now bare on the ground for every public $v$.

Thus adding $y$ to each colour class raises its demand by one with **exactly the same retained traces**. The new local price at $x$ is $a+1$, and fewer than $r$ references give only one. Condition (3) with $j=1$ installs $a$ extra copies at $x$, gains $a-k-1$ vertices and lowers the cap by exactly one. The public maximum on the ground witnesses equality. The same outside filling defeats smaller reference families at target $C$. This strengthens the separation without claiming the deletion is optimal among other openings.

These controls are below Ramsey order. They prove that compatible internal checks can make arbitrarily many references genuinely necessary in this model. They do not force (3) at a first failure. [Checks](safe_blockers.py) test compression, local prices and the control.
