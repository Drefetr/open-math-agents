# Simultaneous recovery by rows from a single neighbourhood

At the exact Ramsey threshold for an opening of size $k$, a family of near-maxima covering the small deficits must have a large **total** cost. For polynomial sublinear $k$ this excludes polynomially many covering sets. There is no condition on independent transversals or on edge densities between the sets.

The key is to take a separate centre for each template site. Use its actual bare edges and triangles to cover every set. Reservations for one set need only be disjoint within that set. Between sets we pay for intersections on adjacent sites, using total incidence to bound this cost even for very overlapping sets.

## 1. Statement

Let $G$ have maximum order $n=L(C)>M(C)$ at a least failure, where $M$ is triangle-free Ramsey order. Delete any $k\le C$ points, giving $H_0$. Put $b=\min\{s:M(s)>k\}$. Safety means avoiding bare edges and triangles of the specified graph. Let $A_1,\ldots,A_q$ be safe in $H_0$, $a_i=C-|A_i|$, and take integer allowances $h_i\ge0$ for which a single $Z\subseteq V(H_0)$ of size at most $b$ has $|A_i\cap Z|\ge h_i$ for every $i$. In particular one may take all $h_i=0$.

Suppose every inclusion-maximal safe $T$ in $H_0$ of deficit $d=C-|T|<b$ satisfies
$$
                     |A_i-T|\le d+h_i\quad\text{for some }i.       \tag{1}
$$
Equivalently, $|A_i\cup T|\le C+h_i$. Then for all sufficiently large $C$ and an absolute $c>0$,
$$
 \boxed{\quad \sum_i a_i+q(k+b\log C)\ \ge\ c C/\log\log C .\quad} \tag{2}
$$
The proof uses [MixedConflicts](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover). With the stronger average-degree independence estimate assumed in [LinkSplitting](LinkSplitting.md#1-a-finite-sampling-rule), the right side improves to $c'C$. This second version is conditional on that external input.

In particular if $C^\delta\le k\le C^{1-\delta}$ for fixed $0<\delta<1/2$ and $a_i\le b$, then $q=\Omega(C/(k\log\log C))$. The threshold in (1) stays at $b$ even when $k=M(b)-1$. For a fixed number of sets the stronger version also applies to sufficiently small constant fractions of $C$ as openings, provided the total deficit is sufficiently small.

## 2. A finite construction

Condition (1) extends to all safe sets of deficit below $b$ by maximal extension. Take any $Z$ of size $p\le b$ with $|Z\cap A_i|\ge h_i$ for all $i$. Put $H=H_0-Z$, $B_i=A_i-Z$. Intrinsic safety in $H$ implies safety in $H_0$, so (1) holds with the $B_i$ and zero allowances there. Take a triangle-free graph $Q$ of independence $b$ and order $m=M(b)$.

A blocker for $x$ on $B_i$ in $H$ is a singleton bare neighbour or the other two vertices of a triangle through $x$, wholly on $B_i$ apart from $x$. Use the following data.

* Choose $p$ distinct independent labels $X$ outside the $B_i$ in $H$, matched to independent sites $y_x$ in $Q$. Choose a blocker on every $B_i$ for each label.
* For each site $v$ choose a centre $u_v$ outside the $B_i$ in $H$ and a blocker at that centre on each $B_i$. Let $R_v$ be the union of its chosen blockers. Require $R_v\cap N_H(X)=\varnothing$ and $R_v\cap R_w=\varnothing$ for adjacent sites.
* For each $i$ separately all $m+p$ chosen blockers on $B_i$ must be pairwise disjoint. Across indices a point can be used repeatedly.

Join every site to its row. Add the edges $xy_x$ and independent new vertices $z_x$ adjacent precisely to $N_H(x)\cup N_Q(y_x)$ as in [MatchedContacts](MatchedContacts.md). The order is
$$
                   n-k-p+m+p=n-k+M(b)>n .
$$

**Why the contacts work.** Each $R_v$ lies in $N_H(u_v)$, so it is triangle-free and every edge inside it already has an old tip. Thus attaching it preserves old bare edges and creates no four-clique. Adjacent rows are disjoint, so template edges stay bare. A bare singleton at $u_v$ has no neighbour in its row. Its contact to $v$ is bare. A pair blocker gives an actual triangle at $v$. These are the [neighbourhood rows](TracePayments.md#1-exact-adaptive-recovery).

The matched contact is bare since rows avoid $X$ and its neighbours. Inside the neighbourhood of $z_x$ the template part is independent and has no edge to the old part, by row avoidance and independence of $X$. Thus only old edges already tipped by $x$ occur there. This preserves all the stated bare edges, creates no four-clique and leaves contacts from $z_x$ to template vertices bare. Each bare $xu$ also gives a bare $z_xu$.

**One simultaneous decoder.** In a safe selection, for each chosen $z_x$ restore $x$ to the old part if absent, otherwise count $y_x$ as an additional site. Restorations preserve safety by the copied bare edges and triangles and independence of $X$. An additional site was absent by bareness of $xy_x$, and none of its neighbours was selected. Thus the decoded old set $T$ is safe in $H$, the counted sites $J$ are independent, and the original size is $|T|+|J|$.

If $|J|>d(T)$ then $d(T)<b$. Choose an index satisfying (1) on the reduced sets. Every actual site forces a missing point of its blocker on this index, still missing after restorations because the rows avoid $X$. Every additional site forces a missing point of its label's blocker since $x\in T$. These omissions are disjoint for the chosen index. This contradicts $|B_i-T|\le d(T)$. The output therefore has cap at most $C$.

## 3. Supplying the data

Write $g=\log C/\log\log C$. For any safe $D$ in $H$ of deficit $a$, the number of vertices outside $D$ without a blocker on it is at most
$$
                        KCa/g .                          \tag{3}
$$
Indeed any independent subset of such vertices can join $D$. Write $N$ for their number. For $a=0$ there are none. For $1\le a\le C^{1/3}$, each neighbourhood in their induced graph is triangle-free of independence at most $a$, hence has size at most $M(a)$. Greedy colouring gives $N\le (M(a)+1)a=O(a^3)=O(Ca/g)$. For $a>C^{1/3}$ and $N<C^{1/2}a$ the claim is immediate. Otherwise $N\ge C^{1/2}a\ge a^{3/2}$ and $\log a=\Theta(\log C)$. Apply the general pair-list bound of MixedConflicts to all induced edges, with cap $a$. Hence $\Omega(gN^2/a)\le CN/2$, proving (3). Under the external independence hypothesis $\alpha\ge c_0 N\log(C+2)/(C+1)$ for maximum degree at most $C$, replace $g$ by $\log C$ throughout the supply argument.

Suppose the left side of (2) is less than $\epsilon Cg/\log C$ for sufficiently small absolute $\epsilon$. Use the given $Z$. By [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex), $n=\Omega(C^2/\log C)$, $b=O(\sqrt{C\log C})$, and $m\le k+b+1$ by deleting a closed neighbourhood in a triangle-free extremizer.

Restrict the candidates for both kinds of centre to vertices of $H$ outside the sets with
$$
                \lambda(x)=\sum_i |N_H(x)\cap B_i|
                              \le K_1 q\log C .
$$
This leaves at least $n/2$ vertices for large $K_1$. Indeed every neighbourhood is safe, so $\sum_x\lambda(x)\le qC^2$, and $qC\le\epsilon C^2/\log C$ by the assumed failure of (2). In particular **any subset of a chosen neighbourhood costs at most $K_1q\log C$ incidences across all sets**, counting overlapped points with full multiplicity.

Choose the $p$ labels first, then the sites in any order. For each $i$ start with $B_i$ and remove the points of all previous blockers for that index. At a site also remove $N_H(X)$ and the rows of earlier adjacent sites. Call the remaining sets $D_i$. At every step
$$
 \sum_i(C-|D_i|)\le \sum_i a_i+qp+2q(m+p)+(p+b)K_1q\log C.        \tag{4}
$$
The last term uses the incidence bound and $\Delta(Q)\le b$. Thus the sum is $O(\epsilon Cg/\log C)$. By (3) the total exceptions are at most $O(\epsilon C^2/\log C)$. Labels must also avoid the closed neighbourhoods of earlier labels, costing at most $b(C+1)=o(n)$.

Taking $\epsilon$ sufficiently small leaves a common eligible centre at every step. Choose one intact blocker per index there. This finishes the construction and proves (2).

## 4. Consequences and scope

For example greedily take maximal sets of deficit below $b$ missing more than their own deficit from each previous one. Until they cover, the next one exists by definition. The process yields at least
$$
                 \Omega\left(\frac{C}{(k+b\log C)\log\log C}\right)
$$
sets. For a pair in order, if the later deficit is $d$ and the earlier one is $a$, the later set omits more than $d$ earlier points. By subtracting sizes, the earlier set omits more than $a$ later points too. Thus the symmetric difference is at least $a+d+2$ and the union has size at least $C+1$.

A common allowance can be much larger in total than $b$. For any fixed $Z$ of size $b$ take $h_i=|A_i\cap Z|$. In particular, below the price (2), one maximal $T$ of deficit $d<b$ simultaneously misses at least $d+1$ points of **each** $A_i$ outside this prescribed $Z$. Indeed $|A_i-T|>d+|A_i\cap Z|$. This statement permits choosing $Z$ after seeing the whole list. It does not assert that $T$ avoids $Z$.

At $k$ comparable to $C$ the reservation cost $2qm$ in (4) can exhaust the sets. The argument does not settle that regime or rule out a large family escaping all the proposed covering sets. [TransversalRows](TransversalRows.md) still applies at the full opening without this reservation bill. The general comparison remains open.

[Checks](neighbourhood_reservations.py) test the construction and the decoded choices on small graphs. This is a paper proof.
