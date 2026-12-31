# Counting responses across all live excesses

At one minimum we can attack **every** live excess at **every** blocked site and pay at most twice per distinct response, even for dense links. The move is to restore a whole row. A finer partition counts many attacks per site at the same price. This removes the dependence of the attack list on a chosen excess in [CommonCentre](CommonCentre.md).

## 1. The global count

Use the cleaned installation of [ContactOwnership](ContactOwnership.md). The old four-clique-free remainder $R$ has order $n-k$ and safe rank at most $C-a$, $a\ge1$. Safety excludes triangles and bare edges. The triangle-free template $Q$ has $m'=k+p$ sites, $p>0$. Site $i$ starts with $B_i=N_R(y_i)$. The users of each old point induce isolates and a matching in $Q$. Isolates retain the contact and each matching edge assigns it to one endpoint. Write $K_i$ for the retained row and $D_i=B_i-K_i$.

An event $E=(U,J)$ consists of a safe old set and an independent site set with $|U|+|J|=C+1$. It is live exactly when at each $i\in J$, $U\cap K_i$ spans no edge and contains no isolated vertex of $R[K_i]$. This is the [exact test](ExactSwitches.md). Work throughout with events avoiding a fixed payment $Z$ of fewer than $p$ vertices, tested before physical deletion.

Fix an assignment minimizing live count, with live list $\mathcal L$. At $n=L(C)$, maximum order at cap $C$, every assignment satisfies $\tau(\mathcal L)\ge p-|Z|$ for its own list. Otherwise paying also for a transversal leaves order above $n$ with no excess, since intrinsic safety after deletion implies safety before it.

Write $b(E)$ for the number of sites of $J$ where $U$ contains an original blocker, a bare neighbour of the label or both ends of an edge in $B_i$. For each site $i$ independently compare the centre with the assignment giving it **all** of $D_i$ from the current owners. Let $\mathcal N$ be the union of events absent at the centre and born in any of these comparisons. Then
$$
 \boxed{\quad 2|\mathcal N|\ \ge\ \sum_{E\in\mathcal L} b(E).\quad}       \tag{1}
$$
The factor two drops to one when contested points in each starting row are independent. If $Z$ hits every possible event with fewer than $r$ blocked sites, there are at least $r|\mathcal L|/2\ge r(p-|Z|)/2$ distinct responses. One can use the expensive-set payment of [CommonCentre](CommonCentre.md#1-common-centre). No such payment is required for (1).

Each comparison kills every live event blocked at its target. Minimality requires at least as many births as deaths there. The essential step is bounding repeated births even across targets belonging to different, possibly incompatible events.

## 2. Splitting the moves

At each site partition $D_i$ into packets. For each isolated point $x$ of $R[K_i]$, put **all** of $N_R(x)\cap D_i$ in a single packet if nonempty. Take the transitive closure of these groupings, leaving other points singleton, or coarsen arbitrarily. A move transfers just one packet to its target from the centre. No bit occurs in two moves, since it has only one losing endpoint at the centre.

For live $E$ let $c_i(E)$ count packets at $i\in J$ containing the entire missing part of at least one original blocker on $U$. The missing part is nonempty by liveness. Put $c_i(E)=0$ off $J$. With $\mathcal N$ now the union for these moves,
$$
             \sum_{E\in\mathcal L}\sum_i c_i(E)\le 2|\mathcal N|.       \tag{2}
$$
One can merge the two missing ends of every live pair blocker in advance to guarantee $\sum_i c_i(E)\ge b(E)$ simultaneously. Alternatively optimize the sum over partitions at this same centre.

**Proof.** Fix an absent event $F$ and one failing site $v\in J_F$. A move there only adds contacts. Any other move only removes contacts from that row or leaves it unchanged.

* If $U_F\cap K_v$ spans an edge, addition cannot help. A removal must take at least one of its ends. Each end can leave by at most one move.
* Otherwise take a selected isolated point $x$. A removal must take $x$ itself. An addition must meet $N_R(x)\cap D_v$, so at most one packet works in each direction.

Thus each birth occurs at most twice. In the first case two moves require both ends contested. In the second, two require $x$ and a neighbour contested. Either is impossible under contested independence. Summing the minimum comparisons proves (2), including (1) by using whole rows. In fact match each killed incidence to a distinct birth **within its move**. The resulting map across all moves has fibres of size at most two, or one under independence. Births need not coexist after combining moves.

## 3. Fractional version and an order test

Allow arbitrary nonempty packets $P\subseteq D_i$ with nonnegative weights $w_{iP}$. Impose
$$
 \sum_{P\ni z} w_{iP}\le1\quad(z\in D_i),\qquad
 \sum_{P:P\cap N_R(x)\ne\varnothing}w_{iP}\le1
                 \quad(x\text{ isolated in }R[K_i]).
$$
Let $h(i,P)$ count live events killed by completing at least one blocker at $i$ with this packet. The same two cases bound the total birth weight per absent event by two, or one under independence. Consequently
$$
                \sum_{i,P}w_{iP}h(i,P)\le 2|\mathcal N_w|,             \tag{3}
$$
where only positive-weight moves count in the union. This allows overlapping attacks without counting a single repaired isolation repeatedly.

There is a common upper bound independent of the packets. For each absent $F$ list its failing sites. A possible target $i$ must have all these sites in its closed template neighbourhood. If $i$ itself fails, there must be no selected row edge there and every selected isolation must have a missing neighbour outside $U_F$ (a selected neighbour would create a triangle). At every other failing site $v$, the contacts currently owned by $v$ and contested with $i$ must contain every selected isolation and meet every selected row edge. Discard $F$ if no target passes. Count survivors once, with capacity one if **any** failing site has a selected edge with at most one contested end, or a selected isolation with itself uncontested or no contested neighbour in the starting row. Otherwise use capacity two. These bounds follow by fixing that particular failure in the proof above.

If at every assignment having live events some feasible weights give a left side of (3) larger than this total capacity, a live-count minimum must be empty. Paying $Z$ then gives an order gain. Only improvement from a proposed centre requires checking one assignment. The universal comparison still needs an upper bound on these surviving responses in an actual maximum-order graph.

## 4. A linear difference at a true minimum

Take $R$ a bare star with $2t$ leaves, $t\ge2$, plus one old isolate. Put $C=2t+2$, so $s(R)=2t+1$. Two adjacent sites have the centre as label. Add $2t-1$ isolated sites labelled by the old isolate.

If one site owns $j$ leaves, events selecting it can use any subset of the $2t-j$ other leaves, or the old centre alone among the star vertices. Events selecting neither site are constant and selecting both is impossible. With the $2t$ free vertices (old isolate and isolated sites), the variable count for the two sites is
$$
 \binom{2t+j}{C}+\binom{4t-j}{C}.
$$
Discrete convexity gives a minimum at $j=t$. Select one site, its $t$ missing leaves and $t+2$ free vertices. This live event has one blocked site and $t$ singleton attacks there. No retained isolation links two missing contacts. The example tests the gain at a common minimum only. It has no maximum-order claim.

In fact the ratio for the **whole list** is
$$
  \frac{2t\binom{3t-1}{C-1}}{2\binom{3t}{C}}=\frac C3.
$$
Each event using one of the adjacent sites needs at least two missing leaves, so it is counted once by whole-row restoration. Each specified missing leaf occurs in $\binom{3t-1}{C-1}$ such events for that site. Events using neither contribute zero to both counts.

[Checks](response_loads.py) recompute the actual forbidden sets, including double responses through loss at two rivals and through gain versus loss. These double births test local multiplicity without assuming optimality. The symbolic argument is on paper. No cap threshold follows.
