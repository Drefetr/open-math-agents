# Simultaneous switches at one optimal assignment

[ExactSwitches](ExactSwitches.md) used different private assignments for different excesses. We now get a common centre, with a counting obstruction for **every batch** of transfers from one live excess. One new excess can answer at most two of its individual attacks. There is a direct triangle-count condition reducing this to one, with no supported squares.

## 1. Common centre

Use the cleaned template from [ContactOwnership](ContactOwnership.md). The old graph $R$ has order $n-k$, is four-clique-free and has safe rank at most $C-a$ for $a\ge1$. Safety excludes bare edges and triangles. There are $m'$ sites with surplus $p=m'-k>0$, in a triangle-free template $Q$. Site $i$ starts with $N_R(y_i)$ for its label $y_i$. At each old point its users induce isolates and a matching in $Q$. Isolates keep it. Each matching edge gives an independent binary decision of ownership. Write $\omega$ for an assignment.

An event $(U,J)$ has old safe part $U$, depth $d=C-|U|$, and an independent set $J$ of $d+1$ sites. It is live if $U\cup J$ is safe. As before, for every $i\in J$ its assigned row $K_i$ must meet $U$ in an independent set and each point in that intersection must have a neighbour in $K_i$. This test is exact. Site edges are bare and the old conflicts are preserved.

Make any fixed preliminary payment $Z$ of fewer than $p$ old vertices. Throughout count only events avoiding $Z$, testing them before physical deletion. Minimize the number of live events over all assignments and fix one minimizer $\omega$. Let $\mathcal L$ be its live list. If $n$ is maximum order at cap $C$, then
$$
                    \tau(\mathcal L)\ge p-|Z|,                        \tag{1}
$$
where a transversal may hit either old points or sites. Indeed paying less in total than $p$ leaves order above $n$. An intrinsic excess then survives and was safe before deletion. Conversely a cheaper transversal proves an order gain in any host.

Call a site of $J$ blocked if some original bare neighbour of $y_i$ is in $U$ or an original link edge at $y_i$ lies in $U$. Suppose $Z$ hits all events possible anywhere with fewer than $r$ blocked sites, where $r\ge1$. It suffices to hit the expensive old sets of ExactSwitches with $r=\lceil\epsilon(a+1)\rceil$, since a site without a blocker contributes one unit to potential openness. More generally one may use the following conclusions for each individual live event with its own number of blocked sites.

## 2. Simultaneous attacks and distinct new events

Fix **any** $E=(U,J)\in\mathcal L$. For each blocked site $i$ choose one original blocker however desired. Transfer to $i$ the missing contacts of that blocker. This specifies a nonempty packet $P_i$ of one or two bits, since a retained bare neighbour stays bare and a fully retained pair closes the site. The packets have disjoint bits. No opponent belongs to $J$. In particular changing one packet cannot change any other targeted row.

For a nonempty subset $S$ of the blocked sites flip all its packets together. Let $D(S)$ count previously live events killed and $N(S)$ count previously absent events born at that new assignment, always retaining the preliminary exclusion. Then
$$
 N(S)\ge D(S)\ge
 \left|\bigcup_{i\in S}\{F\in\mathcal L:
   i\in J_F,\ \text{the chosen blocker at }i\text{ lies in }U_F\}\right|.     \tag{2}
$$
The first inequality is global minimality. The second holds because the indicated original blocker is now present in full. In particular every nonempty batch kills $E$. Events are counted once even when many sites kill them.

**Multiplicity theorem.** Let $\mathcal N_i$ be the events born by the individual packet $P_i$. For every subset $S$,
$$
       \left|\bigcup_{i\in S}\mathcal N_i\right|
                   \ge \tfrac12\sum_{i\in S}D(\{i\})\ge |S|/2.       \tag{3}
$$
Thus at least $r/2$ distinct new events are available at distance at most two from this same centre for every live event with $r$ blocked sites. Equivalently one can assign a responding event to every attacked site with capacity two per event, by Hall applied to two copies.

**Proof.** Take a new event $F$ and a particular site $v\in J_F$ failing its exact test at $\omega$. Every packet birthing $F$ must change this row. If $v\in J$, only its own packet can affect it. Otherwise the row can only lose contacts. If a selected row point was isolated, the point itself must be lost. If a selected row edge was present, at least one of its two ends must be lost. There is no third failure mode. The packets remove disjoint points from this row, proving multiplicity at most two. Now sum the first inequality of (2) for singleton batches.

For two-bit packets the [face proof](ExactSwitches.md#2-the-local-face-lemma) still applies. A newly born event at the opposite corner was absent at $\omega$, which is all that proof needs. The comparison may start at an intermediate corner or form a supported square. The entire collection of faces now contains one common assignment. No claim is made that the new events for different individual packets will all survive a batch.

## 3. When every transfer is a single flip

Call a contact contested if there is a bit for it. Suppose at every site the contested points are independent in its original link. Every packet above is then a singleton. Moreover a failing rival site cannot lose either end of a selected edge by two different packets, since at most one end is contested. Thus the factor $1/2$ in (3) becomes **one**. There is an injection from all individual killed-event incidences $(i,F)$, $F$ killed by the single flip at $i$, to distinct newly born events, each live at its indicated neighbour of $\omega$.

There is also a simultaneous disjointness conclusion in this regime. If all events in $\mathcal L$ have a blocker, one can choose switches at $\omega$ disjoint in old contact and both sites. For a switch towards $i$ taking $x$ from $j$, pay in the transversal argument for $x$ and all neighbours of both $i$ and $j$ in $Q$. With $\Delta$ the maximum template degree this gives at least
$$
                     \left\lceil\frac{p-|Z|}{2\Delta+1}\right\rceil.   \tag{4}
$$
Indeed both endpoints are in the union of the two open neighbourhoods. Any next target outside it has neither endpoint as an opponent. Repeat using (1), without changing $\omega$.

## 4. Charging the condition to the original triangles

Choose labels independently and uniformly in a region $V$ of size $N$ as in TemplateCeiling. Write $c_e$ for the number of common neighbours of the ends of $e$ in $V$, for each old edge $e$. Before any cleaning, discard a site if two adjacent points in its row each have a competing template neighbour. The expected proportion discarded is bounded by
$$
 \boxed{\quad
       \frac{\Delta}{N^2}\sum_e c_e^2+
       \frac{\Delta(\Delta-1)C^2}{N^3}\sum_e c_e .\quad}              \tag{5}
$$
For edge $e=xy$ the site label must be one of its $c_e$ tips. A single competitor covering both ends has conditional probability $c_e/N$ per neighbour. Two distinct ordered competitors have probability at most $(C/N)^2$, since old degrees are bounded by $C$. Sum these charges. Apply also the original matching cleaning, for expected additional proportion at most $\binom{\Delta}{2}|R|(C/N)^3$. Recompute on the remaining sites. Deletion cannot create new competition.

For example, suppose $N=\Omega(n)$, $n\ge M(C)$ at Ramsey order, $\sum_e c_e=O(N C^{1+\alpha})$, $\max_e c_e=O(C^\alpha)$, $0\le\alpha<1/2$. Then for $\Delta=O(C^\gamma)$ with
$$
           \gamma<\min(1-2\alpha,(1-\alpha)/2)
$$
both payments are $o(1)$ in proportion by the [Ramsey lower bound](https://arxiv.org/abs/1302.6279). Indeed the two terms are respectively $O(C^{\gamma+2\alpha-1}\log C)$ and $O(C^{2\gamma+\alpha-1}\log^2 C)$. Starting with twice the deletion bill plus two sites leaves positive surplus for large $C$. These are conditions on actual contacts. A bound on a thinned residual graph alone does not justify them.

## 5. A global test from the batch inequality

In the single-flip regime, for a fixed live event $E$ and its chosen attacks, let $R_S$ be the set of rival sites losing contacts in a batch $S$. Classify absent events as candidates if every site failing at the centre belongs to $S\cup R_S$ and the following tests hold at each failing site.

* At a target, the gained point must be outside the event's old part, and every formerly isolated selected contact must see it. No selected row edge can have been present.
* At a rival, all formerly isolated selected contacts must be lost and every selected row edge must meet the lost set.

These are necessary by the exact test. Count each candidate only once. If this upper bound falls below the right side of (2), the centre cannot be optimal. If every assignment with a live event admits such a violation, an order gain follows by minimizing once and paying $Z$. A sufficient way to refute optimality using individual attacks is to have fewer distinct candidate events across them than the sum of their killed counts, by the injection. The candidates need not work together and the test does not assume that they do.

[Checks](common_centre.py) exercise the common minimum, arbitrary subbatches, multiplicity and the two kinds of competition in (5). The general obstruction is a minimum sustaining all these inequalities, or a large transversal for events with too few blocked sites. The comparison remains open.
