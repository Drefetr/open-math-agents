# 120 supplement II · Forcing the walks into the private labels

Assume [the both-signable case](Wings.md). The following are paper results. They give conditional exclusions of simultaneous blocking. The unrestricted exclusion remains open.

By a shared path for two chosen sides I mean the conclusion of Wings §3(3) on the arm in question, requiring a common positive minority triangle on each odd step and a joint top through each even step. In the agreement case the negative minority triangles are also common. The aim is to get paths on **both** arms for a single choice of full signings. If either wing lacks the obstruction below, such signings exist for both simultaneous choices of sign.

**Private-label test.** In each wing let $r,c$ be its root pair and $P$ its four private labels. For $K\subseteq P$ use the original induced remainder on $D\cup\{r,c\}\cup K$. If no nonempty $K$ passes all the following necessary tests in even one wing, the signings can be chosen to agree on $D$.

1. Each $p\in K$ has degree at least eight there. Its neighbourhood graph must have a component that cannot be made bipartite by deleting at most one edge.
2. At least the following numbers of incidences must run from $K$ to $D$, counting a common neighbour once per incident private label.

| Private labels | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| Incidences | 6 | 11 | 15 | 18 |

3. There must be a nonempty collection of triangles touching $K$ with more triangles than distinct edges incident with $K$ used by the collection. The corresponding triangle versus incident-edge matrix must have independent columns over the reals. The collection must use all labels of $K$ and satisfy the link conditions of §3 on its own edges.

Section 5 gives a second test with stronger incidence bounds **8, 14, 16, 19** when only $D$ is fixed. The two tests may use different subsets.

In particular, simultaneous blocking is impossible if all four private labels in either wing have at most four neighbours each in $D$. Another sufficient condition is that one can successively remove the four labels in one wing, each time finding that every component of the current link of the label being removed is bipartite after at most one edge deletion. Indeed the first removed member of any candidate subset would violate test 1, since deleting vertices preserves the stated link property. There are only fifteen nonempty private subsets per wing. There is no degree hypothesis on the original problem.

**Connection to the walks.** For a closest pair chosen as below, every dispute on an arm and every blocking arc in Wings §3 lies on a walk between private witnesses. At each end, changing the terminal component cannot be repaired even by reassigning **all** private spokes and edges of that wing. A collection passing the tests above must attach to that component by an actual private minority witness. Thus it is not sufficient to find an isolated terminal witness or even a walk with witnesses at both ends.

## 1. Add both root pairs before minimizing

Use the exact remainders $D+\{u,y\}+P_j$ and $D+\{x,l\}+P_k$, in either order. Take a comparison graph $B$ consisting of $G[D]$ and the two root pairs with their actual edges to $D$ and within each pair. Omit **all** edges between the two pairs. No assertion is made about returning roots in this auxiliary graph.

Use signs on all edges for this comparison, with arbitrary signs allowed on edges in no triangle. On $D$ fix host bare edges identically in the two copies and keep them on both actual sides as usual. By [README §2](README.md) the same set of host marks on $D$ is signed in each actual remainder. The formal signs on triangle-free edges create no constraints. They do not change the sides used to test live pairs.

Every signing on $D$ splitting its triangles extends over either root pair alone. At $r$ give its spokes to $T$ one sign and those to its other contacts in $D$ the other sign, since its exterior link runs between those shores. Give $rc$ one sign and all $c$-spokes into $D$ the other. The latter contacts are independent. These choices split every new triangle, including those through $rc$. This works also at $u$ with its isolated bare contact.

Consequently either full remainder signing can be completed on $B$ by freely adding the missing pair. In copy $i$ require extension of this signing to its **own** four private labels with their actual edges, and no contacts from them to the foreign pair. This is equivalent to validity on the actual remainder and the auxiliary foreign pair separately. Minimize disagreements first on $D$, then on the rest of $B$, among these choices. The first minimum is the original minimum of Wings §4 by free completion. This is a choice of signings on the given labels, not a claim about all pairs of signings.

## 2. Private terminals and simultaneous changes

Form the directed graph of Wings §4 on disputes in $B$. On a triangle with two disputes direct the first minority to the other dispute. With three, join the minority to both others in both directions. There are no other arcs. In particular every previous arc inside $D$ remains. A pin for copy $i$ now requires a **private** third vertex and a base disputed on $B$ that is minority in that copy's triangle. Root witnesses are no longer terminal by definition.

Every nonempty forward-closed set of disputes may be switched from the first signs to the second on $B$. Indeed on a triangle with two disputes the only bad switch changes just the first minority. On one with three, closure switches all or none. With at most one dispute either signing suffices. If the new base admitted **any** extension through the first private set, the ordered pair of disagreement counts would strictly decrease. Thus there is no such extension. In particular some switched base must be pinned by a first private label, since otherwise keeping the old private signs would work. Reverse both the order and the arcs for the second wing.

Contract strongly connected components. Every sink component is forward-closed and every source component is backward-closed. Following arcs in the finite acyclic quotient and using paths inside the components now puts each dispute, and each specified arc, on a walk from a second private pin to a first private pin. The walk may extend outside $D$ but its specified arc stays on the original labels. An isolated component has both requirements. If no positive-length walk between such pins exists, there are no arcs, and [Wings §4](Wings.md) already gives shared paths for both arms regardless of isolated disagreements.

For a terminal component switch just that component, in the appropriate direction. Fix the new signs on $B$. Among the constraints given by the triangles meeting the four private labels choose an inclusion-minimal family $\mathcal C$ which cannot be split with those fixed signs. Call its used private labels $K$ and its used edges touching them free edges. Each triangle has either two free edges and a fixed base or three free edges. An old signing of the free edges fails on at least one triangle of this very family. The only possibility is a changed base originally minority with both spokes opposite. Hence some pin of the terminal component occurs **in the family itself**. The pins used to start and end the walk may be chosen this way.

## 3. What one terminal requires

A free edge must occur at least twice, since a single remaining constraint can always be satisfied by choosing its sign last. For a used private vertex $p$, make a link with vertices the used spokes at $p$ and edges exactly the triangles of $\mathcal C$ through $p$. It is triangle-free by clique exclusion, with minimum degree at least two.

No component can be made bipartite by removing at most one edge. Otherwise omit the constraints of that component, solve the rest by minimality and recolour just its spokes by a bipartition. If an edge was set aside, reverse the two colours if needed to split that last triangle against the already assigned base. No other constraint uses the recoloured spokes.

Here is a direct proof that each such component has order at least eight. Through seven vertices a shortest odd cycle has length seven or five. A spanning seven-cycle is chordless and one deletion suffices. A pentagon leaves at most two outside vertices. If they are nonadjacent, each has at most two independent cycle neighbours. Choose a cycle edge outside the short two-edge paths between all such pairs, possible since at most four edges are covered. Alternating on the remaining path gives each outside vertex monochromatic contacts, so extend properly. If the two outside vertices are adjacent, their contact sets are disjoint and each is nonempty by minimum degree. Enlarge them to disjoint independent pairs on the pentagon. With one pair fixed as $02$, a remaining singleton in $1,3,4$ extends within that triple. For two singletons first extend one avoiding the other. The pairs then have the form $02,13$ up to symmetry. Alternating on $0,1,2,3,4$ after deleting $40$ makes the two pairs opposite, as required. This proves the order assertion.

Every $p\in K$ therefore needs at least eight distinct neighbours in the used graph. Write $k=|K|$. At most $k$ incidences go to $c$. The graph on $K\cup\{r\}$ is triangle-free since **all** four private labels and $r$ see $c$ by the row formula of [MixedRows §§2–3](../../JointRepair/MixedRows.md). Replace each private vertex there by two independent twins, keeping one copy of $r$. Mantel's bound on $2k+1$ vertices gives
$$
 4e(K)+2e(K,\{r\})\le k(k+1).
$$
Thus even counting internal private edges twice, at least $7k-k(k+1)/2$ used incidences go to $D$. This gives the table. More precisely one may subtract the actual $2e(K)+e(K,\{r\})$ from $7k$. If a pin base is a link edge on the same arm as the wing, its private witness misses $r$ by clique freedom. The pin count does not assume that different walks use different witnesses.

## 4. A linear test on the private constraints

Let $A$ have one row per triangle of $\mathcal C$ and one column per used free edge, with ordinary zero-one incidence. A nonzero vector in its kernel would split each touched triangle by the signs of its nonzero entries, since those entries sum to zero. The untouched constraints form a proper subfamily. Solve those by minimality and override the nonzero positions, a contradiction. Thus the columns are independent.

Write $b$ for the fixed base sign in each row, taking values $+1,-1$ and using zero on all-free triangles. If $A$ had full row rank we could solve $Az=-b$. Give the nonzero entries of $z$ their signs. Every triangle with any nonzero entry including its base is split by the zero sum. Rows left entirely zero are all-free, and can be completed by the old signing on the zero positions. This is impossible, so there must be strictly more rows than columns.

A sharper test keeps only the switched bases which were minority against the old private spokes. Give each such base an arbitrary strictly positive magnitude with its **new** sign, setting all other base values to zero. Use one magnitude for each base, including all its occurrences. Again $Az=-b$ is impossible. In a completely zero row the old free signs work with the new fixed signs since no omitted base was switched from minority on that row. This test involves the terminal switch itself, in addition to the unsigned count.

## 5. Freeing the root spokes as well

Return to the original disagreement graph on $D$ alone. If there is a dispute on $D$, flip any sink component toward the second signing. With $D$ fixed to this new signing there is no completion through the **entire** first wing by minimality on $D$. Use a source for the second wing. Take a minimal unsatisfiable triangle family as in §2, this time treating all edges meeting the wing as free. The link proof and matrix proof apply unchanged to the used wing vertices. Root pins are possible in this argument. We obtain a second necessary table on the private labels of this family.

| Private labels used | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| Private incidences into $D$ | 8 | 14 | 16 | 19 |

Write $K$ for the new private subset. If $r$ is used, so is $c$. Indeed the link at $r$ without $c$ is bipartite, with the four tips $T$ on one shore and all other neighbours on the other. The latter include any private neighbours of $r$ in this wing, since they are outside the ten's row. The possible bare contact is isolated.

When $c$ is used its link is covered by $K$ and the other root if used, since its contacts in $D$ are independent. Any triangle-free graph with a vertex cover of size at most three is bipartite after at most one edge deletion. If the cover spans at most one edge, delete it. Otherwise it spans a three-vertex path, and each outside vertex sees only one shore of that path by triangle freedom. Thus $c$ needs at least four cover positions. In particular $K$ cannot be empty. With $k=|K|\le2$ neither root is used. At least $8k-k(k-1)$ incidences into $D$ are required, giving the first two entries.

If neither root is used and $k\ge3$, the private vertices induce a triangle-free graph since they see $c$ in the host. Hence the lower bound $8k-2\lfloor k^2/4\rfloor$ suffices. If only $c$ is used then $k=4$, and $7k-2\lfloor k^2/4\rfloor=20$ suffices.

Suppose both roots are used. Let $L=G[K\cup\{r\}]$. This triangle-free graph cannot be spanning complete bipartite with two nonempty parts. Otherwise every contact of $c$ in $D$ sees at most one part by clique freedom at $c$, making the whole used link at $c$ bipartite. Thus $L$ has at most three edges for $k=3$, or five for $k=4$, by the equality case of Mantel. Incidences spent within $L$ at private positions total $2e(L)-d_L(r)$. If $r$ is isolated in $L$, this is at most $2\lfloor k^2/4\rfloor$ by Mantel on $K$. Otherwise it is at most five or nine respectively. After also allowing $k$ spokes to $c$, this leaves at least $7\cdot3-5=16$ or $7\cdot4-9=19$ incidences into $D$.

Consequently the four thresholds can be checked just by sorting the **four** private degrees into $D$. If the sums of the largest one, two, three and four degrees are respectively below $8,14,16,19$ in one wing, there can be no disagreement at a minimum. The two tables should not be imposed on a single minimal family. The first one is attached to a private pin after enlarging the base, while the second allows both roots to be reassigned.

## 6. Scope

If one wing has no qualifying family, any disagreement would lead to such a family by taking a sink or source in §2. Hence the closest signings agree on $D$. Apply [Wings §2](Wings.md) to their common side for each sign. Both arms have simultaneous minority and live-pair paths, with the same witnessing triangles and the same even-step tops in the two restrictions.

The argument does not bound arbitrary private links by the table from above. A private label may have many contacts in $D$, and the terminal components reached from two different arms can coincide. Even distinct terminal components may reuse private labels. The remaining obstruction is a pair of wings supporting the private constraint families above with the required directed connections. There is no unconditional exclusion of that possibility here. No new Lean compilation or fixed-order Ramsey search is used.

## 7. Local checks and the reuse issue

Run from the repository root with assertions enabled.

~~~text
python -B RamseyRelative/Parallel/120-domains/private_ends.py
fixed roots [6, 11, 15, 18] free roots [8, 14, 16, 19]
pentagon link cases 202
two local blocking arcs, one private witness per wing
~~~

[private_ends.py](private_ends.py) checks the two incidence calculations on triangle-free graphs on the private labels and $r$. It also checks every triangle-free extension of a fixed pentagon by two ordered labels, allowing missing labels as isolates, by testing all two-colourings. The paper proofs do not require these computations.

The final check illustrates why distinct terminals cannot be charged solely from the local arc rules. Use triangles $tai,tbj$ with $t$ on the common shore and $a,b$ on opposite arms. Use positive bases $ai,bj,ti,tj$ in copy 1 and $ta,tb,ti,tj$ in copy 2. Then $ta\to ai$ and $tb\to bj$ are blocking arcs. A single private label in copy 2 pins both initial edges, and a single private label in copy 1 pins both final edges. The script lists the root contacts, recomputes all triangles in each local graph and checks splitting and both pins. Signs outside triangles in this example are immaterial. These are local signings only. They are not claimed to minimize disagreement, to supply the nonextendible terminal families, to force failure of shared paths or to satisfy the first-failure hypotheses.
