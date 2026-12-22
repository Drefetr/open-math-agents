# Restoring triples at a pure vertex of degree eleven

In a reduced host let $y$ be pure of degree eleven, $F=N(y)$, and $C$ the vertices of positive marked degree. Put $P=F\cap C$ and $p=|P|$. Let $Z$ consist of the vertices in $C\setminus F$ with no bare edge into $F$ and write $z=|Z|$. We assume diameter at most two, maximum degree thirteen, no $K_4$ and no safe fourteen. All markings are inherited from the host.

**If $z=8$, then $p\ge4$.** The zeros use at least 18 marked incidences into $F$ and at least 16 edges in the links of these anchors, counted with multiplicity. Each zero sees at least two anchors. The bounds also apply with inactive lows and mixed highs present. They use no assumption on a witness order, the critical excess or the greedy path.

## A cover forced by simultaneous safety

The set $F$ is independent since every spoke at $y$ is bare. Each zero has a neighbour in $F$ by diameter, necessarily a marked contact at an anchor in $P$. Write $G$ for the ambient graph on $Z$, $D$ for its bare edges and $S_v=Z\cap N(v)$ for $v\in P$. These sets must satisfy all of the following.

* $G$ has no $K_4$ and no independent triple. Three independent zeros would extend $F$ safely.
* $D$ can use only edges in no triangle of $G$. An edge outside $D$ may have its triangle witness outside $Z$.
* The $S_v$ cover $Z$. Each $S_v$ induces no triangle, since its vertices are neighbours of $v$. It contains no edge of $D$.
* For every nontriangle triple in $G$, some edge of the triple lies in $D$ or has both ends in one $S_v$. Otherwise insert the three vertices into $F$. There is no bare edge, no triangle on the three, and no triangle through a position of $F$. Two positions of $F$ cannot lie in a triangle together. This would give a safe fourteen.

The last condition includes triples inducing a path. Looking only at triples inducing a single edge weakens the bounds at $z=8$.

## Quantities supplied by the checker

Put $M_Z=\sum_{v\in P}|S_v|$, $m_u=|N(u)\cap F|$ on $Z$, and $L(v)$ equal to the edge count of the marked link of $v$. The four coordinates of `bounds(z,p)` in [Eleven.py](Eleven.py) bound the following quantities.

| Coordinate | Direction | Quantity |
|---|---|---|
| conflicts | lower | $\lvert D\rvert+\sum_{v\in P} e(G[S_v])$ |
| debit | lower | $\lvert D\rvert+2M_Z$ |
| degree | lower | $2e(G)+M_Z$ |
| single | upper | $\lvert\{u\in Z:m_u=1\}\rvert$ |

The four extrema can use different assignments. The first coordinate charges an edge once for each witnessing anchor in $P$. Each such charge occupies a separate link entry. The last coordinate is an upper bound that can be loose.

| $z$ | $p$ | conflicts | debit | degree | single |
|---|---|---|---|---|---|
| 6 | 3–4 | 6 | 20 | 24 | 4 |
| 6 | 5–11 | 6 | 20 | 24 | 5 |
| 7 | 3 | 12 | 28 | 36 | 2 |
| 7 | 4 | 11 | 28 | 36 | 4 |
| 7 | 5–8 | 11 | 28 | 36 | 5 |
| 7 | 9–11 | 11 | 28 | 36 | 6 |
| 8 | 4–11 | 16 | 36 | 50 | 0 |

At these three orders, smaller $p$ is impossible. The full table includes $z=0$ through 5.

## How the costs combine

Use the [common incidence table](../../inactive_recurrence/round5/README.md). Let $B$ count bare edges inside $C$, $R(v)$ bare neighbours in $C$, $h(v)$ marked degree, $J=\sum_{v\in P} R(v)$ and $M_0=\sum_{v\in P}h(v)$. Exactly $J$ distinct bare edges inside $C$ touch $P$ since $F$ is independent.

In the [eleven restoration calculation](../../inactive_recurrence/round5/High.md), singles have exactly one bare contact in $F$ and are grouped by that anchor. Let $k_z$ be the lower bound on conflicts between zeros and these groups. If the counts of singles at pure and positive anchors are $i$ and $j$, respectively, one can use $k_z=(z-3)_+ k$, where $k=(i-(11-p))_+ + (j-p)_+$. Then

$$
 k_z \le \min\{13z-\mathrm{degree},\ B-J+2M_0-\mathrm{debit}\}.
$$

Indeed $2e(G)+M_Z$ incidences at zeros have already been spent. Each zero-to-group conflict takes a further incidence. For the other bound, at most $B-J-|D|$ bare edges remain available. Every remaining conflict uses a marked contact of the single at an anchor. This contact can witness at most two such conflicts, because common neighbours of the single and that anchor are independent by $K_4$-freeness and $Z$ contains no independent triple. There are at most $M_0-M_Z$ contacts available. At eight zeros this gives $5k\le\min(54,B-J+2M_0-36)$, in particular $k\le10$.

The total conflict budget $B-J+\sum_{v\in P}L(v)$ must cover the first coordinate as well as the earlier zero-to-group and between-group charges. These three use disjoint kinds of user pairs. Replace the old zero-pair payment $\binom z2-\lfloor z^2/3\rfloor$ by the first coordinate. At a saturated positive centre, a bare repair by $y$ at a marked position requires a unique contact with $F$ and that contact must be marked from the centre. Thus the centre is a zero with $m_u=1$. The fourth coordinate caps this reimbursement in the incidence inequality. All these changes depend only on $z,p$ or increase the cost as $k$ increases. They preserve the dominance comparisons at fixed $z,p$ used by [Refine.py](../../inactive_recurrence/round5/Refine.py).

## Exhaustion and a second check

Run the following from the H35 directory, with Python 3.11 or later, standard library only.

```sh
python3 -B Eleven.py
```

Starting at the empty graph, extend by each neighbour mask. Reject a triangle inside the mask or a nonedge among the nonneighbours. These are precisely the new $K_4$ and independent-triple obstructions. The property is hereditary. Deduplication requires an actual adjacency-preserving bijection, tested in degree classes. There are 1, 1, 2, 3, 6, 9, 15, 9, 3 and 0 classes at orders zero through nine.

For each graph and each possible $D$, enumerate all admissible nonempty anchor masks. A demand is a set of masks that can cover one vertex or pay for a triple still requiring a witness. Discard a demand if satisfying a smaller demand already implies it. An empty demand is impossible. For each remaining family of demands, choose one demand, try every mask fulfilling it and recurse after removing all demands fulfilled by that mask. The budget drops by one anchor. Empty masks can fill unused positions. This recurrence computes separately the minimum sum of mask sizes and the minimum sum of induced edge counts at every budget from zero to eleven. The marker 999 exceeds both costs even before minimising. Repeated assignments cannot improve the minima. We require neither simultaneous realisation of these minima nor a graph extension from a covering solution.

To bound the number of zeros with $m_u=1$, a minimum incidence cost $m$ requires at least $\lceil(m-z)/(p-1)\rceil$ repeated vertices when $p>1$. Also, a triple inducing one edge that already lies in a triangle in $G$ forces the endpoints of that edge into a common mask. If a zero has three such distinct forced partners, a single mask cannot suffice. Its partners in that mask would form an independent triple, as they are common neighbours of the zero and the anchor. Take the larger of these two lower bounds on the number of repeated vertices.

At order eight, `audit_eight` independently tests the anchor costs on all three graphs. Every edge already lies in a triangle, so $D$ is empty. Enumerate all possible sets of paid edges containing the forced edges and meeting every nontriangle triple. At least sixteen distinct edges are needed. Every triangle-free mask of a zero graph here has size at most five and at most its size in edges. Thus a hypothetical cover of cost at most seventeen has room for at most one incidence beyond the count of distinct paid edges. Only masks covering at least their size minus one of those edges can occur. Branch on an unpaid edge and try every such mask containing it, subtracting its size from the remaining budget. No branch succeeds. This also forces four anchors and gives the debit 36. The combinatorial transfer and computations are outside Lean.
