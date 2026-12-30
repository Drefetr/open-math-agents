# Simultaneous replacements exclude fifteen

**Theorem (finite local verification).** In the setting of [Four demands](FourDemands.md), for every choice of four supported edges,
$$
\boxed{s+2r\ge16.}
$$
Thus disjoint tops require at least sixteen single-contact points. With no single contacts at least eight repeated memberships are necessary. The result is uniform in $C$. It uses no assumption that witnesses of different triangles can be chosen independently.

The [preceding argument](SimultaneousReplacements.md) excludes values below fifteen and gives sixteen in placement B. At fifteen the degree identity leaves A with $g+b+h=3$ or one of the [eleven-edge links L and M](Fourteen.md#3-eleven-edges-close) with $g+b+h=1$. Here $g$ sums the deficits $C-\deg_G(a)$ over the eight ends $K$, $b$ counts exterior contacts outside the four tops and $h$ counts contacts beyond two at each exterior point in their union $U$. Exterior excludes $K$ and the pivot $v$. The matching in list order is $01,23,45,67$.

## 1. What is represented

The executable proof is [fifteen.py](fifteen.py), importing the matching and representative tests of [fourteen.py](fourteen.py). In an actual graph choose one containing list for each exterior point of $U$. A label $(p,i)$ records its exact contacts $p$ in $K$ and that owner $i$. Multiplicities are unrestricted unless the budget specifies the actual exceptional points. Multiple membership is allowed. Choosing one owner only discards information.

An owner must meet the triple test: every independent triple on the other matching edges hits $p$. Otherwise the point completes a transversal. Also $p$ cannot contain the owner's entire matching edge, by safety. For ordinary two-contact labels the program permits even this latter impossibility as an overestimate. A pair of labels with distinct owners is completely joined if the remaining two matching edges have independent representatives outside both contact sets. A nonedge would complete a transversal. These are exactly the tests in the imported functions `own` and `joins`.

Only points seeing at least two ends can be exterior common neighbours of two ends. We use these points also as optional witnesses of forced joins. Ordinary labels have size two and belong to $U$. Larger labels and any relevant point outside $U$ are entered as exceptions. The latter has owner $-1$ and supplies no forced join.

Maintain a set $P$ of possible labels and a family of required subsets. Every required subset must contain at least one realized label. Start with all ordinary possibilities and the stated exceptions. Require each exceptional label. For every matching edge require an ordinary witness with that pair of contacts unless an exception covers the edge. This is valid because each edge is supported in $G-v$ by intrinsic safety and $K$ is triangle-free. The subsets may be satisfied by the same vertex where the graph permits it.

## 2. Replacement and exclusion rules

For each ordered nonedge $ab$ in $K$ test adding $b$ to $N_G(a)-v$. Let $S$ consist of possible labels seeing both ends. Skip the test if any such point could see a common neighbour inside $K$. Otherwise the internal common neighbours, independent with edges to $b$ marked at $v$, cannot interact with the exterior ones. The following are sufficient for the addition.

1. Every label in $S$ is owned by the list containing $b$ as a matching endpoint. This includes $S=\varnothing$. All corresponding points form an independent set and see $b$ by marked edges, by safety of that one top.
2. Some required subset consists entirely of labels seeing $b$ and completely joined to every label in $S$. An actual point $w$ from this subset puts all common exterior neighbours in the common neighbourhood of the edge $bw$. They are independent by four-clique exclusion and their contacts to $b$ are marked.
3. The only possible common label is a single exceptional point, occurring exactly once. Its contact to $b$ is marked either by $v$ when the point is known to be in the link or by another end in its contact set adjacent to $b$.

Write $d_a=C-\deg_G(a)$. Any $2+d_a$ certified additions at source $a$ give a safe $(C+1)$-set if compatible. Edges between targets are marked at $v$. Neither a triangle of targets nor a triangle involving two targets and an end in the neighbourhood is possible in $K$. An exterior point seeing the source and two adjacent targets would need at least three contacts. The verifier explicitly rejects every batch containing this pattern at any exception.

**Reverse implication.** If a further compatible addition would exceed the cap, that addition must fail. Thus at least one label in $S$ outside the target owner is required by rule 1. Also every label seeing $b$ and completely joined to all of $S$ is impossible by rule 2, since its realization alone would suffice. Delete all those labels from $P$. Intersect required subsets with $P$ and repeat. An empty required subset is a contradiction. Every iteration preserves the labels of any actual graph. No inference from the mere possibility of a witness to its existence occurs.

## 3. Exhausting the budgets

**L and M.** One unit permits a deficit at one end, a single exterior incidence outside $U$ (irrelevant to every pair test), or one triple with one admissible owner. The first two cases give nine runs per graph. The last gives 140 for L and 142 for M.

**A.** Recall the [two-pair charge](PlacementA.md). Each of $03,12$ receives its two endpoint deficits plus one per exterior common neighbour in $U$ and two per exterior common neighbour outside $U$. Each receives at least one, and their total is at most three. Thus one pair receives exactly one. The symmetry $(01)(23)(46)(57)$ interchanges them. Choose $03$ as this pair. Its unique exterior common neighbour is a link point of type $035$ owned by list 1 or $036$ owned by list 0. Both endpoints are full. This uses one unit of $h$.

The verifier generates the remaining two units as follows.

* Two one-unit items, allowing repetition. An item is an endpoint deficit, an incidence outside $U$ with no other contact at that point, or an owned triple. Exclude deficits at $0,3$ and further common neighbours of $03$.
* One two-unit item. This is an owned quadruple missing at least one of $0,3$, or a point outside $U$ seeing $12$. Any other outside pair would spend both units without paying for $12$.

If $12$ has no exterior common neighbour, both endpoints must be deficient, since either full neighbourhood could take the other endpoint with $v$ retained. If its only common neighbour is an owned triple with no endpoint deficit, apply the same one-unit link conclusion for $12$. The code conservatively retains quadruples even when the one-unit pair argument could exclude them. These loops cover both coincident labels and distinct exceptional points. Only explicitly established link membership is used.

## 4. Verification and next boundary

Run both scripts in this directory with standard Python 3, with assertions enabled.

| Graph | Budget cases | Cases left |
|---|---:|---:|
| A | 740 | 0 |
| L | 149 | 0 |
| M | 151 | 0 |

This proves the bound. These are counts of local cases tested, including overestimates. They are independent of cap and order.

At sixteen the same verifier also checks all cubic links. Between each two matching edges the cross edges form a partial matching, giving seven choices. Filtering the six choices of partial matching by degree three, triangle freedom and absence of a transversal gives 168 labelled graphs. The script checks equality with the union of relabellings of the following three patterns.

| Edges | Result |
|---|---|
| 01 04 06 15 17 23 24 27 35 36 45 67 | Excluded |
| 01 02 04 13 16 23 25 37 45 47 56 67 | Open |
| 01 02 04 13 16 23 27 35 45 47 56 67 | Open |

In the first pattern neither $05$ nor $07$ has a possible owner. Since $g=b=h=0$, remove $v$ from the full neighbourhood of $0$ and add $5,7$ together. The other two patterns survive these local tests. This does not establish realizability. The ten- and eleven-edge cases at sixteen are also open here.
