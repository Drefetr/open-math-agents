# A saturated nine-label family at zero internal bare edges

In the completed order-67 reduction, assume H=42, all 25 lows active
with minimum internal marked degree eight, all edges meeting the
42 highs bare, induced e=20, B=u=0. We exclude this case for every X
and every critical excess. The only use of completion here beyond
the imported results is diameter two. All labels are ambient.

## Producing the nine labels

Use [Weighted](../../../../active_contacts/round3/Weighted.md) at
B=0 and K=105. Its recursion gives 13 populations through clipped cost
105. The two with cost 104 have no member of the last class, so cannot
be raised to 105. The last class in the remaining eleven, when present,
has exactly one vertex of cost four. Two populations have at least
21 cheap vertices (cost at most two) and are excluded by the
[21-vertex argument](../../../../active_contacts/round3/Upper.md).
All others have a vertex x with exactly one active contact r.

Let L be the exterior neighbours of x, with q members and w total
contacts into A. Among the active positions missed by L, the position
r occurs because x is pure. Every other missed position sees r by
diameter two. Those positions form a safe set with L, being a subset
of the neighbourhood of r on the active side and independent on L,
with no crossing edge. Thus 25−1−w ≤ 13−q, or w ≥ 11+q.

For each population use the printed weight-one rows of Weighted.cpp,
allowing every choice for adjacency to its possible cost-four member.
After this last inequality, only the following two populations and
neighbour counts remain, in order of cost zero through four.

| Population | Neighbours of x |
|---|---|
| 0 1 19 22 0 | 0 0 6 3 0 |
| 0 2 17 23 0 | 0 1 4 4 0 |

In both cases q=9 and w=21. Removing any cost-three label leaves
an independent eight of cost 18. By
[RestoreOne](../../../../inactive_recurrence/closure43/RestoreOne.md),
all 18 contacts have distinct active ends. At least three labels cost
three, so any two labels occur together in one such eight. All 21
contacts therefore have distinct ends.

## Three simultaneous restorations

The four missed positions F consist of r and its three neighbours.
Choose any three cost-three labels and denote their groups of active
contacts by U,V,W. Each group is independent by bareness. On F plus
any i of the groups the largest induced triangle-free subset has
size at most 4+i. Indeed such a subset extends safely by the 9−i
labels whose groups were left out, since all contacts are private
and B=0.

The three leaves of F induce one or two edges. Three violate
K₄-freeness, and zero would make those leaves together with a whole
group a triangle-free six. For each pair of groups, r with all six
members must contain a triangle. Thus r sees an edge between the
groups. Its degree among the four missed positions and these two
groups is at most six, since its neighbourhood there is triangle-free.
Consequently its three group degrees are positive and any two sum
to at most three. If all were one then its three group neighbours
would form a triangle. Hence the degrees are 1,1,2 in some order.

Use U,V for the two single degrees. Their unique neighbours of r
are adjacent. Each sees at least one of the two neighbours of r in
W, and no such neighbour in W sees both by K₄-freeness. In particular
the two singletons must miss different members of this pair in W.

[Zero.py](Zero.py) verifies the contradiction by finite enumeration.
Fix F with r numbered zero and leaf edges 12 and optionally 13.
For one group number first the members adjacent to r. Enumerate
its three masks of neighbours among the leaves, sorting masks
within each adjacency class to r. Test K₄-freeness and the cap five.
For a pair of groups allow every edge between them whose common
neighbours in F are independent. An omitted edge of the preceding
paragraph stays forbidden even if otherwise eligible. This graph
contains all possible true edges, so a triangle-free seven in it
would remain triangle-free in the true graph.

Try every unordered pair of surviving single-degree groups with
repetition and test cap six. For each passing pair try a common
double-degree group, with both orientations of the two omitted
edges. Require both pair tests against this same group. The counts
are as follows.

| Leaf edges | Single-degree groups | Double-degree groups | Passing single pairs | Surviving orientations with third group |
|---:|---:|---:|---:|---:|
| 1 | 45 | 32 | 0 | 0 |
| 2 | 63 | 36 | 17 | 0 |

This contradiction uses no assumption about how many edges of A
belong to a particular witness. It is a finite graph proof outside
Lean, conditional on the stated historical reduction and searches.

From order67_unified_interval, with assertions enabled, run

```sh
g++ -O3 -std=c++17 active_contacts/round3/Weighted.cpp -o /tmp/weighted-zero
/tmp/weighted-zero 0 105 | python3 -B hall/edge110/round4/pure/Zero.py
```
