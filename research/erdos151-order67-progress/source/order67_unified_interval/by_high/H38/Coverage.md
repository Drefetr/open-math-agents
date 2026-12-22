# Simultaneous exterior bounds

Let C be a subset of the lows of order a from 27 through 29 and Y its
complement in the reduced host. Assume K₄-freeness, maximum degree
13, no safe fourteen and the inherited comparison hypothesis on Y.
For the [Hall prices](Hall38.md) require internal marked minimum degree
eight and comparability also after adding two members of C.
At H = 38 all these comparisons exist. A critical witness needs 27
lows and even the enlarged exterior has at most four. Write B for
the internal bare count, e for twice the internal marked count minus
8a, u for the sum of deficits from degree 13 on C, and c for the
marked cut. Put

    k(y) = |N(y) ∩ C|,    K = Σ k(y) = 5a − e − u − 2B.

## Order 27

For a witness on C, Round 15 (`critical_transfer/round15/README.md` at Round 17)
gives e ≥ 34 even with extra marked edges. The a = 27 row of
[Hall38](Hall38.md) gives 2040 B ≤ 45180 − 1200·34 = 4380, so B ≤ 2.
Hence K ≤ 101 − 2B. The separate [six-label calculation](Six.md)
contradicts this bound both at B = 0 and at B = 1,2. This works
on an individual support irrespective of purity of its exterior.

## Larger supports

Take C = A. In Y retain the bare edges and one colour in a good
colouring to form F. It is triangle-free and every independent set is
ambient-safe. For an independent set T of size t the region in A missed
by T has safe cap 13−t. Here are upper bounds on its order.

| t | Bound | Local inputs |
|---:|---:|---|
| 4 | 24+B | [cap nine](../../pure_neighbourhoods/round3/README.md) by deleting a vertex and a link cover of size at most five |
| 5 | 18+B−[B≥2] | [Nineteen](../../pure_neighbourhoods/five/Nineteen.md) and the last extension in [Caps](../../pure_neighbourhoods/five/Caps.md) |
| 6 | 14+[B≥3]+max(0,B−4) | [two bare](../../active_contacts/round3/TwoBare.md) and [four bare](../../hall/edge110/round4/four_bare/Six.md) |
| 7 | 12+max(0,B−3) | [up to two bare](../../active_contacts/round3/RestoreSeven.md) and [three bare](../../hall/edge110/round4/three_bare/Seven.md) |
| 8 | 9+[B>0]+max(0,B−4) | [Caps](../../pure_neighbourhoods/five/Caps.md) and [four bare](../../hall/edge110/round4/four_bare/Restore.md) |
| 9–12 | 7+B, 4+B, 3+B, 1+B | [Caps](../../pure_neighbourhoods/five/Caps.md) |
| 13 | 0 | any missed vertex would complete fourteen |

Only local base order tests are imported in this table. Remove one
endpoint per surplus bare edge until the bound applies. At t=5,
equality at 18+B would exhibit eighteen bare-free positions, bounding
the entire region by nineteen. Each set costs at least a minus the
tabulated bound, clipped below by zero. These are the weak floors.

For B=0 two raw contact floors improve. A safe six costs at least
a−13. Otherwise all a−14 contacts are private and bare and [Six](Six.md)
excludes the required private triple. A safe seven costs at least a−10.
Indeed at cost at most a−11 the missed set has order 11 or 12. At 12,
a marked private position would enlarge the base, so at least
2(a−12)−(a−11)=a−13 positions are private and bare, giving a private
pair. At 11 all contacts are private. If all are bare, there is a
private triple. Otherwise move one marked private into the base. All
other marked privates have the same label and are adjacent to the moved
position, since otherwise a second move would enlarge the base to
thirteen. They are mutually independent by K₄-freeness. Within each
label the remaining group is independent and there is a pair. These
cases contradict the zero pairs at order twelve and zero triples at
eleven in [RestoreSeven](../../active_contacts/round3/RestoreSeven.md).
Those tests use only the single group. A moved contact is the only
edge between the enlarged base and the labels, and is marked.
No simultaneous degree or total-excess budget from order 25 is used.

## Integer recursion

[Weights.cpp](Weights.cpp) and [Audit.cpp](Audit.cpp) compute the same
lower bound L(n) independently for every n up to 39. It applies to
any n exterior vertices in an actual comparison graph. For support
29 use the entries through 38 only. The procedure adapts the
[weighted recursion](../../active_contacts/round3/Weighted.md).
Use the floors for sizes 4 through 8 only. Discard vertices with
cost at least four, charging four for each. Count classes 0 through
3. The first two total at most 13 since five cost at least six.
The first three total at most 27 since eight cost at least seventeen.
Use this recursion only where both prerequisites hold. The
[Ramsey upper bounds](../../pure_neighbourhoods/five/Weight.md)
for one through eight are 1,3,6,9,14,18,23,28.

A state consists of a population p and a fixed independent prefix of
size s and cost w with no edges to p. Check the prefix floor and stop
at size eight. Among the cheapest R(3,i) positions some i are independent,
so the i most expensive among these cheap positions, together with
the prefix, must attain the floor for size s+i. Also require feasibility
after dropping all threes. At each occupied class j enumerate the
vectors of neighbourhood counts. Their total is at most 13−j by the
degree limit and 13−s by independence with the prefix. Check all
cheapest sublists both alone and with the prefix. Removing this vertex
and its neighbours must leave a feasible population with the prefix
extended by j. Discard rows lacking reverse rows with disjoint
neighbourhoods at each class used, to stability. These are necessary
by triangle-freeness. For every class subset check both directions
of the cut by summing the least possible signed crossing counts,
positive inside, negative outside. The actual sum is zero. The least
possible sum of internal degrees must also satisfy Mantel's bound.
These tests preserve every realised graph by induction. A failure at
a given count of threes excludes larger counts by restriction.

## Marked crossings and joint application

Among the c marked crossing edges join two whenever they lie in a
common triangle. This conflict graph is triangle-free. Three pairwise
intersecting edges of a bipartite cut must share an end, and the other
three ends would form a triangle, giving a four-clique. So one can
ignore at least α(c) crossings simultaneously, where α counts the
Ramsey thresholds above that are at most c. Remove those edges from
the costs, leaving F unchanged. Any triangle straddling T and its
new missed region would need two ignored crossings. Bare edges cannot
be ignored. Thus the weak floors still apply and the degree bounds
only relax. Writing L' for the weak recursion gives

    K ≥ max(L(67−a), L'(67−a)+α(c)).

Every pure high has only bare contacts. For m mixed highs and P pure
highs of degree at least ten we therefore impose

    5a−D−2B ≥ L(38−m),   rich ≥ L(P).

Here rich counts incidences from those P vertices to A. For consecutive
B from zero the two independently regenerated full-exterior bounds are

| a | B | L | L' |
|---:|---|---|---|
| 28 | 0–5 | 104,101,101,98,98,90 | 101,101,101,98,98,90 |
| 29 | 0–6 | 107,101,101,98,98,94,87 | 103,101,101,98,98,94,87 |

Outside these B ranges the recursion contributes zero. K≥α(c)
there is automatic. These are necessary conditions only.

## Transfer of the H39-W count

At publication base 3c85b07 the [39-position calculation](../H39/Weight28.md)
gives a sharper bound on the sum C4 of contacts clipped at four on
each exterior vertex. The part used here needs 28 inside vertices,
a comparable exterior of size 39, diameter two, the indicated bare
count and, at B=0, contact total at most 122. The five- and six-set
conditions come from the local bounds above. In the diameter exception
the exterior neighbourhood of the root is safe regardless of whether
the root is high or low. Thus at a=28 the inactive low can be included.
Here K≤140−26. Write t for the number of exterior costs at least four.
The bounds for B=0, B=1 or 2, and B=3 respectively are

    C4 ≥ 105+[t≥2],   101+min(t,2),   99+[t≥2].

At most n=m+1 vertices can carry the c marked spokes. Hence K−C4
is at least max(0,c−4n,c−3n−t). We allow every t from zero through
floor(K/4), with no assumption about a mixed-high cut on the inactive
low. Check.py runs the [two histogram replays](../H39/Weight28.py).

There is a further consequence on **29 actives**. Suppose B=1 and
e≥42. Then K≤101−u. Delete one endpoint x of the bare edge from A
and place it in the comparison exterior, preserving every marking.
The remaining bare-free 28-set has contact sum at most K+13≤114
and the enlarged exterior has only one low. Thus C4≥105. If x had
p original exterior neighbours then C4≤K−p+4. Consequently p=u=0.
The same holds for the other endpoint. Both have inner degree 13.
The inner neighbourhood of either is a safe thirteen. All 38 exterior
vertices must meet it, a single hit must be bare, and no anchor can
have two such singles since they would join the other twelve.
It requires at least 63 incidences. The mate supplies none and the
other twelve supply at most five each, a contradiction.
