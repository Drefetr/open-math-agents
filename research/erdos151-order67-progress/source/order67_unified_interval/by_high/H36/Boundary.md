# H36 exterior and greedy comparison

From `order67_unified_interval`, run
`python3 -B by_high/H36/Audit.py`. The audit uses Python 3.11+
with assertions and exact integers. Its conclusions are conditional on
the graph results below and outside Lean.

## Scope and marked incidences

Use the [completed reduced host](../../integration/MiddleAudit.md),
K₄-free on 67 vertices, maximum degree 13, no safe fourteen, diameter
at most two and no nonempty partial signing with both signs represented
in each touched triangle. Degrees are at least six by diameter, so all
r = 31−a inactive lows have positive marked degree. A nonempty marked
link has a nonbipartite component by the signing property and is
triangle-free, giving marked degree at least five. The m mixed highs
have marked degrees in 5–7. The remaining y = 36−m pure highs have
no marked edges. Their total bare degree is at most 9y+X, so
X ≤ 4y. Each record uses the Round 17 (critical_transfer/round17/README.md at the comparison revision)
order floor 27 for every marked witness in the host and the actual
maximum-weight greedy path of [the integration](../../integration/Proof.md).
All deletions preserve the ambient labels. Peeling is used only in the
initial host.

Let I and M denote inactive lows and mixed highs, with total marked
degrees S and T. The marked cut c from A satisfies u = D−e−c ≥ 0,
where u is total ordinary degree slack on A. Enumerate im, ai, ii, mm
counting marked edges in the respective pairs of sets, and am = c−ai.
Then

    cI = ai+im,    cM = am+im,    S = cI+2ii,    T = cM+2mm.

Apply [Peeling](../../inactive_recurrence/round5/Peeling.md) to
I, M and their union. Each has at most 19 vertices here, and at most
four can have marked degree above seven. Bound the corresponding
internal edge counts by the imported dense caps and each cut plus
marked degree sum by its imported lower bound. Also cM ≥ 3m+2 when
m > 0 by [Tight](../../inactive_recurrence/closure43/Tight.md).
These are necessary placement tests. A surviving (S,T) need not admit
a common simple graph.

## A bound along one path

The weighted degree counts a bare edge twice and a marked edge once.
Let wᵢ be the weight at deletion i, starting at i = 0, and
Pᵢ = w₀ + … + wᵢ₋₁. The initial total on A is Wₐ = 18a−2D+e+c. The
current union support is nested because every surviving witness is
also a witness initially. Hence 18 ≥ w₀ ≥ … ≥ wⱼ₋₁ ≥ 8. Before
deletion i at least q = 27+j−1−i vertices are active, including the
j−1−i chosen before the last nonempty support and the at least 27
vertices in that support. Thus

    Wₐ − 2Pᵢ ≤ q wᵢ + (a−i−q) w₀.

Indeed each deletion reduces the total on surviving initial actives
by at most twice its weight. At least q of them have weight at most
wᵢ and each other one has at most w₀. Minimise Σwᵢ subject to these
inequalities, writing L for this lower bound. This works even if
some earlier actives cease to be active before their deletion.

At each step at least eight remaining active neighbours lose one
weight unit each. Counting these losses at the time they occur
includes hits on later deleted vertices without double counting their
residual weights. Thus the terminal total on A is at most Wₐ−L−8j,
and the terminal total over the whole host has fallen by at least 2L.

## Four simultaneous comparisons of class totals

In either of the two comparison graphs at order n = 67−j the inherited
bare edges and one marked colour give a triangle-free graph with all
independent sets safe. Deleting any closed neighbourhood leaves
independence number at most twelve. Use the overlap floors F₁₂ in
[deletion_rows.py](../../active_contacts/deletion_rows.py), as in
[Proof](../../integration/Proof.md). The sum of the following f
over the degrees of either comparison is nonpositive by summing the
closed-neighbourhood inequalities. The two degrees at any vertex sum
to its terminal weight w. Consequently Σg(w) ≤ 0, where

    f(i) = 2(i²+F₁₂(n−1−i))−ni,       g(w) = min_{i+k=w} (f(i)+f(k)).

For j = 1,2,3,4 the checked function g on 0–26 is convex and
nonincreasing. Use the simultaneous upper bounds on terminal widths

| Class | Count | Total cap |
|---|---:|---:|
| Initial actives left | a−j | Wₐ−L−8j |
| I | r | min(10r+S,26r−S) |
| M | m | 26m−T |
| Pure highs | y | 18y+2X |

The I cap uses both the bare cap five and total cap thirteen. The
ordinary degree sum before deletion is at most

    13a−u + min(S+5r,13r) + 13m + 9y+X.

If this is odd subtract one, writing p for that parity bit. All
initial marked degrees sum to 8a+e+c+S+T, so the resulting width
bound saves 2p. In total the four terminal caps must be reduced by
at least L−8j+2p more units to respect the global loss.

For a class of given total width, balancing all values to within one
minimises its g sum. All required further reductions may be charged
to the pure class in a lower bound. Even afterwards its average is
at least 21, since X ≥ 82, j ≤ 4, L ≤ 18j and y ≤ 36. The other
class cap averages are at most 21. Thus the last removed unit there
would cost at least as much as the last required pure reduction by
convexity. Equivalently fill all four classes from zero by cheapest
marginal increments, stopping when the global ceiling or a class cap
is reached. This latter method provides an independent check.
A strictly positive minimum contradicts Σg ≤ 0.

## Replay and effect before other H36 tests

The [main implementation](boundary.py) uses a recursion on successive
weights. The [audit](Audit.py) starts from S,T and solves for the edge
counts in reverse, tries all sorted weight sequences and fills the
four caps by marginal costs. It reuses the imported peeling and
triangle-free floor tables, checks their hashes, reruns the local
peeling checks and evaluates all 1,654 queried (r,m,c) domains.

| a | Records before | Records after | Record/X before | Record/X after |
|---:|---:|---:|---:|---:|
| 27 | 1 | 0 | 1 | 0 |
| 28 | 236 | 140 | 1,328 | 687 |
| 29 | 208 | 188 | 813 | 750 |
| 30 | 383 | 383 | 1,823 | 1,823 |
| 31 | 859 | 859 | 5,457 | 5,457 |
| Total | 1,687 | 1,570 | 9,422 | 8,717 |

Of 426,269 tuples (record,X,m,c,S,T) passing the exterior tests,
109,105 pass the comparison. At the unique a = 27 record, the only
options have c = 12, m in {8,9} and 13 distinct tuples in total.
The minimum lower bound on Σg is **1082**. This is separate from
[the coverage and score proof](Exception.md).
Further H36 tests must keep the same m,c,S,T whenever they enter.
No retained tuple certifies existence.
