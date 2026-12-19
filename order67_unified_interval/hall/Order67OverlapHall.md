# Order 67 · Hall tests across overlapping neighbourhoods

Research note, 19 December 2026. The results here are elementary graph arguments and two exact computational tests. The examples are deliberately partial models. Neither is a critical witness or an Erdős counterexample.

## Main result

A fixed independent five of large pure roots can pass all 2,077 neighbourhood tests on the same graph, even with the exact incidence pattern from Order67Residual31.py. A different pair of pure roots already produces a safe fourteen. A second test, derived below, excludes all exterior rewirings of each of the two example interiors under the stated degree and purity constraints.

## 1. A simultaneous exchange inequality

In any K₄-free graph of safe cap thirteen take a set A and its complement B. In the intended application A is the active population. Use ambient neighbourhoods and original bare/marked labels. A safe set contains no bare edge and no triangle. A pure vertex is incident only to bare edges.

For each centre v in A of degree thirteen define

- Lᵥ = N(v) ∩ A and Dᵥ = N(v) ∩ B, with bᵥ = |Dᵥ|. Here bᵥ is an exterior count, which can differ from bare degree.
- Jᵥ consists of the vertices x in A outside Lᵥ and distinct from v such that Lᵥ ∪ {x} is safe. Put jᵥ = |Jᵥ|.
- For y in B put qᵧ = |N(y) ∩ A|. Put εᵧ = 0 when y is pure and 1 otherwise.

The following broader exchange condition holds for every U contained in Jᵥ with Lᵥ ∪ U safe.

    |N(U) ∩ Dᵥ| ≥ |U|.

Indeed retain Lᵥ and all Dᵥ positions avoiding U, then add U. The retained neighbourhood is safe, the enlarged internal set is safe and there are no edges from U to the retained exterior positions. A failure therefore produces a safe fourteen. Here N(U) denotes the union of open neighbourhoods.

Every x in Jᵥ consequently has at least one contact in Dᵥ. If two x have only the same contact y, the two x must be adjacent. Otherwise they extend Lᵥ simultaneously. At most two such users are possible because N(y) is triangle-free. At most one is possible when y is pure because N(y) is then independent.

**Stronger local version.** Let mᵥᵧ = |Jᵥ ∩ N(y)|. Counting all contacts and adding one credit per possible singleton gives

    2jᵥ ≤ Σ_{y∈Dᵥ} (mᵥᵧ + min(mᵥᵧ,1+εᵧ)).

In particular mᵥᵧ ≤ qᵧ−1 since y already sees v. Write cᵧ = max(0,qᵧ−2+εᵧ). Subtract twice the number of exterior positions to obtain

    2(jᵥ−bᵥ)₊ ≤ Σ_{y∈Dᵥ} cᵧ.

Now take **any subset U of saturated centres in A**. The same exterior incidence matrix must supply all centres. Thus

    2 Σ_{v∈U} (jᵥ−bᵥ)₊ ≤ Σ_{y∈B} |N(y) ∩ U| cᵧ ≤ Σ_{y∈B} min(qᵧ,|U|) cᵧ.

The rightmost expression requires no exterior adjacency matrix. If the active degrees, saturation set and labels on A are fixed, it can prune candidates before attempting an extension. For each cardinality it suffices to take the largest demands first. Use the actual shared incidences when available. Unsaturated vertices cannot be counted by this formula.

For pure B and q in {2,3}, each two supplies zero excess and each three supplies at most three. If there are n₃ threes, then

    2 Σ (jᵥ−bᵥ)₊ ≤ 3n₃.

More generally one may use the sum of q(q−2)₊ on the right for arbitrary pure exterior degrees. A larger exterior degree population needs its own supply calculation.

## 2. A cheap two-root test

For any saturated centre v, and any position u in N(v), at most one pure outsider x can satisfy N(x) ∩ N(v) = {u}. If two do, they are nonadjacent because both see u and are pure. Replacing u by them gives fourteen safe vertices. Thus one pass grouping singleton contacts by (v,u) checks all these pairs without enumerating independent fives. This condition concerns pure outsiders and is distinct from the internal demands of section 1.

There is an additional coupling. If u is a pure exterior position and already has such a private pure outsider, it cannot also serve a singleton in Jᵥ. Both users would be nonadjacent and could replace u together. In the stronger local version above, remove the singleton credit at every such u. This uses the same positions for both tests.

## 3. Testing the previous survivor

Run python Order67OverlapHall.py. The two graphs are embedded as upper triangular bit masks in the script. They were found by degree-preserving edge switches with penalties for triangles meeting B and Hall failures. Verification needs no random search, solver or network.

Both graphs are K₄-free, with A numbered 0–23 and B numbered 24–66. All A vertices have degree thirteen. The internal degrees are eight each of ten, nine and eight. Each internal edge is marked. All exterior vertices are pure, with 42 elevens and one twelve. There are 33 exterior vertices with two active contacts and ten with three. Roots 24–28 have the exact pattern of the earlier aggregate example, including the cycle, pair, single and zero multiplicities.

| Exact test | Graph 1 | Graph 2 |
|---|---:|---:|
| Designated five, passed neighbourhood tests | 2,077 | 2,077 |
| Active-centre singleton tests passed for all exterior roots | 1,032 | 1,032 |
| Pair failures counted as (centre, unordered pair) | 246 | 221 |
| Independent fives in B | 88,606 | 87,864 |
| Passing all pair tests at every active centre | 3,564 | 5,760 |
| Passing all 31 tests at every active centre | 2,404 | 4,046 |
| Internal exchange demand | 34 | 36 |
| Maximum available supply | 30 | 30 |

The final two lines depend only on the labelled interiors, the saturation and the exterior contact counts. In fact it suffices to fix the internal graphs and require pure exterior vertices with the stated contact counts. The 96 cross incidences fill every remaining internal degree slot under degree cap thirteen, forcing saturation. All internal edges have internal triangle witnesses. No change to the cross incidences or the exterior graph preserving those conditions can repair either example. Both require at least twelve three-contact vertices if only twos and threes are available.

In Graph 2 the entire induced interior has no safe fourteen, as checked by exhaustive triangle-free subset search. Nevertheless at centre 0 both roots 26 and 66 have only contact 2. Removing 2 and adjoining the pair gives the verified safe set

    {1,4,5,6,11,12,14,15,22,24,26,38,53,66}.

Graph 1 already has an internal safe fourteen. Graph 2 has internal edges with only one triangle witness. Both have exterior pairs at distance greater than two. These examples isolate the limits of the fixed-five tests. The search did not require criticality, diameter two, or the full historical link filters. No published critical population or entire high count is excluded here.

## 4. Integration target

For a proposed labelled interior, compute Jᵥ at each saturated centre by checking the old bare labels and the edges among its common neighbours with x. This is cheap even before constructing any exterior. For a row with unknown adjacencies between link positions and nonneighbours, minimise the demand over the allowed completions. Do not substitute one particular completion for the minimum. Then apply the subset inequality to the proposed exterior q and purity histogram. When an actual incidence matrix is available use the local mᵥᵧ bound and the pure singleton coupling as well.

The function overlap(G,A) returns the demand vector, shared supply and local supplies for an actual graph. The test is outside Lean. The next unresolved step is evaluation on the surviving critical link completions, which are more constrained than these examples.
