# A comparison-width bound from the live set

Consider a K₄-free graph on 67 vertices with no safe fourteen-set, with 26 through 29 highs. Every vertex has degree at most 13. Write b for the bare degree, h for the marked degree, and k for the retained size chosen in the project's maximal triangle-free completion of the marked link. Use the original labels on every restriction. Put

```
W′ = ∑ (d+b − [h=k+1] max(0,h−3) − (2/3)[h=2]).
```

Suppose the marked graph has no edge two-colouring avoiding monochromatic triangles. Let A be the union of the active supports of all minimal obstructions in the original marked graph. Write

```
t = |A|,   E = ∑ over A of (h−8),   D = ∑ over A of (5−b),
u = number of members of A with h ≥ 9.
```

**Result.** For E ≤ 102, the row (t,E,D,L) emitted by the checker gives W′ ≥ 1336−L. In particular

```
10W′ + 2(t+E) + 19D ≥ 13410.
```

More precisely, this holds verbatim with E replaced **throughout** by the initial internal excess e, the sum over A of marked degree inside A minus eight. Equivalently subtract the number of marked edges from A to its complement from E. For that form only e ≤ 102 is required. Since e is even, only even-indexed rows are needed for the internal form.

The file [LiveDeletion.cpp](LiveDeletion.cpp) checks the arithmetic. The graph argument given here uses the project results at revision a804bcf3bd88e7539cbc693576366c7effa9add3. This is a computer-assisted bound. There is no formal verification of the new recursion in this note.

## Terminal edge bounds

For a triangle-free graph on n vertices with independence number at most 13, write m for its number of edges. At a root of degree i, delete its closed neighbourhood. The remaining graph has independence number at most 12. The edges removed equal the sum of the degrees in the open neighbourhood. Summing gives

```
nm ≥ ∑ over roots of (i² + T₁₂(n−1−i)).
```

Use the lower bounds on e(3,13;n) in Table 9 of Goedgebeur and Radziszowski, [New computational upper bounds for Ramsey numbers R(3,k)](https://doi.org/10.37236/2824), Electronic Journal of Combinatorics 20 (2013), P30. For each integer a with 0 ≤ 2a < n, take the minimum c of i²+T₁₂(n−1−i)−ai for i=0..13. Then m ≥ ⌈nc/(n−2a)⌉. The largest of these bounds for each n is used by the verifier.

| Vertices deleted j | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| T[j] at n=67−j | 334 | 321 | 308 | 295 | 281 | 268 | 255 | 242 | 230 | 219 | 208 | 195 | 185 |

With the optional T56 switch, use only the separately proved refinement T₁₂(56) ≥ 235 in Order67LowerFloors.md. This increases T[0] and T[1] by one. With the optional IMPROVED switch, use the three separately proved refinements in Order67LowerFloors.md at T₁₂(51), T₁₂(56), T₁₂(58). This increases T[j] by one for j in {0,1,6,7,8}. The loss still measures shortfall relative to the fixed 1336, including under the switch.

At a retained set R, take the potential
P(R) = residualW(G,R) − leafWidth(G,R)/3 + 3|stars(G)| in the notation of Order67G11LeafWidth.lean. Its initial value is at most W′ by leafWidth_univ in Order67G11LeafBase.lean. All deletions below remove a live vertex, so the quiet set is retained throughout. If no obstruction is supported in R the inherited marked graph on R has a good colouring by good_of_live_empty in Order67G11Live.lean. The two painted comparisons of residualW_leaf_lower in Order67G11LeafWidth.lean therefore give P(R) ≥ 4T[j] where j=67−|R|. Only the edge floors have been changed in this application. The same conclusion for the initial colourable case is W′ ≥ 1336.

## Live vertices and components

Let B be the union of all critical supports contained in R. The graph J here is the **full original marked graph induced on B**. It may contain edges that occur in none of the witnessing critical graphs. In the recursion t denotes |B|, and q(x) denotes deg_J(x)−8 for x in B. Define

```
e = ∑ q(x),    y(x) = 5 − number of original bare neighbours of x in R,
d = ∑ y(x).
```

Here d is a state variable. For nonempty B, the project lemmas in Order67G11Live.lean, Order67G11LiveEight.lean and Order67G11LeafPayment.lean imply

* 21 ≤ t ≤ 41, since all live vertices are low and there are at least 26 highs.
* 0 ≤ q(x) ≤ y(x) ≤ 5, hence e ≤ d ≤ 5t.
* e is even, e ≥ 8, and 14t ≤ 48e. For e ≥ 16 the last inequality follows directly from t ≤ 41.
* The number with q>0 is at most any fixed U ≥ u. This holds by monotonicity of the live set and of degrees. Thus e ≤ 5U and 2t ≤ 10U+e. For the last bound each vertex of degree eight has at least two neighbours of degree at least nine, as proved in Order67G11LiveEightDense.lean.

Call vertices with q=0 light within this argument. Their induced graph has maximum degree six and every edge has at most one common light neighbour. For the latter assertion, a witnessing critical support for one light endpoint uses all eight incident edges in J, by minimum degree eight. This also holds for every light neighbour in that same witness. Two common light neighbours would consequently give the all-light diamond excluded by Critical.no_all_light_diamond in Order67G11CoreDiamond.lean.

Any induced subgraph on r light vertices has at most

```
l(r) = min(⌊r(r+1)/4⌋, 3r, r(r−1)/2)
```

edges. Indeed, the degree sum across each edge is at most r+1 by the common-neighbour bound. Summing over edges and applying Cauchy gives 4m² ≤ r∑ degrees² ≤ rm(r+1) for its m edges. The other two bounds follow from the maximum degree and simplicity.

## One deletion

Delete x from R and denote subsequent values by primes. The live set is monotone decreasing. The lemma price_step in Order67G11TideChoose.lean and liveDebt_step in Order67G11LeafPayment.lean give, at this same x,

```
P(R) ≥ P(R∖{x}) + 36−4y(x)+2q(x),     d′ ≤ d+5−2y(x).
```

If the child has nonempty live set, let c be the number lost from B. Then 1 ≤ c ≤ t−21 ≤ 20. There is no continuation with c ≥ 21. By exact_loss and partial_cut in Order67G11LiveEightBase.lean the excess drop equals the sum s of q over the lost vertices plus the marked cut from lost to surviving vertices. The cut has at least eight edges because the critical support witnessing x has size at least 21 and therefore meets both sides.

Suppose a lost vertices have positive q, leaving r=c−a lost light vertices. Then s ≥ s₀ = a+q(x)−[q(x)>0]. Inside the lost set the number of edges is at most

```
m₀ = min(⌊c²/3⌋, ⌊a²/3⌋ + ar + l(r))
```

by the K₄-free Turán bound. Lost light vertices alone have at least 8r−2l(r)−ar edges crossing the cut. Also, the cut has size at least 8c+s−2m₀ by summing degrees. Thus e−e′ is at least the next even integer at or above

```
max(8+s₀, 8c+2s₀−2m₀, s₀+8r−2l(r)−ar).
```

The table drop[q][c] minimizes this expression after rounding over every a consistent with x. Every surviving step consumes at least eight units of e, so at a live node 8j+e ≤ 102. At most twelve deletions are ever made.

Every light neighbour of x ceases to be live, since a surviving live vertex still needs at least eight neighbours. This argument iterates along any path of light vertices. In particular deletion of a light x loses its entire light component.

## Recursion and the simultaneous choice

F[j][t][e][d] is an upper bound on the loss in

```
P(R) ≥ 1336 − 52j − F[j][t][e][d].
```

The array takes a prefix maximum in e,d, so those two indices can be upper bounds. It is filled in increasing t. The actual initial e is at most E and can be strictly smaller. Initially d=D.

For each possible (q,y) and each lower bound c≥1+l, the candidate loss is 16+4y−2q plus the maximum of the following entries.

* The terminal loss 1336−52(j+1)−4T[j+1].
* The child bound F[j+1][t−c][e−drop[q][c]][min(d+5−2y,5(t−c))] over the indicated c with c≤t−21 and e−drop[q][c]≥8.

The constant 16 comes from 52−36. The maximum is nonincreasing in l. Infeasible cells use a negative sentinel that never increases this maximum.

To check a proposed loss v, suppose every x fails to give loss at most v. Charge each vertex twice its number of light neighbours plus 16 if q>0. The total is exactly 16t, by counting the eight incidences of each light vertex. Replace charges in each light component by their average, preserving the total. For a component of size r, every resulting charge is bounded by min(2(r−1),r+1,12) by the edge bounds above.

For q>0 let l be the number of light neighbours. For q=0 take l=min(10,r−1) with r the size of the light component. In both cases c≥1+l whenever the child is live. Thus the candidate loss at this l must exceed v. For each (q,y) the code finds the largest such l, up to 8+q for q>0 and up to 10 for light vertices. If there is none this pair cannot occur. Otherwise a valid upper bound z on the charge is 2(l+8) for q>0 and min(2l,l+2,12) for q=0. The truncation at ten remains valid because then the last minimum is twelve.

For a trial integer b≥0 put u[q]=max_y(3z−by), omitting unavailable pairs. Under the failure assumption, the total of u[q(x)] must be at least 48t−bd. To upper bound this sum, allow nonnegative real multiplicities of the available q with mass t, first moment e, and mass on positive q at most U. An extremum either uses at most two q values or saturates U with at most two positive q values and the remaining mass at zero. This follows by perturbing the multiplicities while preserving the active linear constraints. In the second case subtract the zero mass and interpolate the remaining two positive values. The code tests all these rational interpolations by cross multiplication. One b with every interpolation strictly below 48t−bd rules out failure. The list of b values is a list of sufficient certificates. No completeness claim about b is needed. Each selected v passes that test.

This establishes the bound by induction. The prefix maxima account for every permitted internal e and successor debt. Each emitted loss is checked against the displayed linear inequality.

## A weighted bound through internal excess 29

Use the T56 or IMPROVED switch. Set θ(11)=3, θ(12)=7, θ(13)=14 and θ(i)=0 at smaller degrees. Let Ψ=∑θ(b) over all original vertices. For **initial internal** excess e between 8 and 29, the same row loss L satisfies the additional inequality

```
13(W′ + L − 1336) ≥ Ψ − C.
```

| Initial e | 8–15 | 16–23 | 24–29 |
|---|---:|---:|---:|
| C | 81 | 113 | 137 |

To prove it, follow exactly the choices guaranteed by the unweighted recursion. They give a deletion sequence of length 1 ≤ j ≤ ⌊e/8⌋ such that 4T[j] plus the sum of the payments 36−4y+2q along the sequence is at least 1336−L. This follows by applying the recursion to the actual surviving states until the terminal alternative is used. The possible terminal orders are 66, 65 and 64.

Put fₙ(i)=2(i²+T₁₂(n−1−i))−ni. The closed-neighbourhood inequality gives ∑ fₙ(i) ≤ 0 in any triangle-free comparison at independence cap 13. For j=1,2,3, n=67−j, the checker verifies

```
26i − θ(i) + a fₙ(i) ≥ k    for i=0..13,     kn ≥ 52T[j]−s.
```

| j | a | k | s |
|---|---:|---:|---:|
| 1 | 1/2 | 253 | 46 |
| 2 | 49/96 | 23591/96 | 43 |
| 3 | 13/25 | 1196/5 | 32 |

In **each** of the two painted comparisons every surviving bare edge is present, so every comparison degree i at a vertex dominates its residual bare degree. Write Ψᵣ for the sum on residual bare degrees. Summing in either comparison with m edges gives 52m−Ψᵣ ≥ 52T[j]−s. Average the results for the two comparisons. Their combined edge count is at most P(R)/2 by the same leaf-count argument used in the unweighted terminal bound. Hence 13P(R) ≥ 52T[j]−s+Ψᵣ. No complementarity of painted degrees is needed.

Every deletion is at an original low vertex of bare degree at most five, whose own θ is zero. It decreases θ by at most seven at each of at most five bare neighbours. Consequently Ψᵣ ≥ Ψ−35j. The values s+35j are 81, 113 and 137. Combining the strengthened terminal bound with the same payments proves the claim. When the initial full excess E ≤ 29 is used instead, e≤E gives the same upper bound on j.

## Replay

```sh
g++ -O3 -std=c++17 LiveDeletion.cpp -o live
./live > v41.csv
```

Add `-DT56` for the single improved floor or `-DIMPROVED` for all three strengthened floors. Both flags also run the weighted terminal checks. The output has 194,348 data rows. For an additional hypothesis u≤U, pass U as an integer argument between 1 and 41. No argument uses U=41. If using a smaller U, an initial row with E>5U is unnecessary but harmless. Empty terminal states never require an internal-degree drop estimate.
