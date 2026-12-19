# Hall exchanges with marked crossings and a reserve at the inserted endpoint

Use the hypotheses and private-group floors of [HallStreams](../../hall/Order67HallStreams.md), and require at least eight **internal marked** neighbours at each vertex of A. This holds for the critical union because each vertex lies in a witness of minimum degree eight. Write aa for the number of bare edges in A, c for the number of marked crossings and u for total active slack. For each row of [CrossingHall.csv](CrossingHall.csv) the resulting inequality is

    t e + 2b aa + s u + g c ≤ a C + (67−a) R.

A row flagged zero=1 requires aa=0. Prices are separate necessary conditions on the same assignment. Numerical linear programming suggested the coefficients. [CrossingHall.py](CrossingHall.py) checks them by integer arithmetic alone. Its cuts() returns (a,t,2b,s,g,RHS,zero). No optimality claim is needed.

At a=25 the second data row gives 1248e + 2256aa + 852u + 93c ≤ 37068. Thus e=28 forces aa=0. The zero-only row with t=1176 then gives 780u + 63c ≤ 1188, so u≤1 and c≤18. At a=27, e=38 forces aa=0 by the pair rows, then u=0 and c≤1 by the triple rows. In the reduced host c is zero or at least five, hence c=0 in this case.

## Contact loss and insertion gains

For exterior y with k contacts in A of sorted inner degrees dᵢ, let j be the number of marked contacts. Put D=Σdᵢ locally, and let η and T count occurrences beyond the first and beyond the second in their inner neighbourhoods. Let M count centres seeing a single contact that is marked at y. The exact loss relative to (U+V)D is Vη + UT + 2VM/5.

The union of the neighbourhoods has size at most K=a−k+j[j≥2]. Indeed a contact can lie in the union only by adjacency to another contact, and then both incidences to y are marked. Thus η≥max(0,D−K) and T≥max(0,D−2K). The number of incidences at repeated positions is 2η−T. If j=1 at most η of these are marked, as each repeated position sees at most one marked contact. Hence M is at least the positive part of the sum of the j smallest dᵢ minus (2η−T), or minus η when j=1. In the resulting bound on the loss the slopes in η and T are nonnegative, so lower estimates suffice.

Let f(d) denote the private-group floor. Each root v can pay from its neighbourhood score above f(d) as in HallStreams. For an admissible single insertion of degree p the payment is

    max(0, f(d+1)−f(d)−(U+V)(13−p)) / (13−d).

This applies to a marked incidence vy too whenever v is nonadjacent to the inserted partner and the enlarged set is safe. For two simultaneous insertions use the corresponding bound at d+2 with both costs, **adding V to the gain**. Both inserted partners meet y. Their contribution to the distinct-contact term at y increases it by at most V in total, even if a prior marked singleton becomes multiple. The clipped multiplicity term increases by at most 2U. Everywhere else the usual costs still hold. At each incidence use the largest available gain, including the empty choice. Across all exterior incidences of a single v this spends at most its excess, since their number is at most 13−d.

## Pair and triple cases

For k=2 and j≤1 the contacts are nonadjacent. If η≥2 simply use the loss at two. Otherwise the only obstruction to inserting one endpoint x into the other's neighbourhood is a bare edge from x to the unique common neighbour, requiring η=1. For each such obstruction allocate the nonnegative reserve Aᵈ indexed by the degree d of **x**. It has a bare internal neighbour, so d≥9. The checker tests every nonempty blocked subset, pays for the unblocked insertions and credits each blocked insertion once. In the unblocked case use both payments. When aa=0 no reserve is needed. Each incidence xy can fund at most one blocked insertion of x.

Triple payments are used only for aa=0. For k=3 mark a pair as blocked if it shares at least two inner neighbours. With m blocked pairs and no triple position one has η≥2m. With one triple position η≥2+m and T=1. With at least two, η≥4 and T≥2. For each mask take the cheapest of these loss bounds and add its own payments. When j≤1 all three contacts are independent. Both unblocked partners can be adjoined simultaneously, as each sees at most one old neighbour and there are no bare edges in A. For j=2 use only pairs involving the bare contact. Each marked root can insert that partner if unblocked, and the bare root can choose the better unblocked marked partner alone. Minimise over the three possible identities of the bare contact. No triple payments are used at j=3.

## Summation

For k≤5 the checker verifies that loss plus payments plus reserves is at least Σpᵢ + gj − R, with pᵢ indexed by contact degree. For 6≤k≤13 the endpoint checks at k=6,13 imply by linearity that k(pᵈ+g)−R≤V(kd−a) for every d. Averaging over the k contacts suffices since g≥0 and η≥D−a.

An inner vertex of degree d and slack w has n=13−d−w exterior contacts. Let l count its bare neighbours in A. Check each 0≤l≤d−8, requiring l=0 on zero-only rows. Total reserve at the vertex is at most n Aᵈ [l>0]. The checker verifies

    n ((U+V)d−pᵈ+Aᵈ[l>0]) + t(d−8−l) + b l + s w ≤ C + f(d).

Use zero for missing prices. Sum over A and cancel the exterior payments against the root score excesses. The totals of d−8−l and l are e and 2aa, giving the stated inequality. This verifies projected bounds conditional on the imported graph arguments. It supplies no simultaneous graph realization or Lean proof.
