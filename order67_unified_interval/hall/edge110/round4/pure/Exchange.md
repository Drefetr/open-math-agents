# Joint private users at the 25 active centres

This is a structural filter for labelled candidates in the five pure cases. It uses the hypotheses of the assignment, including ambient labels. It requires no identification of the induced marked graph with a witness. The filter itself does not delete a histogram or an X bit. References below start at `order67_unified_interval/`.

Run `python3 -B Exchange.py` in this directory with assertions enabled. It tests the price identity, 3,125 group labellings and 11,436 integer exchange bounds. Optionally append a JSON file containing 67 lists of neighbours, numbered from zero with actives first, to exercise the labelled transfer. The latter needs actual adjacencies. Passing is necessary only. No labelled solution is asserted. The arguments and these checks are outside Lean.

## Deleting anchors

Fix v in A. Write L and D for its neighbours in A and Y, d and t for their sizes, h = 13−d and σ = h−t. Thus σ is zero or one. For each deletion of r = 0,1,2 members of the full neighbourhood, collect outsiders individually safe with the remainder. Any independent selection has size at most r+σ, since no triangle can involve two of them. This includes all singleton and pair tests of `hall/Order67OverlapHall.md` involving independent users.

For each anchor a count active outsiders adjacent to a that can enter on dropping a. Let cₐ be their independence number, at most 1+σ. They miss every pure outsider whose only contact is a, by bareness. These pure outsiders are mutually independent as well. Thus at most 1+σ−cₐ pure singletons use a.

Let Z be the z members of Y missing L, including D, and J the active outsiders individually safe with L. Write o for the number in Z outside D missing D. Then o≤2σ by the zero-deletion test and triangle-freeness on Y (with σ=1 the zero users form a clique), and o=0 under diameter two. For y in D define

    nᵧ = |N(y) ∩ Z|,     mᵧ = |N(y) ∩ J|.

All these users are independent by purity. Any subset has at least its size minus σ contacts in D by the same deletion argument. In particular nᵧ+mᵧ≤h. Put m = Σ mᵧ and let a count members of J hitting D exactly once. Counting incidences at Z outside D, at most (1+σ)t−a users hit exactly once because they share singleton credits with J. Therefore

    2(z−t−o)−(1+σ)t+a ≤ Σ nᵧ ≤ ht−m,
    2z ≤ (h+3+σ)t + 2o − m − a.

This yields the bound `limit` on z. It applies at every possible location of a deficient vertex, including t = 0.

## Joint gain

Use the score W, group caps and minimum f(d) of `hall/edge111/Order67Hall111.md`, sections 1–2, audited in `integration/round3/Private.md`. Use 40 at (8,16). For j extra unhit users and p extra private users compute

    floor(d,j,p,limit) = min 2q + max(0,q−C+p),

where q = 42−z, z≤limit, and C is the cap at z+j. An empty minimum rejects. The script prints 1000 for this case.

**Distinct users across anchors.** Select up to five distinct x in J seeing at most one member of L each. They all enter the unhit comparison simultaneously. Group them by their unique anchor, making each zero-contact user a group of one. Within a group retain every edge. If some group has size at least three, also retain all edges inside its complement, of size at most two. The large group induces a triangle-free graph inside its anchor's link. Otherwise pad to five with singletons, place each size-two group consecutively in a five-cycle, and retain existing edges of that cycle. In either construction retain all ambient bare edges too. The comparison is triangle-free and every user triangle is hit, since in the second construction the complement cycle is triangle-free. All edges to Y are bare. Independent selections remain safe with retained anchors because a user sees at most one anchor by a marked edge and all edges within its group were retained. This proves the joint gain with j such users and p = 0.

For example, two distinct such users, each seeing one anchor and having exterior degree five, can occur in separate two-contact rows of the local relaxation. At d = 9 each separate test asks for W≥66. Together they require W≥68. This is the first size at which separate tests miss the gain. These numbers describe the relaxation only.

**One exterior neighbour.** At a fixed y in D take F = J ∩ N(y). Other active partners that qualify after deleting one adjacent anchor can be assigned to that private group. All partners are independent. A new private user misses the old group by bareness. Thus all users entering together with retained anchors are safe, since every extra user is individually safe and they are mutually independent. Include these private additions only at size at least nine, when a group has size at most five by the independence bound. Try every subset of F as additional anchors, leaving the rest as extra unhit users. The enlarged set misses at most z positions. The checker subtracts the actual W increment and verifies the savings inequality of section 2. Take the maximum of these bounds and the distinct-user bound. Denote the resulting gain above f(d) by gᵥ.

## Summing both orientations

Let kᵧ = |N(y) ∩ A|. Use p(d) = 1, 2, 2, 3/2, −7 in order from eight through twelve, and ℓᵧ as in section 3 of the 111-edge argument. Put N = # {y with kᵧ≥3}. Then

    Σᵧ (2 − 11/4 [kᵧ≥3] − Σ_{v∈N(y)∩A} p(dᵥ) + ℓᵧ) + Σᵥ gᵥ
      ≤ 659 − 22(20+2B) − 11N/4 − Σᵥ σᵥ(2dᵥ−p(dᵥ)).

Equality holds with gᵥ replaced by W(Lᵥ)−f(dᵥ), by Σ W = 2Σ dᵥtᵥ−Σℓ and the degree price identity. The checker scales by four and does not assume any per-row sign.

For y outside D let λᵥᵧ = |N(v) ∩ N(y)|, and put Rᵥ = Σ(λᵥᵧ−2)₊. Summing the singleton bound at v gives

    Σ λᵥᵧ ≥ 2(42−tᵥ)−2oᵥ−(1+σᵥ)(13−σᵥ)+Σ cₐ+Rᵥ.

In the reverse direction sum over active non-neighbours of each y. This gives Σ dᵥ on its active neighbours plus Σ k on its exterior neighbours, since no path closes a triangle through y. Summing over y gives exactly

    Σ dᵥtᵥ + Σ kᵧ(9−kᵧ−δᵧ) + Σ kᵧ Xᵧ,

where δᵧ = (9−deg y)₊ and Xᵧ = (deg y−9)₊. This counts each contact at both ends and gives a lower bound on the weighted contribution with Σ Xᵧ = X. The script checks both sums on the same graph. Unweighted X alone does not specify these quantities.
