# Charging the exterior comparison at each pure vertex

Work in the reduced noncolourable host at H=42. Suppose the marked cut vanishes. Peeling and the absence of inactive lows imply that all 42 highs are pure. Every active deletion permits a good colouring by the imported [order floor](../../critical_transfer/RoundTwo.md). Our argument uses these facts in addition to the [coverage prices](../closure43/Prices.md). It allows arbitrary internal bare count aa and active slack u on this branch.

Let Y be the exterior. Each y in Y has degree d and k active neighbours. Put

    p = Σ k = 125−D−2aa,    D=e+u,
    z = #{y : k=0},    R = Σ(k−2)₊,    S = Σ(k−3)₊,
    X = Σ(d−9)₊,       τ = Σ(9−d)₊.

Write w for weighted degree with bare weight two and marked weight one. On A, w=18−δ−σ with δ=5−bare degree and σ=13−degree. Thus Σ_A w=450−D−u and total W=1206−D−u+2X−2τ. By parity of the unweighted degree sum, u+X+τ is odd.

## A separate deletion at each root

Write T[d] for the floor on edges in a triangle-free graph of order 66−d and independence at most twelve, using the [imported comparison table](../../active_contacts/deletion_rows.py). For d from 6 to 14 its entries are 289,275,261,250,237,225,213,201,190. Set N=N(y), independent since y is pure.

If k is positive, delete one active neighbour of y. In each comparison on the surviving 66 vertices remove y and its remaining neighbourhood. The residual independence cap is twelve, since y could be added to any independent set. The two induced edge counts together equal the weight of edges outside the original closed neighbourhood of y. Each bare edge appears twice and each marked edge once. As N is independent, this gives

    Σ_N w + 2T[d] ≤ W/2.

For k=0 delete an active v maximising w(v)−w(v,N), with w(v,N) its edge weight into N. The residual order becomes 65−d, and the induced edge weight decreases by precisely that difference. Since all N are exterior,

    Σ_{v∈A} w(v,N) = 2 Σ_{t∈N} k(t) ≤ 6d+2S.

Thus in the zero case allow the additional right side

    C(d) = 2(T[d]−T[d+1]) − ceil((450−D−u−6d−2S)/25).

Only the scalar inequality is retained. The choice of v and the comparison colourings can vary freely with y.

## Summing with a common incidence count

For v in A let t(v) count its neighbours in Y. Since t(v)≤5−δ(v), we have t(v)δ(v)≤4δ(v) and t(v)σ(v)≤5σ(v). Thus

    Σ_{y∈Y} Σ_{N(y)} w = Σ_{y∈Y} 2d(d−k) + Σ_A t(v)w(v)
                       ≥ Σ_{y∈Y} 2d(d−k) + 18p−4D−5u.

Define

    g(d,k) = 2d(d−k) + 2T[d] − 42(d−9),
    r(d,k) = g(d,k) − 608 + 26(d−11) + 22k,
    L(D,u,S) = max_{6≤d≤13} (C(d)−r(d,0)).

The checker verifies r(d,k)≥−4(k−3)₊ for every 1≤k≤d≤13 with d≥6. Sum the root inequalities, subtract 42(X−τ) and use Σ(d−11)=X−τ−84. The result is

    26(X−84) + 4S + zL(D,u,S) ≥ 210 + 17D + 16u − 4p + 26τ.     (1)

## Restricting the zero correction by simultaneous exchanges

Use the t=665 row of [Prices](../closure43/Prices.md). A zero pays 55, a triple pays 58 and when aa=0 the simultaneous bare triple check in [top.py](../closure43/top.py) raises this to 70. That local check uses no specified total e. At k≥4 the full contribution including the 58 charge is at least 245k−695 by the union bound in Prices. Therefore

    55z + aR + bS ≤ 20185−665e−1130aa−455u,                        (2)

where (a,b) is (70,145) at aa=0 and (58,169) otherwise. Indeed a(k−2)+b(k−3)≤245k−695 at k≥4. The right side uses 25·715+42·55 and the full dirty allowance 8·25 per internal bare edge.

Necessarily R≥p−84+2z and 0≤R−S≤42−z. Maximise 4S+zL over (2) and these inequalities with 0≤z≤42 and 0≤R≤p. At fixed z,R the largest S gives the maximum. Use τ≥1−((u+X) mod 2) in (1). This is an exact test of the stated relaxation. Run `python3 -B Pure42.py` for the finite checks and an independent enumeration over S on all seven equality keys in the integrated projection.

| e | D | aa | u | Maximum allowance | Deficit at X=88 | First X passing (1) |
|---:|---:|---:|---:|---:|---:|---:|
|26|26|0|0|99|79|91|
|26|26|1|0|55|131|93|
|26|27|0|1|77|112|94|
|26|27|1|1|33|164|96|
|26|28|0|2|55|197|95|
|26|29|0|3|33|230|98|
|28|28|0|0|33|187|95|

Consequently all equality keys X−E=62 for H=42 fail. Further work is required to rule out strict surplus. This argument has no implication for a mixed exterior or a general Hall support without the active deletion guarantee.

[Pure42.lean](Pure42.lean) proves the aggregate arithmetic in (1), the parity step, the price rearrangement in (2) and X≥91 for the displayed keys assuming their allowance bounds. The graph arguments and the finite price and allowance replays remain external. Run `lean Pure42.lean` with Lean 4.33.1.
