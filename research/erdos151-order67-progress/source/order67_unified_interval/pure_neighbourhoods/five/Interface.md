# Residual cuts for Agents 2, 4 and 6

Use the reduced noncolourable host of [Proof.md](../../integration/Proof.md). All neighbourhoods and labels are ambient.

Take any independent set S of s pure vertices. Write c(J) for the number outside S with root-neighbour set J and c_A(J) for the active count. For nonempty T contained in S put t=|T|, k=13−t, U=union of the neighbourhoods of T and Z=V minus (T union U). Write m, a₀ for the size and active count of Z. Then

    m = s−t + Σ_{J disjoint from T} c(J)
    a₀ = Σ_{J disjoint from T} c_A(J)
    Σ c(J) = 67−s,   Σ_{J containing i} c(J) = d(i).

Every ambient-safe subset of Z extends by T, hence has size at most k.

## A matching at every vertex

Every safe set W satisfies |W ∩ Z| ≤ k simultaneously for all T. Equivalently one can match at least |W|+s−13 roots to distinct members of W, with i allowed to use W ∩ N[i]. Indeed give each root the same 13−|W| additional dummy positions and apply Hall's theorem. This includes W=N(v) for **every** v, since an ambient neighbourhood contains neither a bare pair nor a triangle. Thus

    d_Z(v) ≤ k,    |N(v) ∩ (T ∪ U)| ≥ d(v)−k.

Five independent roots require five distinct representatives at every vertex of degree thirteen. A root adjacent to v may represent itself. Summing over Z gives 2e(Z) ≤ km. In the other direction

    Σ_{u in U} (d(u)−|N(u) ∩ T|) ≥ Σ_{v in Z} (d(v)−k)₊ + 2e(U).

Count edges from Z to U. A shared anchor pays its incident root edges first and has only one remaining degree budget. The identical inequality holds with bare degrees and bare edge counts, as all edges at T are bare.

## Internal active edges

Let A be the support of the critical union, q(v)=d_A(v), A₀=A ∩ Z, D=A ∩ U, O₀=Z minus A. Summing over A₀ gives

    2e(A)+2e(D)+e(A₀,O₀) ≤ ka + Σ_{v in D} (2q(v)−k).

Indeed e(A₀)=e(A)−Σ_D q(v)+e(D). The formula also holds on any fixed critical support in place of A. On a 24-vertex support, q≤10 by [Boundary24](../../inactive_recurrence/Boundary24.md) and e(A)≥106 by [Frontier](../../critical_transfer/Frontier.md). At t=5 the elementary degree test gives |D|≥2. The historical order-24 five-set bound in [Order24, item 4](../../critical_transfer/Order24.md) already gives |D|≥4. Keep the actual q, e(D) and surviving exterior contacts for a stronger test.

## Exterior comparison

Fix any safe subset F of the active part of Z, of size f. Remove from O₀ all its neighbours. The remainder has safe cap k−f and admits a triangle-free comparison by colouring the inherited marked edges outside A and retaining one colour with all inherited bare edges. Independence in this comparison implies ambient safety. Thus for any established upper bound R on R(3,k−f+1),

    |O₀| ≤ R−1 + |N(F) ∩ O₀| ≤ R−1 + Σ_{v in F} (13−q(v)).

The second estimate can deduct all known incidences outside O₀ and all duplicate contacts. If S minus T is omitted from O₀, deduct |N(v) ∩ S| per summand. The colourability used here follows because the exterior avoids every critical witness.
