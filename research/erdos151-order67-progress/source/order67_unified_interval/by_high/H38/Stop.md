# Stopping, diameter and shared pure counts

Use the completed reduced hypotheses, including diameter at most two,
minimum degree six and positive marked degrees at least five. Keep
the same A and exterior throughout. This extends the
[singleton proof](../../active_contacts/round5/Single.md) with its
two deletion rules to a possible inactive low, arbitrary mixed
populations and a common internal bare count B.

There are r=29−a inactive lows, m mixed highs and h=38−m pure
highs. Write Z for the first two classes combined. A pure high y has
type (d,p), total degree d and p contacts in A. Its neighbourhood is
independent, and p≤17−d for d≥10 by the
[pure low caps](../../pure_neighbourhoods/Families.md). In the code
P counts those pure highs of degree at least ten. Put t=d−p,
J=N(y)∩A and T=N(y) outside A. Let ω be degree counting a bare edge
twice and a marked edge once, W the total weight of edges. At an active
x of **full** marked degree 8+k and ambient deficit s we have

    ω(x)=18−k−2s,    Σk=e+c,    Σs=u,    W_A=Σ_A ω=18a−e−c−2u.

Let δ be the total deficit below nine of the pure degrees, X the
total excess above nine, and mix(v) indicate a mixed high. Thus

    2W = Y−2δ−Σ_{v in Z} Δ(v),
    Y = 1206−e−c−2u+2X+3m,   Δ(v)=18+3 mix(v)−ω(v) ≥ 0.

Indeed a mixed high has at least five marked neighbours and an
inactive low at most five bare neighbours. If Z is empty, degree
parity gives δ≥δ₀=(67+X−u) mod 2. Otherwise take δ₀=0.

## Two inequalities at y

Use mode j' = 0 when a=28 or U<133. Every witness spans by the
individual results. Otherwise use j'=1. Every two actives then hit
every witness, and a common vertex of union degree at least nine
exists by the argument in the [main note](README.md). This mode
is distinct from greedy length j. Write n=a−j', I=[p=j'] and
F for the imported [triangle-free edge floor](../../active_contacts/Deletion.md)
at independence cap twelve, the F12 array in Single.py. Define

    f = 2F(66−d−[p≤j']) + 9[p<j'],
    A_i = max(a−p−p(13−t), a−cap(t,B)).

Use the weak missed-order cap from [Coverage](Coverage.md), or a
when t<4. For a member v of T write p_v for its number of contacts
with A and w_v for their total weight. We have

    f−W + I(W_A−36j')/n + Σ_J ω + Σ_{v in T}(ω(v)−I w_v/n) ≤ 0,
    A_i − Σ_{v in T} p_v ≤ 0.

For the first inequality remove the closed neighbourhood of y,
losing exactly the sum of the weights of its neighbours. If p>j'
the remainder is colourable. Otherwise remove one more active so
it is colourable. In mode one at p=0 a common vertex costs at least
nine even now, since no union edge was touched. At p=j' average
over the n remaining active choices. In mode one the omitted active's
weight and all edges back to it each cost at most 18 in that sum.
The possible loss towards T is at most Σ w_v. Thus the displayed
additional cost is valid. In either colour, adding bare edges yields
a triangle-free comparison with independence cap twelve by adjoining
y. Summing their edge floors proves the claim.

For the second inequality, every position outside J missed by T
is reached from y through J by diameter two. Each member of J
accounts for at most 13−t such positions since its neighbourhood
there is safe and joins T. The missed-order bound also applies to
all of A. This proves both terms of the maximum.

## Integer prices

[Prices.json](Prices.json) gives four vectors for each (a,j'). Each
has a,j',S,V followed by (l,z,b,g) for every type in Single.TYPES
order. Floating optimisation was used for discovery. All verification
uses integer arithmetic. Multiply the two demands at type i by l_i
and z_i respectively, both nonnegative. For each pair of types
i=(d,p), k=(D,P') with exterior slots, [Stop.py](Stop.py) checks

    n(b_i+b_k+z_i P'+z_k p)
       ≤ l_i(2nD−2I_i P') + l_k(2nd−2I_k p).

Thus a pure-pure edge pays both b terms across its two orientations.
At an active of type (k,s) the overcharge for pricing each incidence
at g instead of l times its weight is bounded by

    (5−k−s) max(0, max_{i:p>0}(g_i−l_i(18−k−2s))) ≤ U' + Vk + Ls.

Use every k,s≥0 with k+s≤5 to determine U' and L successively,
first on s=0 and then on positive s. Set q=min l_i. The term from
replacing W by Y/2 recovers at least hq(δ+ΣΔ/2).

At v in Z enumerate bare degree b₀, marked degree j₀≥5 with total
6 through 13, and t₀≤b₀ pure neighbours. Impose its low or high
classification. When |Z|=1 require j₀=c. Put w=2b₀+j₀. Then
p_v≤b₀+j₀−t₀ and w_v≤w−2t₀. For each class take the maximum of

    t₀ max(0, max_{i:d>p}(b_i+z_i(b₀+j₀−t₀)−l_i(w−I_i(w−2t₀)/n)))
        − hq Δ(v)/2.

Summed with the class sizes this gives M', covering the b charges on
the single pure orientation and allowing each vertex's Δ credit once.

Finally for each of five pure classes (6–9,10,11,12,13) minimise over
its types the expression

    l_i(f−Y/2+I_i(W_A−36j')/n) + z_i A_i + t b_i + p g_i
       + hq(9−d)₊ − S(d−9)₊.

Write R_v for the minimum in the class of pure vertex v. Necessarily

    Σ_pure R_v + SX − aU' − (e+c)V − uL + hqδ₀ − M' ≤ 0.

[Stop.inc](Stop.inc) multiplies by 2n, uses h copies of the first
class and charges differences for the four exact large counts in
the joint search. It uses signed 64-bit prices. The verified sizes
(|price| below 200 million for input entries, |U'|,|L| below 10¹¹)
and factors at most 38 roots, 13 contacts and 2n≤58 keep the sums
inside that range. [Stop.audit](Stop.py) recomputes every generated
five-term form with Python integers and checks exact agreement.
