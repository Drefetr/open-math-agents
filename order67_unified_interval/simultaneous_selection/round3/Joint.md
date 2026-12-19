# One exterior population for both orientations

Use the original H₀=33 hypotheses of [RoundTwo](../transition/RoundTwo.md)
and the two orientations of [Transport](../../integration/Transport.md).
This is an additional necessary test on each paired row. It never infers
an upper bound on completed X from an original lower bound.

## One edited graph

Let i=(e₀−e)/2 and δ=c₀−c. On the side minimising the number of
positive edits, let P of the internal edits and q of the crossing
edits be positive. Write d and t for the two signed active debts
**before** completion. With z₀ original bare edges inside A we have

    d = D₀−2P−q,                 z₊ = z₀+P,
    t = D₀−2(i−P)−(δ−q),       z₋ = z₀+i−P.

Completion reduces d to D₊ and t to D₋. Each new internal bare edge
uses two units of this reduction. [Bare.py](Bare.py) starts from the
whole Transport interval for z₀. It applies the integer inequalities
of [Hall](../../hall/Order67HallStreams.md) to the original, each signed
host and each final host at its own e, z and active slack u=debt−e−cut.
Use the second pass only when z=0. For each final host try all internal
increments from zero through half the debt reduction rounded down and
intersect with the Pre range on 5a−e−u−2z. Every host has the same
critical union, internal minimum degree at least eight, a colourable
exterior and no safe fourteen-set by
[BeforeCompletion](../transition/BeforeCompletion.md). No single
displayed minimizer is used.

The retained mixed vertices have marked degrees (), (c) or (5,6)
according as n=0,1,2. In the last case they are adjacent. Fix this
order for three masks, recording original, final positive and final
reverse inactivity. Each final mask is a subset of the first. Every
other original inactive low must be promoted on both sides since a
completed pure vertex has degree at least six. The mask sizes on the
two sides are 67−a−H₊ and 67−a−H₋.

For each exterior vertex take just one original bare degree b₀, one
retained marked degree h, and x positive and y negative incident edits.
The original marked degree h₀=h+x+y cannot be one and b₀+h₀≤13.
The two signed bare degrees are b₀+x and b₀+y. For h=0 use the
[Canonical](../transition/Canonical.md) restriction x≤y whenever
h₀≤4 or y≤1. Original inactive vertices have b₀≤5. All other original
exterior vertices have b₀≥6. Completion may increase each bare degree
independently up to 13−h, subject to the mask classification. A
remaining inactive vertex on the positive side can contribute any
deficit from zero through 5−max(6−h,b₀+x), and similarly on reversal.
Intersect each sum of intervals with the corresponding Pre mask.
The original deficit is the exact sum of (5−b₀)₊, tested against
Open33. Thus the same original population and edit counts at each
position are used for both orientations.

Let p₊,p₋ count the respective signed bare contacts into A. They
come from a common p₀ at that vertex. Its largest possible value
in this relaxation is min(p₊,p₋,b₀). For this choice require the
two gains to be at most q and δ−q respectively. Also require the
two gains to be at most x and y respectively. For nonnegative crossing price
ρ subtract ρ times the sum of the two local gains. Refund ρδ
once, since the actual total is δ and choosing the largest p₀
can only reduce the charge.

## Summed comparison on the two signed hosts

Run the full deletion sum of [Zero](Zero.md) on **each signed host**.
The unchanged marked graph is colourable after each active deletion.
For a signed exterior vertex let b be its current bare degree, p,j its
bare and marked degrees to A, and w=2b+h. Write φ for the order-66
function loaded in Zero.py. The uncharged coefficient is

    −(a−p−j)φ(w) − pφ(w−2) − jφ(w−1).

For h=0 and p>0 subtract the payment

    2[(2(T₁₂(66−b)−T₁₂(65−b))−18)(a−p) + e+c + 8p + 2R].

Here R=0 through nine. For b=10,…,13 take the elementary bound
of [Layer](../transition/Layer.md). With z=17,8,3,0 respectively,
R is the positive part of 2(a−p) minus the minimum of
195−14b, a−p+z and (14−b)b+2z. This uses no completed rank bound.

To see why e+c is allowed, write the active width deficit as the
internal marked degree minus eight plus the marked crossing degree
plus twice the total degree slack. Drop the last term for this
payment. All internal marked edges out of A's p neighbours of the
pure root lead to active outsiders, giving the compensation 8p as
in Zero. Refund the omitted crossing degrees at those p neighbours.
An active with positive crossing degree has at most four bare
neighbours, so refunding 8c per host suffices after doubling.

At debt d the active deficit sum is K=2d−e−c. The active contribution
is at most

    −(a−1)(84a+58K) − 58(8a+e) − 116·2z₊.

Indeed every internal marked incidence costs at least 58 in the
deletion sum and every internal bare incidence at least 116.
Add λp at exterior vertices and subtract λ(5a−d−2z₊) once by exact
counting. Repeat on reversal. The total z term is now
−2(116−λ)(2z₀+i), so the least surviving z₀ gives an upper bound
for all prices used. For a pure root with p=0 subtract π and refund
8π per host at a≥27, or 13π at a=26. The safe-set proof of Zero
also works before completion. Including the refunds and crossing
price above, the sum of all terms must be nonnegative.

## Width and excess prices

For each price tuple (λ,g,π,ρ) in [Joint.py](Joint.py) use two tests.

1. Subtract ga times each exterior signed width. Each vertex satisfies
   w₊+w₋=2w₀. The combined active width is 2(18a+e+c−d−t). Thus
   add back at most ga times 2U−2(18a+e+c−d−t), where U is the
   original Layer width cap. Completing only among original highs
   preserves the triple and cannot decrease the width, so that cap
   applies here. A negative upper score is impossible.
2. Instead subtract 2ga times each signed (b−9)₊. By monotonicity of
   the bare degrees we may add back 2ga(X₊+X₋) using the completed
   values. Active vertices contribute zero and both mixed patterns
   have b≤8. Thus an upper bound M on the score before adding back
   gives X₊+X₋ ≥ ceil(−M/(2ga)).

The dynamic program retains the componentwise maximum of the ten
scores for each original deficit and pair of maximum final deficits.
It combines the labelled mixed positions with the remaining original
vertices. Of the 34−a inactive lows, those outside the original mask
become pure. Original highs outside the mixed positions also become pure. Test the width inequalities, take the largest required sum,
then the minimum over alternatives with identical masks. Different
prices may use different maximizing assignments. The masks do not
enforce common endpoints for every edited edge, exact realisation of
the original marked adjacency matrix, or a common maximizer across
all tests. This makes the output a superset of actual routes.
Finally intersect both completed X masks with their individual
floors, ceilings and the paired inequality. No lower bound on X₀
is derived from these final bounds.
