# Simultaneous selections and reversed contacts at 33 original highs

Use the hypotheses and notation of Upper33.md and the same published,
catalogue and critical-graph inputs. In the noncolourable case with 33
original highs, the induced internal excess e satisfies

    e ∈ {14,16,18,20,22,24,26,28,30,32,40}.

In particular the edge-union excess E is at most 40. The gap between 32
and 40 here applies to e only. There is no signing step. We complete only
between existing highs. At e=32 this replay leaves 14 profiles, all with
28≤T≤34 and 32≤D≤34. At e=40 it leaves 47 profiles with 28≤T≤34 and
40≤D≤48. Profiles33.csv records every tested triple (T,e,D) and the price
giving the smallest corrected numerator. An open row only passes this
particular relaxation. There are 1,388 such rows out of 20,248.

## Weigh the two sources of forced departures separately

A light has degree eight in the induced marked graph J on the active set A.
Each light designates all eight neighbours and each nine designates four
forcing neighbours using StrongerDeletion.md. Let the potential deletion x
have degree 8+q in J and bare degree 5−y. Among the vertices designating x
let l be lights and n be nines. Deletion of x leaves either no live support
or a loss of c≥1+l+n active vertices. The sum s of internal excess on the
lost vertices is at least q+n. This dependence on n is important even
when l+n is fixed.

First, for 5≤c≤10 the drop is at least 26. In the notation of Upper32.md,
Section 1, the lost induced graph has m edges on r lights and a=c−r others.
We improve the finite estimate to m≤4c+a−13 throughout this range. The
same Turán and light caps cover some pairs. For each remaining internal
edge count k of the others, Loss38.py forms the same records (p,Q,U,V)
there, with p the light degree plus twice the number of other neighbours
in the lost set. It checks one of 22 integer multipliers with K>0 and
nonnegative A,B,D satisfying for every possible record

    r(Kp−AQ−BU−DV) < 2K(4c+a−13+1−k).

There are 30 nontrivial checks. Since the three auxiliary sums are
nonpositive and ∑p=2(m−k), summation and integrality prove the estimate.
The drop 8c+2s−2m is at least 26 since s≥a.

Now take e=38. A surviving support has excess ≥14 and order ≥24. Since
T≤34, c≤10 and the previous bound forces c≤4. Thus continuation requires

    1+l+n ≤ c ≤ 4,     8c+2(q+n)−2⌊c²/3⌋ ≤ 24.

When x terminates, its weighted loss including the terminal constant is
at most 546+102y−58q as in Upper32.md. Test a bound K on this loss. If
every vertex fails to terminate within K, each vertex must either have
this last expression larger than K or pass the continuation test.

Choose multipliers A,B,C as in selection_cost. For fixed q let U(q) be
the largest possible charge of a failing candidate

    A l + B n − C(y−q) − 8A[q=0] − 4B[q=1].

The sum of the actual charges is −C(D−38), by counting the designations.
The upper bound using U is maximised over real populations of mass T and
moment 38 at a population on at most two q values. Indeed, any three
positive masses can be perturbed in both directions preserving both sums.
The replay tests the strict contradiction for each pair by cross
multiplication. It uses this second selection only at T=28 and 34. For
example at T=28,D=38 the choice (K,A,B,C)=(800,5,6,26) succeeds.
The original loss and this alternative bound hold independently on the
same input. We take their minimum, allowing different deleted vertices
and terminal graphs.

## Reversed contacts for pure and mixed highs

Write r_y and a_y for the bare and marked contacts of y into A. Use
the raw incoming contact units and basic capped floor L of the prior
contact argument. Between a root v and outsider x the raw amount is
2B(v,x)+U(v,x), where B counts bare edges from x into the neighbourhood
of v and U counts nonisolated common neighbours. The sum of the raw
upper bounds at active roots, less their L, dominates all clipping losses
above four there.

For a high x write g_x=4(66−d_x)−L_x. The reverse deficits below four
from x to active outsiders sum to at most g_x. Subtracting the reverse
raw amount from the forward one cancels U and all double-bare paths.
A path with one bare edge has nonadjacent endpoints. Thus clipping at
active roots toward x is at least

    max(0, 2∑_{y bare to x} a_y − 2∑_{y marked to x} r_y − g_x).

This extends the pure-root clipping estimate of Agent 4 to mixed highs.
Use r_y≤b_y−t_y with t_y counting high bare neighbours, and a_y≥8 for
active y. The negative marked term may be pulled outside the maximum.

For pure x of bare degree b≥11 use the earlier zero and private bounds
of the pure-root argument in Order67G11LowerFrontier.md. At most
z=(8,3,0) outsiders for b=(11,12,13) have no bare contact into N(x).
The reverse deficit from x to active outsiders is at most twice
34−r_x+z. It is also at most

    2((14−b)(b−r_x)+2z) + 2∑_{y in N(x)∩A}(b_y−t_y).

Indeed each nonactive anchor has at most 14−b private outsiders and an
active anchor y has at most b_y−t_y active bare neighbours. Use the
minimum of g_x and these two bounds, allowing the final edge sum
outside both the minimum and the positive part. This gives row cl,0.

For row cl,1 only at pure twelves and thirteens, remove the positive
part and strengthen 8 on each active neighbour y to
13−b_y−(13−b_y−a_y). Charge the correction 13−b_y−a_y≥0 at all t_y
high bare incidences of each active y. Both rows follow separately.

## Verification

Run the following from this directory, with Python assertions enabled
and g++ supporting C++17.

    python3 -B Upper33.py
    python3 -B Upper40.py

The first step gives e≤46. The second reuses the exact weighted comparison
and contact systems and includes the summed high-root row of Upper32.md
with 33 highs. The per-vector upper bound on e in CASES controls the
number of additional deletions in that row. Each actual triple uses
exactly its own cut column with mass one. Thus the verifier takes that
column's signed residual, applying the usual positive rounding allowances
only to the remaining families. Every price is checked with integers.
Different triples can use different vectors. A strictly negative numerator
excludes the triple. At e = 34, 36, 38, 42, 44, 46 the largest corrected
numerators at scale 100000000 are respectively −6392255274, −13833043489,
−5015503792, −83574596731, −93963552086 and −214827503794. These results
are computer-assisted, with no new claim about the colourable branch.
