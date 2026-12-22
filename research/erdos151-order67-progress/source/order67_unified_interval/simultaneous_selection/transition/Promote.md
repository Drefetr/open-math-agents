# Promotion costs on a fixed minimum signing

Use [Canonical](Canonical.md), [SmallCut](SmallCut.md) and
[Eleven](Eleven.md). Start at 33 original highs with 25≤a≤34.
Choose a minimum-positive signing on the fixed changed edge set, and
complete its diameter. Keep all three hosts separate. Let e,D,m
refer to the signed host **before completion**, with m≤11. The final
host has H highs and r=67−a−H inactive lows. Write t₀ for the total
5−b₀ over the 34−a originally inactive lows and t₁ for the total
5−b₁ over the r final inactive lows.

In particular **m=8 forces r=1**. Exactly one exterior vertex is
mixed and its eight marked edges prevent promotion. Every other
exterior vertex must be high by the pure degree floor after completion.
The same conclusion holds for any single exterior star of size 9–11.
The two-vertex case with seven and four crossing edges at m=11
requires r≥1 because its first vertex has marked degree eight.

## Local transitions

Use b₀,h₀ for original bare and marked degrees. Write p,n for positive
and negative incidences in the signing. Write j for bare incidences
inserted at this vertex by completion. The exact identities are

    h = h₀−p−n,   b = b₀+p,   b₁ = b+j.

Enumerate all nonnegative choices with b₀+h₀≤13, h₀≠1 and
6≤b₁+h≤13. For a signed pure vertex require p≤n if n≤1 or h₀≤4
by the local reorientations in Canonical. The code retains the full
seven-entry list (b₀,h₀,p,n,b₁,h,j) in the generator atoms.
No assumption of a minimum signed degree is made before completion.

For each entry in the small-cut table, assign each mixed vertex either
to the original highs or to the original inactive lows. Their ordered
lists of retained marked degrees are PATTERNS in Promote.py. Fill all
remaining original inactive places with pure transitions. An original
high not assigned a mixed role is pure. The key increments are

    [b₀≤5],   [b₁≤5],   (5−b₀)₊,   (5−b₁)₊.

Add the keys, matching the first two totals to 34−a and r. Thus exactly
H−33 vertices are promoted. The last two totals are t₀ and t₁.
A missing key is impossible. At each key compute each objective's
extremum separately, since objectives and keys are additive. This is
exact for the listed local constraints. There is no claim of a common
optimizer or edge realization. Omitting originally high pure vertices
only weakens the lower bounds on nonnegative incidence counts.

## Scores and negative incidences

Let w=2b+h, and let P(w) be the balanced penalty from Select.py.
The column score is

    q = 29w−P(w)−44(b₁−9)₊−534[b₀≥6].

An omitted high pure vertex has q≤0, verified at b₁=b by monotonicity.
Let C be the maximum summed q. For L the simultaneous selection loss
of BeforeCompletion at a,E,D, the final excess X₁ satisfies

    44X₁ ≥ 29·1336−L−522a+29(2D−e−m)−534·33−C.

Indeed the active score before completion is 522a−29(2D−e−m),
using inherited marked degrees. The balanced penalty vanishes there.

For the second score put z=1 on an originally inactive vertex reaching
signed pure eleven, and zero elsewhere. Such a vertex has p≥6 and
n=2, so it has a retained chord joining a positive and negative
neighbour by Canonical. Charge its negative incidence at that mixed
neighbour. These incidences are distinct. At active vertices at most
D−e−m are available, since this is the total active signed degree
slack. Thus C can be replaced by the smaller of itself and

    max Σ(q−4z+4n[h>0]) + 4(D−e−m).

This gives a further slack bound. If there are c mixed exterior
vertices, the signed degree slack summed over O is at least
3·max(0,34−a−c)−(D−e−m). Every originally inactive pure vertex
has b≤11. Its shortfall from a slack of three is at most z, and mixed
exterior vertices pay for their own charged incidences by degree slack.
For m=0 this bound holds just on the original inactive lows.

## Replay

Run `python3 -B Promote.py` or add `--write` to regenerate Promote.csv.
There are 16,395 keys. The score and chord_score columns are maxima.
The other cost columns are minima. Pure slack counts signed degree
slack on the original inactive vertices that became or stayed pure.
Other costs include every original inactive low and every mixed
original high. All are vertex incidences, so an edit touching two
included vertices counts twice. For example at a=25, m=t₀=t₁=0
the score maxima are 4806 and 4770, the pure slack minimum is 18,
and the bare gain minimum is nine. At D=e the chord charge raises
the pure slack requirement to 27.
