# Original and high-count-preserving estimates across the interval

There are three different meanings of a lower bound on bare excess.

1. X is the sum of (b−9)₊ in the original graph. A contributor may have
   marked edges.
2. Y is the sum of (b−9)₊ at pure vertices in a host obtained by the
   high-count-preserving reduction of colour/PureReduction.md.
   This is an existence statement at the original H.
3. In Selection.md signing is unrestricted and H may increase. Then
   every contributor is pure. X in that table refers to the new H.

Here are the first two estimates. The last two rows use the separate
colourable argument. A zero records only the trivial bound.

| Host and quantity | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Noncolourable, original X |37|31|27|22|17|14|11|8|6|3|13|
| Noncolourable, fixed H reduced Y |37|31|27|22|18|15|13|11|12|18|25|
| Colourable, original X |39|37|34|32|29|27|24|22|19|16|14|
| Colourable, fixed H reduced Y |29|24|20|16|12|7|3|0|0|0|0|

## Proof for the noncolourable rows

Use the embedded minimum critical order 24 from critical_transfer.
Repeat the contact cap from upper/Upper33 at each H, with a≤67−H.
The corrected numerator bounds 1000(e−62) in units of 10⁻⁸. Its even
floor gives the preliminary e_cap in Interval.csv. In particular every
case is covered by the earlier loss table through 102. If a=24 then
every witness spans A and has ≥106 edges by critical_transfer/Frontier.
The ambient induced graph has at most 109 edges by the checkpoint-02
bound in critical_transfer/Order24. Thus use 20≤e≤26 in this case.
The final two scores do not use the other endpoint exclusions.

For both estimates use the legacy and reinsertion rows of Reinsertion.md
and the two reversed-contact bounds of upper/Upper40. The 34 in the
pure clipping estimate is an upper bound on a throughout the interval.
All rows use this H and 67−H lows. For e≤40 apply upper/Collapse to
both deletion constructions. In the notation there, y−p ≤ D−e for
every vertex. The cost including the terminal loss of a terminating
choice is at most
$$
546+102y-58p\le \min(1056,766+102(D-e)).
$$
Either choice can also use the original L. Taking the smaller cost in
each score is valid independently.

For the original X use completion among existing highs only. The old
and reinsertion rows gain at least 132 and 40·132 per added endpoint
as shown in Reinsertion.md. The integer check on their joint price pays
for the entire potential change in X. This is why the price on the first
objective can be used before completion.

For the fixed-H result first perform the high-link reduction, then
complete among existing highs. Each affected high link of degree two
through four is bipartite. In the final graph at least two marked
neighbours of each such vertex must have bare degree five. These
neighbours are inactive since an active with b=5 needs all eight
available marked incidences in A. Thus h−a_v≥2 there, and the count
of neighbours in the reinsertion set is at most h−2. The block row
requires at least twice as many marked high to inactive-five edges as
there are such high centres. Count only pure vertices in the objective.
The whole critical witness family survives, even if other marked edges
or D change. No equality between the two input profiles was imposed.
At H=43 no inactive lows remain, so the small bipartite high links are
eliminated completely.

## Replay

Run the earlier upper, small-selection and colour checks, then
`python3 -B Interval.py`. Each of 33 integer vectors in IntervalPrices.json
is checked against all its columns with the earlier family multiplicity
bounds. The two final numerators are upper bounds for −1000 times the
respective objectives in units of 10⁻⁸. Interval.csv records the rounding
and also evaluates the two inequalities from colour/. The stronger
individual 33-high estimates use the additional CSV intersection in
Frontier.py.
