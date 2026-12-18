# Active order 25 forces induced excess below 20

Assume the original noncolourable case with 33 highs and the inputs of
[Order24](Order24.md). If the active order is 25 then $e\le18$.
The following computation excludes the 26 entries in [Open33.csv](../Open33.csv)
with active order 25 and $e\ge20$. It uses no signing.

## Changes to the argument at order 24

Every minimal witness spans the 25 active vertices. Otherwise a witness
of order 24 already has excess at least 20 by
[Frontier](../../critical_transfer/Frontier.md), and the remaining
active vertex has at least eight internal marked neighbours. This would
give $e\ge28$. Thus every active deletion permits a good colouring,
which justifies the same high-root floor adjustment when the root has
exactly one active neighbour.

There are nine inactive lows. Drop both the inner degree cap of ten and
the bound on the number of tens. With no active neighbour at a high root
the remaining active population contains a vertex of internal marked degree
at least nine, since $e>0$. Use a further width loss of at least eighteen
in that case. Otherwise use the same high-root group rows. Include the
repeated low-contact refinement at all stages.

For $q=D-e\ge8$ only $(e,D)=(22,30),(22,31)$ remain.
The inequality $18a-2D+e>16a$ still holds, so Weight25 uses the
same two paired-degree inequalities as Weight24.

## Seeding the exterior triple

At $q\le7$ separate two alternatives. If a high has exterior marked
degree seven, start the exterior construction on that vertex together
with the nine inactive lows. The marked restriction on these ten vertices
has a proper four-colouring, giving a covering triple with zero surplus.
Count this high as inserted first. Its surplus is zero in place of the
upper bound $Q(7)=5$, even when some of its neighbours are later highs.
By [Order67Lower33, Sections 3 and 4](../../../order67_lower33/Order67Lower33.md),
each unit saved reduces the triple upper score by 102. This deduction
of 510 applies to the triple only. The legacy comparison is unchanged.
If no such high exists, discard the columns having that exterior degree
at a high and require the ordinary triple.

Use Width25 for $100W$ in both alternatives. Without a deduction it
gives $W<1366$, hence $W\le1364$. With the 510 deduction it gives
$W<1362$, hence $W\le1360$. The widths are even by the degree sum
formula. The no-seven case now contradicts Six25 at upper width 1364.
The case with a seven contradicts Roots25 at upper width 1360.

## Integer replay

Run `python3 -B Order25.py` alongside Order24.py. As there, each
family rounding allowance is included. For Width25 the numerator is
relative to the threshold displayed.

| Certificate | Cuts | Largest corrected numerator, scale $10^8$ |
|---|---:|---:|
| Width25, 1366 | 24 | −11,988,397,669 |
| Width25 with a seven, 1362 | 24 | −3,795,298,899 |
| Six25 | 24 | −29,509,865,504 |
| Roots25 | 24 | −36,375,732,270 |
| Weight25 | 2 | −35,509,756,101,525 |
