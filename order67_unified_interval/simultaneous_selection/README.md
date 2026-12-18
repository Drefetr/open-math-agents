# Order 67 · Simultaneous selections

**Status.** No complete exclusion of 33 highs. The original noncolourable
case has 514 remaining triples (a,e,D) in the tests here. The colourable
case at 33 remains open for the safe-set question. A good colouring
already supplies a triangle-free comparison for the Erdős comparison
problem. The interval 33–43 is the reported noncolourable frontier.

The hypotheses are an order-67 K₄-free graph with no safe fourteen-set
and the project inputs in Order67Lower33, including the critical graph
results, triangle-free edge floors, link and four-colouring catalogues.
These are computer-assisted deductions. The new integer checks and paper
arguments do not constitute an end-to-end Lean proof.

## Results at 33 original highs

A is the support of the union R of minimal marked obstructions, a its
order, E=2|E(R)|−8a, e the analogous excess of **all** marked edges on A,
D the sum over A of 5−b and X the sum over all vertices of (b−9)₊.
The number of inactive lows is 34−a. In the noncolourable case
$$
14\le E\le e\le24,\quad e\le D\le31,\quad X\ge37.
$$
D−e counts marked crossings plus total degree slack on A. Both E and e
are even. The a and D ranges are envelopes. Individual rows can be absent.

| e | a | Max D | Max D−e | Min X | Open triples |
|---:|---|---:|---:|---:|---:|
|14|25–27|28|14|37|45|
|16|25–31|29|13|41|92|
|18|25–34|30|12|43|114|
|20|24–34|30|10|48|98|
|22|24–33|31|9|53|93|
|24|24–32|31|7|57|72|

[Original33.csv](Original33.csv) retains every tested row after the
preliminary cap e≤46. It records the best individual X certificate and
the exclusion reasons. At e≤20 it splits on the absence of active vertices
of bare degree five. Accordingly there are 551 open rows out of 24,122,
representing 514 distinct triples. Open means only that these tests pass.

## Proof and replay order

1. [Upper33](upper/Upper33.md) proves e≤46. [Upper40](upper/Upper40.md)
   compares separate first choices including light and nine forced losses,
   and reverses contacts at pure and mixed roots. [Collapse](upper/Collapse.md)
   proves the existence of a common critical vertex through e=40 by
   comparing the lost sets from different first choices. This removes
   the isolated remaining family at 40, leaving e≤32.
2. [Triple](upper/Triple.md) uses three exterior selections after a
   certified single deletion. It combines these with a separate test for
   larger boundaries to remove 32,30,28,26. Individual cut coefficients
   then give D≤31. [Anchor](upper/Anchor.md) uses the low-anchor
   restriction on pure thirteens for the largest active orders.
3. [SmallSelection](SmallSelection.md) and [Reinsertion](Reinsertion.md)
   obtain the X and smaller-debt bounds. [Restarts](Restarts.md) explains
   why every pair of distinct active deletions now terminates, and which
   first deletions could still leave an obstruction. See [Strategies](Strategies.md)
   for a checked limitation of first-choice and pair width tests.
4. [Interval](Interval.md) separates original and high-count-preserving
   results through 43. The [colourable](colour/ColourSelection.md) argument
   gives X≥39 at 33 highs. A reduction at fixed H=33 gives at least 37
   pure excess in the noncolourable branch and 29 in the colourable branch.
5. [Selection](Selection.md) gives the independent critical edge-union
   recurrence, including the baseline m=22 and hypothetical m=25. With
   the embedded minimum order 24 and the 106-edge floor on order 24 the
   signed reduced X is at least 64 uniformly. Signing may increase H and X.
   [Bounds.csv](Bounds.csv) and [Reduced.csv](Reduced.csv) refer to this
   different host. The optional full replay gives all 631,775 states.

Run `sh replay.sh` in this directory with Python 3.10 or later, assertions
enabled, and g++ supporting C++17. No LP solver is needed. The earlier
catalogue and graph-theoretic inputs remain separate. For the full reduced
table run `python3 -B Select.py --all states.csv`. Use a fresh process per
checker as in the script, since the earlier column builders use module
state. For handoff see [Interface](Interface.md).

## Joining the inactive projection

[Open33.csv](Open33.csv) is the compact handoff. It uses the minimum X
over open choices of the bare-five indicator at each triple. All 514
triples also occur in the unreduced H=33 rows of the
[inactive projection](../inactive_recurrence/Projection.md). Run the
separate inactive replay for that input. Its defect and slack masks
and K envelopes are copied without imposing a common signed reduction.
E_values lists the even critical-union excesses allowed by strict density,
E≤e and the order-24 floor. A blank first_exception_p means every active
choice terminates. Otherwise the field gives possible values of the
selected induced degree minus eight for a continuing first choice.
The alternatives in each list are separated by vertical bars.

By [Restarts](Restarts.md), in 488 of the 514 remaining triples, every
critical witness has order at least 25. Only the 26 triples with a=24
need the order-24 branch. This is conditional on **original H=33**.
