# Direct audit of degrees 10 to 12

[Large.cpp](Large.cpp) independently checks the large endpoints of
[H39-M126](README.md). It uses the digest-checked catalogue and the
same signed prices as the primary checker. It omits the early
`canDrop` rejection and computes the budgets for each retained set
directly. It uses the [short-link bound](../Step125.md) before a cut
search. No large-root signature table or optimiser enters.

Let L be the light positions, D their complement, q=|D| and J the
positions of link degree at least six. Try all subsets L of positions
of link degree at most four in ascending mask order. Skip q<2 and
q+|J| exceeding the exterior cap. Initialise the lower bound f on
large positions to |J|, raised to two for q=2 as in the main note.

Compute the signed corrections with the sum of the link degrees on L
and twice the number of edges on L. Upper-bound receipts from eights
and at most q−f nines, first allowing every supply. Then check supplies
by deleting a position and adjacent lights, or all its neighbours for
the stronger price at an eight. The remaining graph must be strong.
A negative upper bound finishes that mask at either step.

Otherwise explore each loss and the lights it reaches with a queue.
The root must disappear if the remaining link is not strong. Test
each subset K of D as the retained positions. With Z the missing
positions the loss test is

    d + 7|Z| − e(Z) + |D ∩ Z| + |J ∩ Z| ≤ 59.

Charge |D ∩ Z|+|J ∩ Z| to the exterior cap. Each retained i costs
at least w = 1 + max(|N(i) ∩ Z|, [i in J]), with w≤4. At eleven
add max(0,w−2). Count |J ∩ Z| plus one for each retained w≥2
as a lower bound on the large count. For each start minimise this
count over admissible K omitting it and passing the eleven-outside
test. Raise f to cover all these minima. Require f≤q and f+q within
the cap. Recompute receipts with the new f.

| d | Catalogue | Initial masks | After first price | After supply test | Reaching final price | Greatest upper bound |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 882 | 732,327 | 115,464 | 1,866 | 4 | −49 |
| 11 | 14,002 | 18,847,722 | 7,843,453 | 1,407,248 | 5,574 | −96 |
| 12 | 278,316 | 503,440,487 | 259,605,292 | 79,253,271 | 0 | −2 |

All 523,020,536 initial masks agree with the primary enumeration.
The maximum includes the upper bounds from early stops. Some of those
masks fail the primary checker's early rejection, so the maxima need
not coincide. At every degree both implementations give negative
bounds. The cut search fixes a vertex on one side. A cut with an
empty side is harmless after requiring at least ten edges.
