# The original eleven-heavy offers at 26 highs

Replayed against `a804bcf3bd88e7539cbc693576366c7effa9add3`. The region comments name a generator absent from this checkout. The accompanying script reads offers directly from 97 Lean region files. The nine-heavy family covers eight by checking every count from zero through nine. Across its 25 offers the maximum is −1,088,112 at X = 9 in region 18. The 34 ten-heavy offers have maximum −870,703 in region 28 at X = 10. The tables below use the 38 eleven-heavy offers. Run from the desired output directory with a complete baseline tree available.

```sh
python3 -B Order67G11ElevenSweep.py /path/to/baseline
```

## What changes at twelve

Write \(Z=\sum_{b<6}\max(0,d-10-t)\), where \(t\) counts high bare neighbours. For an offer with low and high bounds \(L,H'\), the expression tested for strict negativity is

\[
V(x,z)=41L+26H'+4\mu x(x-1)-\theta x-21c-8s-R-qz.
\]

Here \(c\) is the core price, \(s\) the outside price, \(R\) the scaled target, and \(q\) the Z rate. For colourable offers both core and outside prices vanish. Local rows do not change with \(x\). The explicit increment is \(8\mu x-\theta\). All values use the individual integer scales of the original certificates.

All 152 checks at \(8\le x\le11\) pass. At \(x=12\), regions 1, 2, 4–6, 8–10, 12, 13, 16, 18, 20, 23, 24, 33, 36 and 37 fail at their respective lower endpoints. The least positive value is 988,964 in region 1. The largest is 34,952,144 in region 20, the late middle-excess case for \(0\le Z<23\). This is exactly \(-500057+88\cdot238635+14452321\). In region 20 the separate low, middle and heavy maxima are 776,787,952, 296,767,766 and 296,762,925. Keeping them separate still leaves 34,894,052. Beyond eleven the signs are diagnostics. A nonnegative offer value does not establish that a graph exists.

**A conditional exclusion from the same arithmetic.** The original offers alone exclude \(H=26,X=12,Z\ge26\), conditional on the graph lemmas of the baseline. Use \(z=Z\) instead of the lower endpoint in Eleven.Covered and Eleven.ColourCovered. Their definitions require only \(z\le Z\) and Allowed at the actual \(Z\). The worst such value is −956,059 at \(Z=26\) in region 13. At \(Z=25\) it is +6,343,219 there. Lamp.width and colour_split already have the hypothesis \(X\le12\). The wrappers small_cases and of_checks pass \(X\le11\) through to these arguments, and the large-excess case does not require it. For \(X>12\), the small-excess and colourable structural bounds require further justification. This replay checks the arithmetic. It does not compile the graph proofs. In the baseline archive, Order67G11LampWidth imports Order67G11Five, which is missing, and Order67G11ElevenForkExtra starts with a namespace declaration without imports.

## Domains and outputs

The code uses the baseline helpers for link profiles, strong contacts, the triangle predecessor table and marked-incidence inequalities. It checks both 27 by 14 ledgers, 316 rate rows and all ordered pairs of rows per region. The raw missed-contact correction is \(10\) times the maximum applicable ten-root price at bare degree 11 and \(8\) times that price at 12, as in Frontier.endpointCharge. Each offer checks 6,800 ordinary rows and, for the 32 noncolourable offers, another 1,631 active rows, before splitting by the number of heavy bare neighbours. The colourable deletion term is affine in the received count so enumerating every value includes both endpoints. There are 41 lows and \(0\le Z\le123\). Exactly one schedule covers each of the 12 requirement groups at each integer Z, as selected by Eleven.Checks.

- `elevenSummary.csv` gives maxima and failure counts at each X.
- `elevenSweep.csv` gives all 722 region values at the indicated Z floor. Margin is \(-V\) and deficit is \(\max(0,V+1)\), the integer reduction needed for strict negativity. The split column replaces \(26H'\) by the exact separate local maxima weighted by \(26-X\) and \(X\).
- `elevenOffers.csv` records the prices, schedule, Z range and local maxima.
- `elevenExtrema.csv` includes all 640 class maximisers. In each example the columns \((f,d,b,k,t,y,r)\) mean active flag, ordinary degree, bare degree, retained link size, high bare neighbours, received count and heavy bare neighbours. Scores include the core and heavy offsets. Each example attains its own local maximum. They need not coexist in a graph.
- `elevenResidual.csv` restricts each failing region to those Z where its split bound remains nonnegative. Above twelve this is a diagnostic extrapolation of the same numerical offers.
