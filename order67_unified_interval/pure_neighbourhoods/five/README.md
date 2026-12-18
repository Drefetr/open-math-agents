# Simultaneous pure neighbourhoods, round two

The conclusions below are necessary conditions in the signed, saturated noncolourable branch of the [integration](../../integration/Proof.md). The imported population hypotheses come from [active contacts](../../active_contacts/Intersection.md). The new combinatorial proofs and exact finite checks do not constitute an end-to-end Lean proof. No value of H is excluded here.

## Selection and overlap

The [order-25 transfer](../../critical_transfer/RoundTwo.md) now excludes H=43 in this branch. Applying the [new simultaneous deletion prices](../../active_contacts/Stability.md) gives X≥72. We record the stronger consequences first and retain the order-24 table as a separate conditional result.

* [Weight](Weight.md) forces **six to eight independent contributors of combined degree at least 72**, rising to **75 at H=42**. If n≥28 there are eight directly by the Ramsey comparison. For n≤22 the bound is realised by a six or seven.
* The new X floors 75,74,73 at H=33,34,35 all exceed max(2H+2,H+33). Hence **Q≥57 at all three high counts** by [Trade](Trade.md).

* [Six](Six.md) upgrades the selection to six independent pure vertices of bare degree at least ten and **combined degree at least 66**. This gives 63 nonempty residuals. The number 66 is optimal using just its numerical hypotheses and the degree cap on the triangle-free graph of contributors.
* For every qualifying five (each degree at least ten, total at least 55), [FivePatterns](FivePatterns.md) proves that the union of the five open neighbourhoods has at least 29 positions. One can require **30 distinct positions at a maximum-weight five**. Thus for that choice the total multiplicity above one is at most Q−30, where Q is the maximum sum. There are also 206 maximal intersecting-family inequalities available for further tests.
* [Seven](Seven.md) and [Trade](Trade.md) give a dichotomy. Either Q≥57, or there are seven independent elevens, no thirteens, at most seven twelves, and X≤max(2n+2,n+33) for n contributors. In the second case there are 127 simultaneous residuals. The round-one inputs alone already force the first case at H=33,34.
* In the second case [SevenExchange](SevenExchange.md) gives five of degrees at least eleven with **31 distinct positions**. [Concentration](Concentration.md) proves the same union bound for some qualifying five whenever six independent contributors have total degree at least 73, or six independent vertices of degree at least eleven include four of degree at least twelve. In particular n=18 suffices, since the total shortfall from thirteen among the eighteen is at most 72−67=5.

## Active incidence at 42 highs

At H=42 the new order floor gives a=25. The ambient excess bound 30 in [Check.py](../Check.py) gives B≤(30−E)/2. The entries below are distinct active vertices reached, with no extra residual size assumption. They apply to every independent family of the given size among the contributors.

| E | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Five roots | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 6 | 7 |
| Six roots | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 11 |
| Seven roots | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 13 |

## Conditional active incidence at 43 highs

Let T be any independent family of t large pure roots. Put m=|Z_T| and let D count **distinct** active vertices reached by T. At H=43 the active union has order 24. The bounds below hold at any H with that order. They use [Boundary24](../../inactive_recurrence/Boundary24.md), [Caps](Caps.md) and [Nineteen](Nineteen.md).

| t | Extra condition | D at E=20 | D at E=22 | D at E=24 |
|---|---|---:|---:|---:|
| 5 | none | ≥5 | ≥5 | ≥6 |
| 5 | m≥20 | ≥5 | ≥6 | ≥7 |
| 6 | none | ≥9 | ≥10 | ≥10 |
| 6 | m≥16 | ≥9 | ≥10 | ≥11 |
| 7 | none | ≥11 | ≥12 | ≥12 |
| 7 | m≥13 | ≥11 | ≥12 | ≥13 |

For general a, let B bound the number of ambient bare edges in the active part of Z_T. One may always take the whole internal bare count, bounded by (AMBIENT[a]−E)/2 in [Check.py](../Check.py). Removing a vertex cover of those edges leaves a graph of triangle-free cap k=13−t. Every triangle-free subset left is safe in the ambient graph. No change of edge labels is made.

The upper bounds for the number of active vertices left in Z_T are 18+B, 14+max(0,B−1) and 12+max(0,B−1) at t=5,6,7. At five use also 17+B if B≥2, since 18+B vertices would leave eighteen without bare pairs in a residual of size at least twenty. When m exceeds 19,15,12 respectively, take also the bound 17+B,13+B,11+B respectively by the extension tests. Subtract from a to get the hits. Use a smaller vertex cover in place of B in the ordinary deletion estimate and in the extension tests. The single-edge improvements use the edge count.

## Reusing the cuts

[Interface](Interface.md) gives a matching at every vertex, the internal and external degree inequalities and the comparison on the exterior. [Membership.py](Membership.py) generates all 31, 63, 127 or 255 residual cuts on the same population vector. Its `violations` generator tests necessary conditions given the exact membership counts outside the roots, active subcounts, and a common upper bound on internal active bare edges. [FivePatterns.py](FivePatterns.py) also supplies the maximal families for any specified support. A passing pattern need not extend to a graph.

Replay from this directory with Python 3.10+ and a C++17 compiler with the GCC bit operations.

```bash
python3 -B Six.py
python3 -B Seven.py
python3 -B Weight.py
python3 -B FivePatterns.py
python3 -B Concentration.py
python3 -B Membership.py
g++ -std=c++17 -O3 Caps.cpp -o /tmp/check-caps
/tmp/check-caps
g++ -std=c++17 -O3 Nineteen.cpp -o /tmp/check-nineteen
/tmp/check-nineteen
```

The small-cap searches are self-contained. The transfer to the host also uses the project reductions, comparison colourability and Ramsey inputs described in the linked proofs. These files are additions in the Agent 3 directory. They do not change the previous price files or the integrated state counts.
