# Degree saturation at 46 highs (partial saturation-branch notes)

This note records intermediate results toward excluding `m = 94`, `E = 84, 85`.
It does **not** complete `m ≤ 93`; incomplete branches are listed in Section 3.

## 1. Saturation identities at E = 85

At `m = 94`, writing `a,b,f,g` for the numbers of lows of internal degree
`8,9,10,11`,

    a + b + f + g = 21,  8a + 9b + 10f + 11g = 188,
    a = 1 + f + 2g,  b = 20 - 2f - 3g.

At `E = 85` (`z = 0`) every low has ambient degree `13`, so

    t(u) = 13 - d(u),
    w(v) = 13 d(v) - Σ_{u ∈ N_L(v)} d(u)
         = 5 d(v) - Σ_{u ∈ N_L(v)} (d(u) - 8).

Put `e(v) = w(v) - w_min(d(v))` with minima `30,35,39,49` for degrees
`8,9,10,11`.  The local private-group test gives minimum local slack tables:

    d=8:  e=0 1 2 3 4 5 6 ...   slack 0 5 10 0 5 10 15 ...
    d=9:  e=0 1 2 3 4 5 6 ...   slack 0 5 10 15 5 10 15 ...
    d=10: e=0 1 2 3 4 5 6 ...   slack 0 5 10 15 20 25 15 ...

For `g=0`, `Σ_v e(v) = 31 - a`.

If the loss inequality is tight, every low-high edge is bare, every
nonexceptional high has either one bare low edge or two bare low edges sharing
exactly one common low neighbour, and every root attains the local minimum
slack shown above.

## 2. Verified elimination of the tight E = 85 branch

A capped root (excess at least 3 for degree 8, at least 4 for degree 9, at
least 6 for degree 10) has private-group cap 25/29/31 and all capped private
groups have size at least 3 except one/two upgraded groups of size 4.

* A capped root has at least `e-2` (degree 8) or `e-1` (degree 9,10)
  degree-eight neighbours, each forcing a degree-eight pair endpoint.
* Degree-ten pair endpoints at a capped root are at most the cap slack
  `e-threshold`; at an uncapped low-excess root they consume one of its `e`
  pair highs.

`check_saturation_dp.py` exhausts all integer minimum-slack excess
distributions at `z=0`.  The degree-ten capacity bound is at most 3 for every
`a`; it contradicts the forced `3f-7` degree-ten pair endpoints for all
`a ≥ 5`.  For `a ≤ 4` the forced degree-eight endpoint bound contradicts the
available degree-eight pair edges for `a=1,2,3`, and for `a=4` reduces to
`p=5, p₈₉=5` as the sole residual tight configuration.

## 3. Unfinished branches

The full exclusion of `m=94` is not established. Remaining cases:

* `E=85` with strict loss/coverage inequality (marked low-high contacts or
  non-minimal local slack), and the tight residual `a=4, p=5, p₈₉=5`;
* `E=84` (`z=1`).

Missing structural input: a direct saturation argument forcing loss tightness
(or counting marked contacts/non-minimal slack), plus the one-shrunk-low
analogue at `z=1`.

## 4. Order-16 Ramsey graph check (private groups)

The order-16 catalogue r36_16.g6 (2576 graphs, SHA-256 F362712FDC07D419AF1F090754330287973018DE58D2A18766776CF167AE589B) was checked with check_order16.go. Single compatible private groups have maximum size 5: r=5 occurs on 70 graphs, while r=6 and r=7 are impossible on all 2576 graphs. Compatibility of two size-5 groups (including a repeated pattern) fails on all 2576 graphs (check_order16_compat.go, r1=5,r2=5: zero graphs with a compatible pair or self-compatible pattern). Thus order-16 permits isolated size-5 private groups, but never two compatible size-5 groups.
