# Excluding 83 cross edges at 94 internal low edges

## Result

Let G be a K₄-free graph on 67 vertices with no safe fourteen-set, exactly 46
highs and a marked graph admitting no good red/blue colouring. Write L for the
21 lows and B for the 46 highs, let m be the number of edges of G[L] and E the
number of edges between L and B.

Then **m = 94 and E = 83 cannot occur**.

Combined with the earlier bounds, the 46-high case is now restricted by

    88 ≤ m ≤ 94,    77 ≤ E ≤ 273 − 2m.

The only remaining m = 94 cuts are E = 84 and E = 85. The 46-high case itself
remains open.

This note is a continuation of `Order67Exclude95.md` and
`Order67Exclude96.md`. It uses the same critical-core, marked-colouring,
partition-test and spoke-test inputs. The arithmetic contradiction is checked
by `Order67Exclude83.lean` (Lean 4.33.1, Mathlib).

## 1. Incidence quantities at m = 94, E = 83

For a low u, let d(u) be its degree inside L and t(u) its number of high
neighbours. Put d(u) = 8 + r(u) and let q(u) = 13 − d(u) − t(u) ≥ 0 be its
unused ambient degree allowance. Since every ambient degree is at most 13,

    8 ≤ d(u) ≤ 11,    t(u) ≤ 13 − d(u).

Write a, b, f, g for the numbers of lows of internal degrees 8, 9, 10, 11.
Then

    a + b + f + g = 21,    8a + 9b + 10f + 11g = 2m = 188,        (1)

and the total unused allowance is

    z = Σ_u q(u) = 273 − 2m − E = 273 − 188 − 83 = 2.               (2)

For a high y, let k(y) be its number of low neighbours and let p count the
exceptional highs: those with k(y) = 2 and both edges to their low neighbours
bare, with the two low neighbour sets disjoint. Let p₈₈ count exceptional highs
whose two low neighbours both have degree 8, and p₈₉ = p − p₈₈ the other
exceptional highs. By the partition test an exceptional pair has degree sum at
most 17, so these are the only two possible types.

From `Order67Exclude95.md`, with these definitions and at (m, E, z) =
(94, 83, 2), we have

    12a + 4b − 37 ≤ 3p,                                            (3)
    2p ≤ 5a + 4b.                                                  (4)

Inequality (3) is the specialised form of the main relationship (3) in that
note; (4) records that every exceptional high uses two incidences at lows of
degree 8 or 9, whose total capacities are at most 5a and 4b.

Finally, let D = Σ_v (w(v) − r(d(v))) and let

    U = Σ_v (5(c(v) − r(d(v))) − s(v)),

where v runs over L, w(v) is the number of low–low–high walks starting with
the root v, c(v) is the number of highs reached by N(v), s(v) is the number of
highs meeting N(v) at one vertex by a marked edge, and

    r(8)=29, r(9)=33, r(10)=38, r(11)=41.

The local surplus inequality of `Order67Exclude95.md`, summed over the 21 lows
and scaled by five, is

    420 + 20b ≤ 5D + 3U.                                           (5)

The walk-count upper bound is

    D + 8f + 19g ≤ 11a + 3b − 8z = 11a + 3b − 16.                  (6)

## 2. More than three exceptional highs per degree-eight low

We use the degree-eight uniqueness lemma of `Order67Exclude96.md`, Section 2:
if a degree-eight low u participates in a mixed (8,9) exceptional pair with a
degree-nine low, then u has no other exceptional partner.

First, (1) and the bounds (3), (4) imply

    3a < p.                                                        (7)

Indeed, (1) gives a = 1 + f + 2g, so if p ≤ 3a then (3) would give

    12a + 4b − 37 ≤ 9a, i.e. 3a + 4b ≤ 37.

Solving (1) together with 2p ≤ 5a + 4b leaves no nonnegative solution:
the check is the Lean theorem `p_gt_three_a`.

Now suppose every exceptional pair carries at most three exceptional highs.
Let U₈ be the set of degree-eight lows occurring in a mixed pair. By the
uniqueness lemma each vertex of U₈ has one partner and occurs in at most three
exceptional highs, so p₈₉ ≤ 3|U₈|. The degree-eight lows outside U₈ occur only
in (8,8) pairs; counting their degree-8 high incidences gives
2p₈₈ ≤ 5(a − |U₈|). Hence

    p = p₈₈ + p₈₉ ≤ (5/2)(a − |U₈|) + 3|U₈|
                   = (5/2)a + (1/2)|U₈| ≤ 3a,

contradicting (7). Therefore some exceptional pair {u, w} carries at least
four exceptional highs.

### Bundle lemma

If an exceptional pair {u, w} carries at least four exceptional highs, then
d(v) ≤ 10 for every v in L.

To see this, choose four highs Y attached to u and w. They are pairwise
nonadjacent, since an edge between two of them together with a bare edge to u
would form a triangle containing a bare edge. Let v be a low other than u, w.
The exceptional neighbourhoods of u and w are disjoint, so N(v) contains at
most one of {u, w}. Each high in Y has no low neighbour outside {u, w}. Hence

    (N(v) ∖ {u, w}) ∪ Y

is safe: it spans no triangle and contains no bare edge. Its size is at least
d(v) − 1 + 4 = d(v) + 3. Since a safe set has size at most 13, d(v) ≤ 10.
The endpoints u and w have degrees at most 8 and 9, so the claim holds for all
lows.

Consequently g = 0. Equations (1) now give

    f = a − 1,    b = 22 − 2a,    a + b + f = 21.                (8)

## 3. Refined high-side coverage

For a high y put

    q(y) = c(y) − s(y)/5,

where c(y) is the number of roots v in L whose low neighbourhood reaches y and
s(y) counts the roots where y meets N(v) in exactly one low vertex by a marked
edge. Summing over highs,

    5 Σ_y q(y) = U + 5 Σ_v r(d(v)).                               (9)

We claim:

* if y is nonexceptional, then q(y) ≤ 7k(y) + 3;
* if y is exceptional, then q(y) = d(u) + d(w), hence q(y) = 16 for a
  (8,8) high and q(y) = 17 for a (8,9) high.

For a nonexceptional high with k = k(y) low neighbours:

* k = 0: q = 0 ≤ 3.
* k = 1: c(y) ≤ 10, so q(y) ≤ c(y) ≤ 10 = 7k + 3.
* k = 2: write the two low neighbours as i, j. Then
  c(y) = |N(i) ∪ N(j)|. If i and j are nonadjacent and c(y) ≥ 18, then
  |N(i) ∩ N(j)| = d(i) + d(j) − c(y) ≤ 20 − 18 = 2 because d ≤ 10 after the
  bundle lemma. The splitting argument of `Order67Exclude96.md`, Section 4,
  then separates all but at most one low into two triangle-free classes of
  total size at least 20, contradicting the partition test. Thus either
  c(y) ≤ 17, giving q(y) ≤ c(y) ≤ 17, or i and j are adjacent. In the adjacent
  case both edges from y are marked (a bare edge would lie in the triangle
  yij). Therefore s(y) = 2c(y) − d(i) − d(j) ≥ 2c(y) − 20, and
  c(y) ≤ d(i)+d(j) ≤ 20 yields

      q(y) ≤ c(y) − (2c(y)−20)/5 = (3c(y)+20)/5 ≤ 16 < 17.

* k ≥ 3: c(y) ≤ 21 and s(y) ≥ 0, so q(y) ≤ 21 ≤ 7k + 3.

For an exceptional high, its low neighbours u, w have disjoint neighbourhoods
and its two incident edges are bare. A root v reaches y exactly when
v ∈ N(u) ∪ N(w), giving c(y) = d(u) + d(w), while s(y) = 0. The partition test
gives d(u)+d(w) ≤ 17, so the only possibilities are 8+8 and 8+9.

Summing over the 46 highs, the exceptional (8,8) highs save one unit relative
to 7k+3 = 17, while the (8,9) highs have q = 17 exactly. Using Σ_y k(y) = E,

    Σ_y q(y) ≤ 7E + 3·46 − p₈₈ = 7E + 138 − p₈₈.                  (10)

At E = 83 this gives Σ_y q(y) ≤ 719 − p₈₈, hence by (9)

    U + 5 Σ_v r(d(v)) ≤ 5·719 = 3595.                             (11)

The scaled-sum form (10), including the exact saving of five for each
exceptional (8,8) high, is formalised in `coverage_sum` in
`Order67Exclude83.lean`.

## 4. Arithmetic contradiction

Now g = 0 and (8) holds. Therefore

    Σ_v r(d(v)) = 29a + 33b + 38f = a + 688.                      (12)

The upper bound (6) becomes

    D ≤ 11a + 3b − 16 − 8f = 58 − 3a.                             (13)

The coverage bound (11) and (12) give

    U ≤ 5(719 − a − 688) = 155 − 5a.                              (14)

Combining (13), (14) and the local surplus inequality (5),

    420 + 20b ≤ 5D + 3U
             ≤ 5(58 − 3a) + 3(155 − 5a)
             = 755 − 30a.

Since b = 22 − 2a, this reads

    420 + 20(22 − 2a) ≤ 755 − 30a,
    860 − 40a ≤ 755 − 30a,
    105 ≤ 10a,

so a ≥ 11. From b = 22 − 2a ≥ 0 we also have a ≤ 11. Thus a = 11, b = 0,
f = 10. Inequality (3) gives

    12·11 + 0 − 37 = 95 ≤ 3p,  hence p ≥ 32,

whereas (4) gives

    2p ≤ 5·11 + 0 = 55,  hence p ≤ 27,

a contradiction.

Therefore m = 94, E = 83 is impossible.

## 5. What remains open

* At m = 94, only E = 84 (z = 1) and E = 85 (z = 0) remain.
* The cases m = 88, …, 93 remain.
* Thus the 46-high case is not yet excluded completely.

The formal companion `Order67Exclude83.lean` checks the linear arithmetic in
Sections 2–4:

* `p_gt_three_a` proves (7) from the degree equations and the incidence bounds;
* `exclude83_capped` proves the contradiction of Section 4 under g = 0;
* `coverage_sum` proves the scaled summation form (10), including the
  `p₈₈` deduction.

The graph reductions (critical core, partition test, spoke test, bundle lemma,
partition argument in the k = 2 coverage row and the double counts) remain
prose arguments as in the earlier notes.

## Dependencies

* `Order67Exclude95.md` / `Order67Exclude95.lean`: incidence inequalities,
  local surplus inequality and the main relationship (3).
* `Order67Exclude96.md` / `Order67Exclude96.lean`: degree-eight uniqueness
  lemma, partition test, spoke test and the k = 2 separation argument.
* `Order67FortySixIncidence.lean`: numerical demand table r(d).

## Reproduction

From the folder containing the Lean file:

    lake env lean Order67Exclude83.lean

with Lean 4.33.1 and Mathlib. The file uses only Mathlib's Finset summation
lemmas and omega.
