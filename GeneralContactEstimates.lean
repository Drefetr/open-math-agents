import Mathlib
import Order67Reduction

/-! # Parametric contact estimates

This module isolates the arithmetic part of the contact estimates used in the
order-67 proof and packages the missing general incidence/price inputs as
explicit data.

The order-67 inequalities are

* `W + 2 * D ≤ 1206 + e + 2 * X`;
* `26 * X + 17 * D ≤ 2856`.

The corrected parametrisation uses the safe-set cap `C = H N - 1` everywhere:

* `D = ∑_active (C - 8 - b)`;
* `X = ∑_inactive max(0, d - (C - 4))`;
* `E = ∑_active (markedDegree - 8)` (full ambient marked excess on the active set).

The width identity is `W + 2 * D ≤ (2 * C - 8) * N + E + 2 * X`.  If `e` is
the induced marked excess, the crossing-mark term must be retained explicitly:
`E = e + crossing`, so the induced form has `e + crossing` on the right.
At `C = 13` (`N = 67`, `H 67 = 14`) this is `W + 2 * D ≤ 1206 + E + 2 * X`.

The contact inequality is *not* a consequence of its variables alone.  For
example, `X = 1000, D = 0` refutes the unconstrained `N = 67` inequality.  The
parametric statement is therefore conditional on a `ContactPriceCertificate`:
a vertex-indexed nonnegative decomposition of `X` and `D` together with local
integer price bounds summing to `contactRhs N`.  This is the aggregated form of
the dual price certificate in `order67_lean/master/ExcessDebt34.lean` and
`CapPrice34.lean`.  Discharging the existence of this certificate from a
general graph/contact incidence theory remains the open obligation.

The remaining lemmas establish the corrected cap-based arithmetic identities
and the exact `N = 67` specializations under `H 67 = 14`.  Since the safe-set
cap `C = H N - 1` need not track `N / 4` beyond order 67, the former
provisional `N / 4`-based finite-base and tail arithmetic lemmas for
`contactCoeffD`, `contactRhs`, and `maxExcessPerVertex` were retired.
-/

namespace Erdos151.GeneralContactEstimates

/-- Actual safe-set cardinality cap `C = H N - 1`: a safe set has at most
`C` vertices (so that colourability forces a safe set of size `H N`).  For
`N = 67` and `H 67 = 14` this is `13`, matching the order-67 safe-set cap. -/
noncomputable def safeSetCap (N : ℕ) : ℕ := Erdos151.H N - 1

/-- The degree cap is the actual safe-set cap `C = H N - 1`: the safe-set
neighbourhood of a vertex has at most `C` vertices. -/
noncomputable def degreeCap (N : ℕ) : ℕ := safeSetCap N

/-- The cap-derived width coefficient `2 * C - 8`.  At `C = 13` this is `18`. -/
noncomputable def capWidthCoeff (N : ℕ) : ℤ :=
  2 * (safeSetCap N : ℤ) - 8

/-- Width base `(2 * C - 8) * N`.  At `N = 67` and `C = 13` this is
`18 * 67 = 1206`. -/
noncomputable def widthBase (N : ℕ) : ℤ := capWidthCoeff N * (N : ℤ)

/-- High-degree threshold derived from the actual safe-set cap.  Since a
minimal witness has minimum degree at least `8`, an active vertex has bare
degree at most `safeSetCap N - 8 = H N - 9`; hence `H N - 8` is the first
high bare degree.  When `H 67 = 14` this is `6`, matching the order-67
high-degree threshold. -/
noncomputable def highDegreeThreshold (N : ℕ) : ℕ := Erdos151.H N - 8

/-- High-count exclusion threshold derived from the actual safe-set cap and
the contact-debt coefficient `safeSetCap N + 4`.  It replaces the provisional
`N / 4 + 1` coefficient by the cap-derived one; when `H 67 = 14` it gives
`67 - 2 * (13 + 4) = 33`, matching the order-67 excluded range. -/
noncomputable def highCountThreshold (N : ℕ) : ℕ :=
  N - 2 * (safeSetCap N + 4)

/-- Contact coefficient for the pure excess `X`, derived from the safe-set
cap `C = H N - 1`: `2 * C`.  Equals `26` when `N = 67` and `H 67 = 14`. -/
noncomputable def contactCoeffX (N : ℕ) : ℕ := 2 * safeSetCap N

/-- Individual witness floor `2 * C + 2`, the late-region order floor derived
from the safe-set cap.  For `N = 67` and `H 67 = 14` this is `28`. -/
noncomputable def individualWitnessFloor (N : ℕ) : ℕ :=
  2 * safeSetCap N + 2

/-- Contact coefficient for the debt `D`, derived from the safe-set cap
`C = H N - 1`: `C + 4`.  At `N = 67` and `H 67 = 14` this is `17`. -/
noncomputable def contactCoeffD (N : ℕ) : ℕ := safeSetCap N + 4

/-- Right-hand side of the contact inequality, derived from the same
safe-set cap `C = H N - 1`:
`(N + 1) * (N - 2 * C + 1)`.  At `N = 67` and `C = 13` this is
`68 * 42 = 2856`. -/
noncomputable def contactRhs (N : ℕ) : ℕ :=
  (N + 1) * (N - 2 * safeSetCap N + 1)

/-- Maximum pure excess of one vertex: under the safe-set cap `C`, an inactive
vertex has degree at most `C` and `X` thresholds at `C - 4`, so the local
excess is at most `4`. -/
def maxExcessPerVertex (_N : ℕ) : ℤ := 4

/-- Maximum debt contribution of one vertex: under the safe-set cap `C`, the
unclipped debt term `C - 8 - b` is at most `C - 8` (and can be negative if the
active marked-degree lower bound is not imposed). -/
noncomputable def maxDebtPerVertex (N : ℕ) : ℤ :=
  max 0 ((safeSetCap N : ℤ) - 8)

/-- Data needed for the parametric width-contact estimate.

The identity uses the safe-set cap `C = safeSetCap N`:
`W + 2 * D ≤ (2 * C - 8) * N + E + 2 * X`.
Here `E` is the full ambient marked excess on the active set; when one uses
the induced marked excess `e`, one must add the crossing-mark term explicitly
(`E = e + crossing`).  The field `nonactiveWidthSum_le` is the per-vertex
bound that a nonactive vertex of degree `d` contributes at most
`(2 * C - 8) + 2 * max(0, d - (C - 4))`. -/
structure WidthIncidence (N : ℕ) (W D E X : ℤ) where
  activeOrder : ℤ
  nonactiveWidthSum : ℤ
  activeOrder_le : activeOrder ≤ (N : ℤ)
  nonactiveWidthSum_le :
    nonactiveWidthSum ≤
      capWidthCoeff N * ((N : ℤ) - activeOrder) + 2 * X
  mass_identity :
    W + 2 * D ≤ E + capWidthCoeff N * activeOrder + nonactiveWidthSum

/-- Vertex-indexed price certificate for the contact inequality.

`excessAt` and `debtAt` are the local pure-excess and debt contributions.
The nonnegativity and pointwise degree-cap bounds are the incidence input; the
local price inequalities and their total budget are the dual contact-price
input. -/
structure ContactPriceCertificate (N : ℕ) (X D : ℤ) where
  excessAt : Fin N → ℤ
  debtAt : Fin N → ℤ
  budgetAt : Fin N → ℤ
  excess_sum : (∑ v, excessAt v) = X
  debt_sum : (∑ v, debtAt v) = D
  excess_nonneg : ∀ v, 0 ≤ excessAt v
  debt_nonneg : ∀ v, 0 ≤ debtAt v
  budget_nonneg : ∀ v, 0 ≤ budgetAt v
  excess_le : ∀ v, excessAt v ≤ maxExcessPerVertex N
  debt_le : ∀ v, debtAt v ≤ maxDebtPerVertex N
  local_price : ∀ v,
    (contactCoeffX N : ℤ) * excessAt v + (contactCoeffD N : ℤ) * debtAt v ≤
      budgetAt v
  budget_total : (∑ v, budgetAt v) ≤ (contactRhs N : ℤ)

/-- Parametric width-contact inequality, conditional on the incidence mass
identity and the nonactive pure-excess bound:
`W + 2 * D ≤ (2 * C - 8) * N + E + 2 * X`. -/
theorem width_contact_inequality (N : ℕ) (_hn : 67 ≤ N) (W D E X : ℤ)
    (inc : WidthIncidence N W D E X) :
    W + 2 * D ≤ widthBase N + E + 2 * X := by
  have hmul :
      capWidthCoeff N * ((N : ℤ) - inc.activeOrder) =
        capWidthCoeff N * (N : ℤ) - capWidthCoeff N * inc.activeOrder := by
    ring
  calc
    W + 2 * D ≤ E + capWidthCoeff N * inc.activeOrder +
        inc.nonactiveWidthSum := inc.mass_identity
    _ ≤ E + capWidthCoeff N * inc.activeOrder +
        (capWidthCoeff N * ((N : ℤ) - inc.activeOrder) + 2 * X) :=
      add_le_add (le_refl _) inc.nonactiveWidthSum_le
    _ = widthBase N + E + 2 * X := by
      unfold widthBase
      rw [hmul]
      ring

/-- Parametric contact inequality, conditional on a vertex-indexed dual
contact-price certificate. -/
theorem contact_inequality (N : ℕ) (_hn : 67 ≤ N) (X D : ℤ)
    (cert : ContactPriceCertificate N X D) :
    (contactCoeffX N : ℤ) * X + (contactCoeffD N : ℤ) * D ≤
      (contactRhs N : ℤ) := by
  have hlocal :
      (∑ v, ((contactCoeffX N : ℤ) * cert.excessAt v +
          (contactCoeffD N : ℤ) * cert.debtAt v)) ≤
        ∑ v, cert.budgetAt v := by
    exact Finset.sum_le_sum fun v _ => cert.local_price v
  have hXmul :
      (contactCoeffX N : ℤ) * X =
        ∑ v, (contactCoeffX N : ℤ) * cert.excessAt v := by
    calc
      (contactCoeffX N : ℤ) * X
          = (contactCoeffX N : ℤ) * (∑ v, cert.excessAt v) :=
            congrArg (fun z => (contactCoeffX N : ℤ) * z)
              cert.excess_sum.symm
      _ = ∑ v, (contactCoeffX N : ℤ) * cert.excessAt v :=
            Finset.mul_sum _ _ _
  have hDmul :
      (contactCoeffD N : ℤ) * D =
        ∑ v, (contactCoeffD N : ℤ) * cert.debtAt v := by
    calc
      (contactCoeffD N : ℤ) * D
          = (contactCoeffD N : ℤ) * (∑ v, cert.debtAt v) :=
            congrArg (fun z => (contactCoeffD N : ℤ) * z)
              cert.debt_sum.symm
      _ = ∑ v, (contactCoeffD N : ℤ) * cert.debtAt v :=
            Finset.mul_sum _ _ _
  have hsum :
      (contactCoeffX N : ℤ) * X + (contactCoeffD N : ℤ) * D =
        ∑ v, ((contactCoeffX N : ℤ) * cert.excessAt v +
          (contactCoeffD N : ℤ) * cert.debtAt v) := by
    rw [hXmul, hDmul, ← Finset.sum_add_distrib]
  calc
    (contactCoeffX N : ℤ) * X + (contactCoeffD N : ℤ) * D
        = ∑ v, ((contactCoeffX N : ℤ) * cert.excessAt v +
            (contactCoeffD N : ℤ) * cert.debtAt v) := hsum
    _ ≤ ∑ v, cert.budgetAt v := hlocal
    _ ≤ (contactRhs N : ℤ) := cert.budget_total

/-- The unconstrained width-contact statement is false: the variables are
genuine graph quantities, not arbitrary integers. -/
theorem width_contact_inequality_unconditional_false
    (hC : safeSetCap 67 = 13) :
    ¬ (∀ W D E X : ℤ,
      W + 2 * D ≤ widthBase 67 + E + 2 * X) := by
  intro h
  have hbad := h 0 0 0 (-1000)
  norm_num [widthBase, capWidthCoeff, hC] at hbad

/-- The unconstrained contact statement is false without incidence
hypotheses. -/
theorem contact_inequality_unconditional_false
    (hC : safeSetCap 67 = 13) :
    ¬ (∀ X D : ℤ,
      (contactCoeffX 67 : ℤ) * X + (contactCoeffD 67 : ℤ) * D ≤
        (contactRhs 67 : ℤ)) := by
  intro h
  have hbad := h 1000 0
  norm_num [contactCoeffX, contactCoeffD, contactRhs, hC] at hbad

/-- Basic positivity of the coefficients under a positive safe-set cap. -/
theorem coefficients_pos (N : ℕ) (hC : 0 < safeSetCap N) :
    0 < contactCoeffX N ∧ 0 < contactCoeffD N := by
  constructor
  · simp [contactCoeffX]
    omega
  · simp [contactCoeffD]

/-- Exact safe-set cap at order 67 when `H 67 = 14`. -/
theorem safeSetCap_at_67 (hH : Erdos151.H 67 = 14) :
    safeSetCap 67 = 13 := by
  unfold safeSetCap
  omega

/-- The derived constants agree with the order-67 values when `H 67 = 14`. -/
theorem constants_at_67 (hH : Erdos151.H 67 = 14) :
    widthBase 67 = 1206 ∧ contactCoeffX 67 = 26 ∧
      contactCoeffD 67 = 17 ∧ contactRhs 67 = 2856 := by
  have hC := safeSetCap_at_67 hH
  unfold widthBase capWidthCoeff contactCoeffX contactCoeffD contactRhs
  simp [hC]

/-- At order `67` the degree cap and its contact coefficient have the exact
order-67 values when `H 67 = 14`. -/
theorem degreeCap_and_coeff_at_67 (hH : Erdos151.H 67 = 14) :
    degreeCap 67 = 13 ∧ contactCoeffD 67 = degreeCap 67 + 4 := by
  have hC := safeSetCap_at_67 hH
  constructor <;> simp [degreeCap, contactCoeffD, hC]

/-- `contactCoeffD` is exactly the safe-set cap plus four. -/
theorem contactCoeffD_eq_safeSetCap_add_four (N : ℕ) :
    contactCoeffD N = safeSetCap N + 4 := rfl

/-- `contactCoeffD` is the degree cap plus four. -/
theorem contactCoeffD_eq_degreeCap_add_four (N : ℕ) :
    contactCoeffD N = degreeCap N + 4 := rfl

/-- `contactCoeffX` is exactly twice the safe-set cap. -/
theorem contactCoeffX_eq_two_safeSetCap (N : ℕ) :
    contactCoeffX N = 2 * safeSetCap N := rfl

/-- `contactCoeffX` is monotone whenever the safe-set cap is monotone. -/
theorem contactCoeffX_mono_of_cap_mono (hmono : Monotone safeSetCap) :
    Monotone contactCoeffX := by
  intro a b hab
  unfold contactCoeffX
  have h := hmono hab
  omega

/-- `contactCoeffD` is monotone whenever the safe-set cap is monotone. -/
theorem contactCoeffD_mono_of_cap_mono (hmono : Monotone safeSetCap) :
    Monotone contactCoeffD := by
  intro a b hab
  unfold contactCoeffD
  have h := hmono hab
  omega

/-- Exact individual witness floor at order 67 when `H 67 = 14`. -/
theorem individualWitnessFloor_at_67 (hH : Erdos151.H 67 = 14) :
    individualWitnessFloor 67 = 28 := by
  have hC := safeSetCap_at_67 hH
  unfold individualWitnessFloor
  simp [hC]

/-- The generalized contact inequality reduces to the original order-67
inequality `26 * X + 17 * D ≤ 2856` when `H 67 = 14`. -/
theorem contact_inequality_reduces (hH : Erdos151.H 67 = 14) (X D : ℤ) :
    ((contactCoeffX 67 : ℤ) * X + (contactCoeffD 67 : ℤ) * D ≤
        (contactRhs 67 : ℤ)) ↔
      (26 * X + 17 * D ≤ 2856) := by
  have hC := safeSetCap_at_67 hH
  simp [contactCoeffX, contactCoeffD, contactRhs, hC]

/-- The width-contact inequality reduces to the original order-67 inequality
`W + 2 * D ≤ 1206 + E + 2 * X` when `H 67 = 14`.  If `E` is replaced by the
induced marked excess, the crossing-mark term must be added explicitly. -/
theorem width_contact_inequality_reduces (hH : Erdos151.H 67 = 14)
    (W D E X : ℤ) :
    (W + 2 * D ≤ widthBase 67 + E + 2 * X) ↔
      (W + 2 * D ≤ 1206 + E + 2 * X) := by
  have hC := safeSetCap_at_67 hH
  simp [widthBase, capWidthCoeff, hC]

/-- Corollary for the `N = 67` case: the generalized inequality follows from
the original order-67 contact inequality when `H 67 = 14`. -/
theorem contact_inequality_at_67 (hH : Erdos151.H 67 = 14) (X D : ℤ)
    (h : 26 * X + 17 * D ≤ 2856) :
    (contactCoeffX 67 : ℤ) * X + (contactCoeffD 67 : ℤ) * D ≤
      (contactRhs 67 : ℤ) := by
  have hC := safeSetCap_at_67 hH
  simpa [contactCoeffX, contactCoeffD, contactRhs, hC] using h

/-- Corollary for the `N = 67` width-contact inequality when `H 67 = 14`. -/
theorem width_contact_inequality_at_67 (hH : Erdos151.H 67 = 14)
    (W D E X : ℤ)
    (h : W + 2 * D ≤ 1206 + E + 2 * X) :
    W + 2 * D ≤ widthBase 67 + E + 2 * X := by
  have hC := safeSetCap_at_67 hH
  simpa [widthBase, capWidthCoeff, hC] using h

/-! ## Parametric vertex witnesses

The two structures above expose the graph-incidence content as abstract
witnesses.  The constructions below discharge the *decomposition* parts of
those witnesses parametrically, leaving only genuine graph-incidence bounds as
explicit hypotheses:

* `WidthVertexData` is a vertex-indexed incidence datum.  Its active vertices
  contribute at most `(2 * C - 8) + (markedDegree - 8)`, its inactive vertices
  contribute at most `(2 * C - 8) + 2 * pureExcess`, and pure excess is measured
  above `C - 4`.  Summing the vertex bounds derives both the mass identity and
  the nonactive pure-excess bound of `WidthIncidence`, for every order `N`.
* `ContactScalarFeasible` is the scalar form of the contact-price certificate:
  nonnegative `X` and `D`, bounded by the `N`-fold local caps
  `maxExcessPerVertex N = 4` and `maxDebtPerVertex N = max 0 (C - 8)`,
  together with the dual price inequality using `contactLocalPrice`.  A greedy
  quotient/remainder decomposition produces the vertex-indexed functions, so
  the certificate exists iff these scalar conditions hold.

The `N = 67` specialisations (with `H 67 = 14`, hence `C = 13`) reduce to the
order-67 scalar conditions: `W + 2 * D ≤ 1206 + E + 2 * X` (and with induced
excess, `+ crossing` explicitly) and
`0 ≤ X, 0 ≤ D, X ≤ 268, D ≤ 335, 26 * X + 17 * D ≤ 2856`.
-/

open scoped BigOperators
open Classical

section WidthVertexWitness

/-- Vertex-indexed incidence datum deriving the cap-based width mass identity
and the nonactive pure-excess bound. -/
structure WidthVertexData (N : ℕ) (W D E X : ℤ) where
  /-- The set of active vertices. -/
  active : Fin N → Prop
  /-- Vertex degrees. -/
  degree : Fin N → ℤ
  /-- Ambient marked degrees. -/
  markedDegree : Fin N → ℤ
  /-- Vertex contributions to `W + 2 * D`. -/
  widthTerm : Fin N → ℤ
  /-- Pure excess carried by inactive vertices. -/
  pureExcess : Fin N → ℤ
  widthTerm_sum : (∑ v : Fin N, widthTerm v) = W + 2 * D
  markedExcess_sum :
    (∑ v : Fin N, if active v then markedDegree v - 8 else 0) = E
  pureExcess_sum :
    (∑ v : Fin N, if active v then 0 else pureExcess v) = X
  pureExcess_nonneg : ∀ v, 0 ≤ pureExcess v
  active_width_le : ∀ v, active v →
    widthTerm v ≤ capWidthCoeff N + (markedDegree v - 8)
  inactive_width_le : ∀ v, ¬ active v →
    widthTerm v ≤ capWidthCoeff N + 2 * pureExcess v

/-- The number of active vertices. -/
noncomputable def activeCount (N : ℕ) (active : Fin N → Prop) : ℤ :=
  ((Finset.univ.filter active).card : ℤ)

/-- Sum of the width contributions of the inactive vertices. -/
noncomputable def inactiveWidthSum (N : ℕ) (active : Fin N → Prop)
    (widthTerm : Fin N → ℤ) : ℤ :=
  ∑ v ∈ Finset.univ.filter (fun v => ¬ active v), widthTerm v

private theorem activeCount_le (N : ℕ) (active : Fin N → Prop) :
    activeCount N active ≤ (N : ℤ) := by
  classical
  unfold activeCount
  have h : (Finset.univ.filter active).card ≤ N := by
    simpa using Finset.card_filter_le Finset.univ active
  exact_mod_cast h

private theorem inactive_card_eq (N : ℕ) (active : Fin N → Prop) :
    ((Finset.univ.filter (fun v : Fin N => ¬ active v)).card : ℤ) =
      (N : ℤ) - activeCount N active := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := active)
  have hcard : (Finset.univ : Finset (Fin N)).card = N := by simp
  unfold activeCount
  omega

private theorem inactiveWidthSum_le_of_data {N : ℕ} {W D E X : ℤ}
    (data : WidthVertexData N W D E X) :
    inactiveWidthSum N data.active data.widthTerm ≤
      capWidthCoeff N * ((N : ℤ) - activeCount N data.active) + 2 * X := by
  classical
  unfold inactiveWidthSum
  have hbound :
      (∑ v ∈ Finset.univ.filter (fun v : Fin N => ¬ data.active v),
          data.widthTerm v) ≤
        ∑ v ∈ Finset.univ.filter (fun v : Fin N => ¬ data.active v),
          (capWidthCoeff N + 2 * data.pureExcess v) := by
    exact Finset.sum_le_sum fun v hv =>
      data.inactive_width_le v (Finset.mem_filter.mp hv).2
  have hcalc :
      (∑ v ∈ Finset.univ.filter (fun v : Fin N => ¬ data.active v),
          (capWidthCoeff N + 2 * data.pureExcess v)) =
        capWidthCoeff N *
            ((Finset.univ.filter (fun v : Fin N => ¬ data.active v)).card : ℤ) +
          2 * X := by
    rw [Finset.sum_add_distrib]
    have hconst :
        (∑ v ∈ Finset.univ.filter (fun v : Fin N => ¬ data.active v),
            capWidthCoeff N) =
          capWidthCoeff N *
            ((Finset.univ.filter (fun v : Fin N => ¬ data.active v)).card : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    have hX :
        (∑ v ∈ Finset.univ.filter (fun v : Fin N => ¬ data.active v),
            2 * data.pureExcess v) = 2 * X := by
      rw [← Finset.mul_sum]
      congr 1
      calc
        (∑ v ∈ Finset.univ.filter (fun v : Fin N => ¬ data.active v),
            data.pureExcess v) =
            (∑ v : Fin N, if data.active v then (0 : ℤ) else data.pureExcess v) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro v _
          by_cases h : data.active v <;> simp [h]
        _ = X := data.pureExcess_sum
    rw [hconst, hX]
  have hcard := inactive_card_eq N data.active
  calc
    (∑ v ∈ Finset.univ.filter (fun v : Fin N => ¬ data.active v), data.widthTerm v)
        ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin N => ¬ data.active v),
            (capWidthCoeff N + 2 * data.pureExcess v) := hbound
    _ = capWidthCoeff N *
          ((Finset.univ.filter (fun v : Fin N => ¬ data.active v)).card : ℤ) +
        2 * X := hcalc
    _ = capWidthCoeff N * ((N : ℤ) - activeCount N data.active) + 2 * X := by
      rw [hcard]

private theorem widthVertex_mass_identity {N : ℕ} {W D E X : ℤ}
    (data : WidthVertexData N W D E X) :
    W + 2 * D ≤ E + capWidthCoeff N * activeCount N data.active +
      inactiveWidthSum N data.active data.widthTerm := by
  classical
  let sA : Finset (Fin N) := Finset.univ.filter data.active
  let sI : Finset (Fin N) := Finset.univ.filter (fun v : Fin N => ¬ data.active v)
  have hsplit : (∑ v : Fin N, data.widthTerm v) =
      (∑ v ∈ sA, data.widthTerm v) + (∑ v ∈ sI, data.widthTerm v) := by
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := data.active) (f := data.widthTerm)
    simpa [sA, sI] using h.symm
  have hbound :
      (∑ v : Fin N, data.widthTerm v) ≤
        (∑ v ∈ sA, (capWidthCoeff N + (data.markedDegree v - 8))) +
          (∑ v ∈ sI, data.widthTerm v) := by
    rw [hsplit]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro v hv
      exact data.active_width_le v (Finset.mem_filter.mp hv).2
    · rfl
  have hA :
      (∑ v ∈ sA, (capWidthCoeff N + (data.markedDegree v - 8))) =
        capWidthCoeff N * activeCount N data.active +
          ∑ v ∈ sA, (data.markedDegree v - 8) := by
    rw [Finset.sum_add_distrib]
    have hconst :
        (∑ v ∈ sA, capWidthCoeff N) = capWidthCoeff N * activeCount N data.active := by
      unfold activeCount sA
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hconst]
  have hE :
      (∑ v ∈ sA, (data.markedDegree v - 8)) = E := by
    calc
      (∑ v ∈ sA, (data.markedDegree v - 8)) =
          (∑ v : Fin N, if data.active v then data.markedDegree v - 8 else 0) := by
        rw [Finset.sum_filter]
      _ = E := data.markedExcess_sum
  have hI :
      (∑ v ∈ sI, data.widthTerm v) =
        inactiveWidthSum N data.active data.widthTerm := rfl
  have hmain : W + 2 * D ≤
      (∑ v ∈ sA, (capWidthCoeff N + (data.markedDegree v - 8))) +
        (∑ v ∈ sI, data.widthTerm v) := by
    calc
      W + 2 * D = ∑ v : Fin N, data.widthTerm v := data.widthTerm_sum.symm
      _ ≤ (∑ v ∈ sA, (capWidthCoeff N + (data.markedDegree v - 8))) +
            (∑ v ∈ sI, data.widthTerm v) := hbound
  rw [hA, hE, hI] at hmain
  linarith

/-- Every vertex-indexed incidence datum yields a `WidthIncidence` witness. -/
noncomputable def WidthVertexData.toWidthIncidence {N : ℕ} {W D E X : ℤ}
    (data : WidthVertexData N W D E X) : WidthIncidence N W D E X where
  activeOrder := activeCount N data.active
  nonactiveWidthSum := inactiveWidthSum N data.active data.widthTerm
  activeOrder_le := activeCount_le N data.active
  nonactiveWidthSum_le := inactiveWidthSum_le_of_data data
  mass_identity := widthVertex_mass_identity data

/-- Parametric width-contact inequality from vertex-indexed incidence data. -/
theorem width_contact_inequality_of_vertices (N : ℕ) (hn : 67 ≤ N)
    (W D E X : ℤ) (data : WidthVertexData N W D E X) :
    W + 2 * D ≤ widthBase N + E + 2 * X :=
  width_contact_inequality N hn W D E X data.toWidthIncidence

/-- Explicit induced-excess form: if `E = e + crossing` where `e` is induced
marked excess and `crossing` is the crossing-mark term, the crossing term is
retained rather than dropped. -/
theorem width_contact_inequality_of_vertices_induced (N : ℕ) (hn : 67 ≤ N)
    (W D E e crossing X : ℤ) (data : WidthVertexData N W D E X)
    (hE : E = e + crossing) :
    W + 2 * D ≤ widthBase N + e + crossing + 2 * X := by
  have h := width_contact_inequality_of_vertices N hn W D E X data
  linarith

/-- Exact `N = 67` specialisation of the vertex width-contact inequality
when `H 67 = 14`.  Here `E` is the full ambient marked excess; for induced
excess use `width_contact_inequality_of_vertices_induced_at_67`. -/
theorem width_contact_inequality_of_vertices_at_67 (hH : Erdos151.H 67 = 14)
    (W D E X : ℤ) (data : WidthVertexData 67 W D E X) :
    W + 2 * D ≤ 1206 + E + 2 * X := by
  have h := width_contact_inequality_of_vertices 67 (by decide) W D E X data
  have hC := safeSetCap_at_67 hH
  simpa [widthBase, capWidthCoeff, hC] using h

/-- Exact `N = 67` induced-excess specialization with the crossing-mark term
kept explicit. -/
theorem width_contact_inequality_of_vertices_induced_at_67
    (hH : Erdos151.H 67 = 14)
    (W D E e crossing X : ℤ) (data : WidthVertexData 67 W D E X)
    (hE : E = e + crossing) :
    W + 2 * D ≤ 1206 + e + crossing + 2 * X := by
  have h := width_contact_inequality_of_vertices_induced 67 (by decide)
    W D E e crossing X data hE
  have hC := safeSetCap_at_67 hH
  simpa [widthBase, capWidthCoeff, hC] using h

/-- The cap-derived width constants at `N = 67` match the order-67 constants
`603 = 9 * 67` and `1206 = 18 * 67`. -/
theorem widthVertex_constants_at_67 (hH : Erdos151.H 67 = 14) :
    capWidthCoeff 67 = 18 ∧ 9 * (67 : ℤ) = 603 ∧ 18 * (67 : ℤ) = 1206 := by
  have hC := safeSetCap_at_67 hH
  refine ⟨?_, by norm_num, by norm_num⟩
  unfold capWidthCoeff
  simp [hC]

end WidthVertexWitness

section ContactPriceWitness

/-- Total pure-excess capacity of an `N`-vertex host. -/
noncomputable def excessCapacity (N : ℕ) : ℤ := (N : ℤ) * maxExcessPerVertex N

/-- Total debt capacity of an `N`-vertex host. -/
noncomputable def debtCapacity (N : ℕ) : ℤ := (N : ℤ) * maxDebtPerVertex N

/-- The canonical local dual price for pure excess and debt. -/
noncomputable def contactLocalPrice (N : ℕ) (excess debt : ℤ) : ℤ :=
  (contactCoeffX N : ℤ) * excess + (contactCoeffD N : ℤ) * debt

/-- Scalar feasibility conditions equivalent to the existence of a
vertex-indexed `ContactPriceCertificate`. -/
noncomputable def ContactScalarFeasible (N : ℕ) (X D : ℤ) : Prop :=
  0 ≤ X ∧ 0 ≤ D ∧ X ≤ excessCapacity N ∧ D ≤ debtCapacity N ∧
    contactLocalPrice N X D ≤ (contactRhs N : ℤ)

theorem maxExcessPerVertex_nonneg (N : ℕ) : 0 ≤ maxExcessPerVertex N := by
  norm_num [maxExcessPerVertex]

theorem maxDebtPerVertex_nonneg (N : ℕ) : 0 ≤ maxDebtPerVertex N := by
  unfold maxDebtPerVertex
  exact le_max_left _ _

theorem excessCapacity_nonneg (N : ℕ) : 0 ≤ excessCapacity N := by
  unfold excessCapacity
  exact mul_nonneg (by positivity) (maxExcessPerVertex_nonneg N)

theorem debtCapacity_nonneg (N : ℕ) : 0 ≤ debtCapacity N := by
  unfold debtCapacity
  exact mul_nonneg (by positivity) (maxDebtPerVertex_nonneg N)

/-- The local excess cap is the constant `4 = C - (C - 4)`. -/
theorem maxExcessPerVertex_eq_four (N : ℕ) : maxExcessPerVertex N = 4 := rfl

/-- Local dual price is nonnegative on the allowed local cone. -/
theorem contactLocalPrice_nonneg (N : ℕ) (_hn : 67 ≤ N) (excess debt : ℤ)
    (hex : 0 ≤ excess) (hdebt : 0 ≤ debt) :
    0 ≤ contactLocalPrice N excess debt := by
  unfold contactLocalPrice
  have hX : 0 ≤ (contactCoeffX N : ℤ) := by exact_mod_cast Nat.zero_le (contactCoeffX N)
  have hD : 0 ≤ (contactCoeffD N : ℤ) := by exact_mod_cast Nat.zero_le (contactCoeffD N)
  exact add_nonneg (mul_nonneg hX hex) (mul_nonneg hD hdebt)

/-- The canonical local dual price is monotone in both local quantities. -/
theorem contactLocalPrice_mono (N : ℕ) {e₁ e₂ d₁ d₂ : ℤ}
    (he : e₁ ≤ e₂) (hd : d₁ ≤ d₂) :
    contactLocalPrice N e₁ d₁ ≤ contactLocalPrice N e₂ d₂ := by
  unfold contactLocalPrice
  have hX : 0 ≤ (contactCoeffX N : ℤ) := by exact_mod_cast Nat.zero_le (contactCoeffX N)
  have hD : 0 ≤ (contactCoeffD N : ℤ) := by exact_mod_cast Nat.zero_le (contactCoeffD N)
  exact add_le_add (mul_le_mul_of_nonneg_left he hX) (mul_le_mul_of_nonneg_left hd hD)

/-- Local dual price bound: an allowed local excess/debt pair is bounded by the
dual price at the local capacity caps. -/
theorem contactLocalPrice_le_cap (N : ℕ) {excess debt : ℤ}
    (hE : excess ≤ maxExcessPerVertex N) (hD : debt ≤ maxDebtPerVertex N) :
    contactLocalPrice N excess debt ≤
      contactLocalPrice N (maxExcessPerVertex N) (maxDebtPerVertex N) :=
  contactLocalPrice_mono N hE hD

/-- The local price at `N = 67` is the order-67 dual form `26 e + 17 d` when
`H 67 = 14`. -/
theorem contactLocalPrice_at_67 (hH : Erdos151.H 67 = 14) (excess debt : ℤ) :
    contactLocalPrice 67 excess debt = 26 * excess + 17 * debt := by
  have hC := safeSetCap_at_67 hH
  unfold contactLocalPrice contactCoeffX contactCoeffD
  simp [hC]

/-- Exact order-67 values of the local excess cap and total capacities when
`H 67 = 14`. -/
theorem contactScalar_finite_base (hH : Erdos151.H 67 = 14) :
    maxExcessPerVertex 67 = 4 ∧ excessCapacity 67 = 268 ∧
      debtCapacity 67 = 335 := by
  have hC := safeSetCap_at_67 hH
  norm_num [maxExcessPerVertex, excessCapacity, debtCapacity, maxDebtPerVertex, hC]

/-- The local excess cap is at least `4` (in fact exactly `4`) for every `N`. -/
theorem maxExcessPerVertex_ge_four (N : ℕ) (_hn : 67 ≤ N) :
    4 ≤ maxExcessPerVertex N := by
  simp [maxExcessPerVertex]

/-- The total excess capacity is `4 * N` for every `N`. -/
theorem excessCapacity_ge_four_mul (N : ℕ) (_hn : 67 ≤ N) :
    4 * (N : ℤ) ≤ excessCapacity N := by
  unfold excessCapacity maxExcessPerVertex
  nlinarith

/-- Monotonicity of the total excess capacity for `N ≥ 67`. -/
theorem excessCapacity_mono {a b : ℕ} (_ha : 67 ≤ a) (hab : a ≤ b) :
    excessCapacity a ≤ excessCapacity b := by
  unfold excessCapacity maxExcessPerVertex
  have habI : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
  nlinarith

/-- Quotient/remainder decomposition of a natural number into `N` bounded
parts. -/
private theorem exists_bounded_decomposition :
    ∀ (N x cap : ℕ), x ≤ N * cap →
      ∃ f : Fin N → ℕ, (∑ v, f v = x) ∧ ∀ v, f v ≤ cap
  | 0, x, cap, h => by
      have hx : x = 0 := by simpa using h
      subst hx
      refine ⟨fun v => Fin.elim0 v, by simp, fun v => Fin.elim0 v⟩
  | N + 1, x, cap, h => by
      let a := min cap x
      have hx' : x - a ≤ N * cap := by
        dsimp [a]
        by_cases hc : x ≤ cap
        · have hmin : min cap x = x := min_eq_right hc
          rw [hmin, Nat.sub_self]
          exact Nat.zero_le _
        · have hxcap : cap < x := Nat.lt_of_not_ge hc
          have hmin : min cap x = cap := min_eq_left (Nat.le_of_lt hxcap)
          rw [hmin]
          have hsucc : (N + 1) * cap = N * cap + cap := by
            rw [Nat.add_mul, one_mul]
          omega
      obtain ⟨g, hgsum, hgb⟩ := exists_bounded_decomposition N (x - a) cap hx'
      let f : Fin (N + 1) → ℕ := fun i => Fin.cases a g i
      refine ⟨f, ?_, ?_⟩
      · rw [Fin.sum_univ_succ]
        change a + ∑ i : Fin N, g i = x
        rw [hgsum]
        have hax : a ≤ x := by
          dsimp [a]
          exact min_le_right cap x
        omega
      · intro v
        refine Fin.cases ?_ ?_ v
        · change a ≤ cap
          dsimp [a]
          exact min_le_left cap x
        · intro i
          change g i ≤ cap
          exact hgb i

/-- Integer version of the bounded decomposition for nonnegative data. -/
private theorem exists_bounded_int_decomposition (N : ℕ) (x cap : ℤ)
    (hcap : 0 ≤ cap) (hx0 : 0 ≤ x) (hx : x ≤ (N : ℤ) * cap) :
    ∃ f : Fin N → ℤ, (∑ v, f v = x) ∧ ∀ v, 0 ≤ f v ∧ f v ≤ cap := by
  let c : ℕ := cap.toNat
  have hc : (c : ℤ) = cap := Int.toNat_of_nonneg hcap
  have hxnat : x.toNat ≤ N * c := by
    have hxI : (x.toNat : ℤ) ≤ ((N * c : ℕ) : ℤ) := by
      have hx_toNat : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
      rw [hx_toNat]
      push_cast
      rw [hc]
      exact hx
    exact_mod_cast hxI
  obtain ⟨g, hgsum, hgb⟩ := exists_bounded_decomposition N x.toNat c hxnat
  refine ⟨fun v => (g v : ℤ), ?_, ?_⟩
  · have hcast : ((∑ v, g v : ℕ) : ℤ) = x.toNat := by exact_mod_cast hgsum
    push_cast at hcast
    rw [hcast, Int.toNat_of_nonneg hx0]
  · intro v
    constructor
    · positivity
    · have hv : (g v : ℤ) ≤ (c : ℤ) := by exact_mod_cast hgb v
      rwa [hc] at hv

/-- Scalar feasibility produces a canonical vertex-indexed contact-price
certificate. -/
private theorem contactPriceCertificate_exists (N : ℕ) (hn : 67 ≤ N)
    (X D : ℤ) (h : ContactScalarFeasible N X D) :
    Nonempty (ContactPriceCertificate N X D) := by
  obtain ⟨hX0, hD0, hXcap, hDcap, hbudget⟩ := h
  obtain ⟨ex, hexsum, hexb⟩ :=
    exists_bounded_int_decomposition N X (maxExcessPerVertex N)
      (maxExcessPerVertex_nonneg N) hX0 hXcap
  obtain ⟨de, hdesum, hdeb⟩ :=
    exists_bounded_int_decomposition N D (maxDebtPerVertex N)
      (maxDebtPerVertex_nonneg N) hD0 hDcap
  refine ⟨
    { excessAt := ex
      debtAt := de
      budgetAt := fun v => contactLocalPrice N (ex v) (de v)
      excess_sum := hexsum
      debt_sum := hdesum
      excess_nonneg := fun v => (hexb v).1
      debt_nonneg := fun v => (hdeb v).1
      budget_nonneg := fun v =>
        contactLocalPrice_nonneg N hn (ex v) (de v) (hexb v).1 (hdeb v).1
      excess_le := fun v => by
        have hv := (hexb v).2
        simpa [maxExcessPerVertex] using hv
      debt_le := fun v => by
        have hv := (hdeb v).2
        simpa [maxDebtPerVertex] using hv
      local_price := fun v => le_rfl
      budget_total := by
        have hsum : (∑ v : Fin N, contactLocalPrice N (ex v) (de v)) =
            contactLocalPrice N X D := by
          unfold contactLocalPrice
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hexsum, hdesum]
        rw [hsum]
        exact hbudget }⟩

/-- Canonical contact-price certificate from scalar feasibility. -/
noncomputable def contactPriceCertificate_of_scalar (N : ℕ) (hn : 67 ≤ N)
    (X D : ℤ) (h : ContactScalarFeasible N X D) :
    ContactPriceCertificate N X D :=
  Classical.choice (contactPriceCertificate_exists N hn X D h)

/-- Any contact-price certificate yields scalar feasibility. -/
theorem contactScalarFeasible_of_certificate (N : ℕ) (hn : 67 ≤ N) (X D : ℤ)
    (cert : ContactPriceCertificate N X D) :
    ContactScalarFeasible N X D := by
  have hX0 : 0 ≤ X := by
    rw [← cert.excess_sum]
    exact Finset.sum_nonneg fun v _ => cert.excess_nonneg v
  have hD0 : 0 ≤ D := by
    rw [← cert.debt_sum]
    exact Finset.sum_nonneg fun v _ => cert.debt_nonneg v
  have hXcap : X ≤ excessCapacity N := by
    rw [← cert.excess_sum]
    calc
      (∑ v : Fin N, cert.excessAt v) ≤ ∑ v : Fin N, maxExcessPerVertex N := by
        exact Finset.sum_le_sum fun v _ => by
          have hv := cert.excess_le v
          simpa [maxExcessPerVertex] using hv
      _ = excessCapacity N := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold excessCapacity
        ring
  have hDcap : D ≤ debtCapacity N := by
    rw [← cert.debt_sum]
    calc
      (∑ v : Fin N, cert.debtAt v) ≤ ∑ v : Fin N, maxDebtPerVertex N := by
        exact Finset.sum_le_sum fun v _ => by
          have hv := cert.debt_le v
          simpa [maxDebtPerVertex] using hv
      _ = debtCapacity N := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold debtCapacity
        ring
  have hbudget : contactLocalPrice N X D ≤ (contactRhs N : ℤ) := by
    have h := contact_inequality N hn X D cert
    simpa [contactLocalPrice] using h
  exact ⟨hX0, hD0, hXcap, hDcap, hbudget⟩

/-- The vertex-indexed certificate exists exactly when the scalar feasibility
conditions hold. -/
theorem contactPriceCertificate_iff_scalar (N : ℕ) (hn : 67 ≤ N) (X D : ℤ) :
    Nonempty (ContactPriceCertificate N X D) ↔ ContactScalarFeasible N X D :=
  ⟨fun ⟨cert⟩ => contactScalarFeasible_of_certificate N hn X D cert,
    fun h => ⟨contactPriceCertificate_of_scalar N hn X D h⟩⟩

/-- Parametric contact inequality from scalar feasibility. -/
theorem contact_inequality_of_scalar (N : ℕ) (hn : 67 ≤ N) (X D : ℤ)
    (h : ContactScalarFeasible N X D) :
    (contactCoeffX N : ℤ) * X + (contactCoeffD N : ℤ) * D ≤
      (contactRhs N : ℤ) :=
  contact_inequality N hn X D (contactPriceCertificate_of_scalar N hn X D h)

/-- Exact `N = 67` scalar form of the contact certificate when `H 67 = 14`:
the local caps are `X ≤ 268`, `D ≤ 335` and the dual price is
`26 X + 17 D ≤ 2856`. -/
theorem contactScalarFeasible_at_67_iff (hH : Erdos151.H 67 = 14) (X D : ℤ) :
    ContactScalarFeasible 67 X D ↔
      0 ≤ X ∧ 0 ≤ D ∧ X ≤ 268 ∧ D ≤ 335 ∧ 26 * X + 17 * D ≤ 2856 := by
  have hC := safeSetCap_at_67 hH
  unfold ContactScalarFeasible excessCapacity debtCapacity maxExcessPerVertex
    maxDebtPerVertex contactLocalPrice contactCoeffX contactCoeffD contactRhs
  simp [hC]

/-- Exact `N = 67` certificate equivalence when `H 67 = 14`. -/
theorem contactPriceCertificate_at_67_iff (hH : Erdos151.H 67 = 14) (X D : ℤ) :
    Nonempty (ContactPriceCertificate 67 X D) ↔
      0 ≤ X ∧ 0 ≤ D ∧ X ≤ 268 ∧ D ≤ 335 ∧ 26 * X + 17 * D ≤ 2856 := by
  rw [contactPriceCertificate_iff_scalar 67 (by decide),
    contactScalarFeasible_at_67_iff hH]

/-- The scalar contact inequality at `N = 67` is exactly the order-67 contact
inequality under the local capacity bounds when `H 67 = 14`. -/
theorem contact_inequality_of_scalar_at_67 (hH : Erdos151.H 67 = 14) (X D : ℤ)
    (h : ContactScalarFeasible 67 X D) :
    26 * X + 17 * D ≤ 2856 :=
  (contactScalarFeasible_at_67_iff hH X D).mp h |>.2.2.2.2

end ContactPriceWitness

section GraphIncidenceBridge

/-! ### From `SimpleGraph` data to the contact witnesses

The definitions below instantiate the two witness structures on an actual
ambient graph `G : SimpleGraph (Fin N)`.  They are intentionally stated
conditionally: the width bridge derives the vertex datum from the graph
quantities, while the contact bridge isolates the remaining dual-price
inequality as the single explicit graph-incidence hypothesis.
-/

/-- Support of a vertex predicate. -/
noncomputable def graphSupport {N : ℕ} (A : Fin N → Prop) : Finset (Fin N) :=
  Finset.univ.filter A

/-- Cardinality of a vertex predicate, the parametric analogue of `count`. -/
noncomputable def gcount {N : ℕ} (A : Fin N → Prop) : ℕ :=
  (graphSupport A).card

theorem gcount_disjoint_le {N : ℕ} {S T U : Fin N → Prop}
    (hS : ∀ x, S x → U x) (hT : ∀ x, T x → U x) (hd : ∀ x, S x → ¬ T x) :
    gcount S + gcount T ≤ gcount U := by
  unfold gcount graphSupport
  have hsub : (Finset.univ.filter S) ∪ (Finset.univ.filter T) ⊆
      Finset.univ.filter U := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with h | h
    · exact hS x h
    · exact hT x h
  have hdisj : Disjoint (Finset.univ.filter S) (Finset.univ.filter T) := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxS hxT
    exact hd x hxS hxT
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  exact hcard

theorem gcount_cover_le {N : ℕ} {S T U : Fin N → Prop}
    (h : ∀ x, U x → S x ∨ T x) :
    gcount U ≤ gcount S + gcount T := by
  unfold gcount graphSupport
  have hsub : Finset.univ.filter U ⊆
      (Finset.univ.filter S) ∪ (Finset.univ.filter T) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h x hx
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Ambient bare edges, matching `Erdos151.Order67.Bare`. -/
def graphBare {N : ℕ} (G : SimpleGraph (Fin N)) (u v : Fin N) : Prop :=
  G.Adj u v ∧ ¬ ∃ w, G.Adj w u ∧ G.Adj w v

/-- Ambient graph degree. -/
noncomputable def graphDegree {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : ℕ :=
  (Finset.univ.filter (fun u : Fin N => G.Adj v u)).card

/-- Ambient bare degree. -/
noncomputable def graphBareDegree {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : ℕ :=
  (Finset.univ.filter (fun u : Fin N => graphBare G v u)).card

/-- Marked adjacency: an ambient edge lying in a triangle. -/
def graphMarkedAdj {N : ℕ} (G : SimpleGraph (Fin N)) (u v : Fin N) : Prop :=
  G.Adj u v ∧ ∃ w : Fin N, G.Adj w u ∧ G.Adj w v

/-- Marked degree, the number of neighbours joined by a triangle. -/
noncomputable def graphMarkedDegree {N : ℕ} (G : SimpleGraph (Fin N))
    (v : Fin N) : ℕ :=
  gcount (fun u : Fin N => graphMarkedAdj G v u)

theorem graphBareDegree_le_degree {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) :
    graphBareDegree G v ≤ graphDegree G v := by
  unfold graphBareDegree graphDegree
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hu.1

theorem graphDegree_split {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) :
    graphMarkedDegree G v + graphBareDegree G v = graphDegree G v := by
  classical
  unfold graphMarkedDegree graphBareDegree graphDegree gcount graphSupport
  let s : Finset (Fin N) := Finset.univ.filter (fun u : Fin N => G.Adj v u)
  let p : Fin N → Prop := fun u => ∃ w : Fin N, G.Adj w v ∧ G.Adj w u
  have hsplit := Finset.card_filter_add_card_filter_not (s := s) (p := p)
  have hMset : s.filter p =
      Finset.univ.filter (fun u : Fin N => graphMarkedAdj G v u) := by
    ext u
    constructor
    · intro hu
      have hu1 := Finset.mem_filter.mp hu
      have hs1 := Finset.mem_filter.mp hu1.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, hs1.2, hu1.2⟩
    · intro hu
      have hu1 := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨?_, hu1.2.2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1.2.1⟩
  have hM : (s.filter p).card =
      (Finset.univ.filter (fun u : Fin N => graphMarkedAdj G v u)).card :=
    congrArg Finset.card hMset
  have hBset : s.filter (fun u => ¬ p u) =
      Finset.univ.filter (fun u : Fin N => graphBare G v u) := by
    ext u
    constructor
    · intro hu
      have hu1 := Finset.mem_filter.mp hu
      have hs1 := Finset.mem_filter.mp hu1.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, hs1.2, hu1.2⟩
    · intro hu
      have hu1 := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨?_, hu1.2.2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1.2.1⟩
  have hB : (s.filter (fun u => ¬ p u)).card =
      (Finset.univ.filter (fun u : Fin N => graphBare G v u)).card :=
    congrArg Finset.card hBset
  rw [hM, hB] at hsplit
  exact hsplit

/-- Graph width, matching the order-67 `Selection.width` formula
`∑ (degree + bareDegree)`. -/
noncomputable def graphWidth {N : ℕ} (G : SimpleGraph (Fin N)) : ℤ :=
  ∑ v : Fin N, ((graphDegree G v : ℤ) + (graphBareDegree G v : ℤ))

/-- Per-vertex debt contribution: the cap-derived, unclipped quantity
`C - 8 - b` on active vertices and `0` on inactive vertices, where
`C = safeSetCap N`. -/
noncomputable def graphContactDebtAt {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) (v : Fin N) : ℤ :=
  if active v then
    (safeSetCap N : ℤ) - 8 - (graphBareDegree G v : ℤ)
  else 0

/-- Graph active debt, matching the cap-based `D = ∑_active (C - 8 - b)`.
It is definitionally the sum of the per-vertex `graphContactDebtAt` terms, so
the two quantities cannot disagree beyond order 67. -/
noncomputable def graphDebt {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) : ℤ :=
  ∑ v : Fin N, graphContactDebtAt G active v

/-- Per-vertex width term whose sum is `graphWidth + 2 * graphDebt`. -/
noncomputable def graphWidthTerm {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) (v : Fin N) : ℤ :=
  (graphDegree G v : ℤ) + (graphBareDegree G v : ℤ) +
    2 * graphContactDebtAt G active v

/-- Per-vertex pure excess: active vertices contribute zero, inactive
vertices contribute their excess above the cap-derived threshold `C - 4`. -/
noncomputable def graphPureExcess {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) (v : Fin N) : ℤ :=
  if active v then 0
  else max 0 ((graphDegree G v : ℤ) - ((safeSetCap N : ℤ) - 4))

/-- Full ambient marked excess on the active set:
`E = ∑_active (markedDegree - 8)`. -/
noncomputable def graphMarkedExcess {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) : ℤ :=
  ∑ v : Fin N,
    if active v then (graphMarkedDegree G v : ℤ) - 8 else 0

/-- Induced marked degree: marked neighbours lying in the active set. -/
noncomputable def graphInducedMarkedDegree {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) (v : Fin N) : ℕ :=
  gcount (fun u : Fin N => graphMarkedAdj G v u ∧ active u)

/-- Marked neighbours of an active vertex lying outside the active set. -/
noncomputable def graphCrossingMarkedAt {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) (v : Fin N) : ℕ :=
  gcount (fun u : Fin N => graphMarkedAdj G v u ∧ ¬ active u)

/-- Induced marked excess on the active set. -/
noncomputable def graphInducedExcess {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) : ℤ :=
  ∑ v : Fin N,
    if active v then (graphInducedMarkedDegree G active v : ℤ) - 8 else 0

/-- Explicit crossing-mark term. -/
noncomputable def graphCrossingMarks {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) : ℤ :=
  ∑ v : Fin N,
    if active v then (graphCrossingMarkedAt G active v : ℤ) else 0

theorem graphMarkedDegree_eq_induced_add_crossing {N : ℕ}
    (G : SimpleGraph (Fin N)) (active : Fin N → Prop) (v : Fin N) :
    graphMarkedDegree G v =
      graphInducedMarkedDegree G active v + graphCrossingMarkedAt G active v := by
  unfold graphMarkedDegree graphInducedMarkedDegree graphCrossingMarkedAt
  apply Nat.le_antisymm
  · apply gcount_cover_le
    intro u hu
    by_cases h : active u
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩
  · apply gcount_disjoint_le
    · intro u hu
      exact hu.1
    · intro u hu
      exact hu.1
    · intro u hu hc
      exact hc.2 hu.2

theorem graphMarkedExcess_eq_induced_add_crossing {N : ℕ}
    (G : SimpleGraph (Fin N)) (active : Fin N → Prop) :
    graphMarkedExcess G active =
      graphInducedExcess G active + graphCrossingMarks G active := by
  classical
  unfold graphMarkedExcess graphInducedExcess graphCrossingMarks
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : active v
  · simp only [h, if_true]
    have hdeg := graphMarkedDegree_eq_induced_add_crossing G active v
    have hdegI : (graphMarkedDegree G v : ℤ) =
        (graphInducedMarkedDegree G active v : ℤ) +
          (graphCrossingMarkedAt G active v : ℤ) := by exact_mod_cast hdeg
    linarith
  · simp [h]

theorem graphMarkedExcess_nonneg_of_marked_lower {N : ℕ}
    (G : SimpleGraph (Fin N)) (active : Fin N → Prop)
    (hlower : ∀ v, active v → 8 ≤ graphMarkedDegree G v) :
    0 ≤ graphMarkedExcess G active := by
  classical
  unfold graphMarkedExcess
  apply Finset.sum_nonneg
  intro v _
  by_cases h : active v
  · simp only [h, if_true]
    have hv : (8 : ℤ) ≤ (graphMarkedDegree G v : ℤ) := by
      exact_mod_cast hlower v h
    omega
  · simp [h]

theorem graphCrossingMarks_nonneg {N : ℕ}
    (G : SimpleGraph (Fin N)) (active : Fin N → Prop) :
    0 ≤ graphCrossingMarks G active := by
  classical
  unfold graphCrossingMarks
  apply Finset.sum_nonneg
  intro v _
  by_cases h : active v
  · simp only [h, if_true]
    exact_mod_cast Nat.zero_le (graphCrossingMarkedAt G active v)
  · simp [h]

theorem graphWidthTerm_sum {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) :
    (∑ v : Fin N, graphWidthTerm G active v) =
      graphWidth G + 2 * graphDebt G active := by
  unfold graphWidthTerm graphWidth graphDebt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem graphPureExcess_nonneg {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) (v : Fin N) :
    0 ≤ graphPureExcess G active v := by
  unfold graphPureExcess
  by_cases h : active v
  · simp [h]
  · simp only [h, if_false]
    exact le_max_left _ _

theorem graphPureExcess_degree_le {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) {v : Fin N} (h : ¬ active v) :
    (graphDegree G v : ℤ) ≤
      ((safeSetCap N : ℤ) - 4) + graphPureExcess G active v := by
  unfold graphPureExcess
  rw [if_neg h]
  by_cases hd : (graphDegree G v : ℤ) ≤ (safeSetCap N : ℤ) - 4
  · have hmax : max 0 ((graphDegree G v : ℤ) - ((safeSetCap N : ℤ) - 4)) = 0 :=
      max_eq_left (by omega)
    rw [hmax]
    omega
  · have hpos : 0 ≤ (graphDegree G v : ℤ) - ((safeSetCap N : ℤ) - 4) := by omega
    rw [max_eq_right hpos]
    omega

theorem graphPureExcess_le_cap {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop)
    (hdeg : ∀ v : Fin N, graphDegree G v ≤ degreeCap N) (v : Fin N) :
    graphPureExcess G active v ≤ maxExcessPerVertex N := by
  unfold graphPureExcess maxExcessPerVertex
  by_cases h : active v
  · simp [h]
  · simp only [h, if_false]
    have hd : (graphDegree G v : ℤ) ≤ (safeSetCap N : ℤ) := by
      have h' : graphDegree G v ≤ safeSetCap N := by
        simpa [degreeCap] using hdeg v
      exact_mod_cast h'
    by_cases hle : (graphDegree G v : ℤ) ≤ (safeSetCap N : ℤ) - 4
    · have hmax : max 0 ((graphDegree G v : ℤ) - ((safeSetCap N : ℤ) - 4)) = 0 :=
        max_eq_left (by omega)
      rw [hmax]
      norm_num
    · have hpos : 0 ≤ (graphDegree G v : ℤ) - ((safeSetCap N : ℤ) - 4) := by omega
      rw [max_eq_right hpos]
      omega

/-- Exact order-67 form of the pure-excess definition when `H 67 = 14`. -/
theorem graphPureExcess_at_67 {G : SimpleGraph (Fin 67)}
    (hH : Erdos151.H 67 = 14) (active : Fin 67 → Prop) (v : Fin 67) :
    graphPureExcess G active v =
      if active v then 0 else max 0 ((graphDegree G v : ℤ) - 9) := by
  have hC := safeSetCap_at_67 hH
  unfold graphPureExcess
  simp [hC]

/-- A vertex-indexed graph width datum, built from an ambient graph and an
active-vertex predicate. -/
noncomputable def graphWidthVertexData {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) :
    WidthVertexData N (graphWidth G) (graphDebt G active)
      (graphMarkedExcess G active)
      (∑ v : Fin N, graphPureExcess G active v) where
  active := active
  degree := fun v => (graphDegree G v : ℤ)
  markedDegree := fun v => (graphMarkedDegree G v : ℤ)
  widthTerm := graphWidthTerm G active
  pureExcess := graphPureExcess G active
  widthTerm_sum := graphWidthTerm_sum G active
  markedExcess_sum := rfl
  pureExcess_sum := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : active v <;> simp [graphPureExcess, h]
  pureExcess_nonneg := graphPureExcess_nonneg G active
  active_width_le := fun v hv => by
    unfold graphWidthTerm graphContactDebtAt capWidthCoeff
    simp only [hv, if_true]
    have hdm : (graphDegree G v : ℤ) =
        (graphMarkedDegree G v : ℤ) + (graphBareDegree G v : ℤ) := by
      have h := graphDegree_split G v
      exact_mod_cast h.symm
    omega
  inactive_width_le := fun v hv => by
    unfold graphWidthTerm graphContactDebtAt graphPureExcess capWidthCoeff
    simp only [hv, if_false]
    have hb : (graphBareDegree G v : ℤ) ≤ (graphDegree G v : ℤ) := by
      exact_mod_cast graphBareDegree_le_degree G v
    by_cases hle : (graphDegree G v : ℤ) ≤ (safeSetCap N : ℤ) - 4
    · have hmax : max 0 ((graphDegree G v : ℤ) - ((safeSetCap N : ℤ) - 4)) = 0 :=
        max_eq_left (by omega)
      rw [hmax]
      omega
    · have hpos : 0 ≤ (graphDegree G v : ℤ) - ((safeSetCap N : ℤ) - 4) := by omega
      rw [max_eq_right hpos]
      omega

/-- Width-contact inequality for an actual `K₄`-free ambient graph, with the
cap-based identity `W + 2 * D ≤ (2 * C - 8) * N + E + 2 * X`. -/
theorem graph_width_contact_inequality {N : ℕ} (G : SimpleGraph (Fin N))
    (hn : 67 ≤ N) (_h4 : G.CliqueFree 4) (active : Fin N → Prop) :
    graphWidth G + 2 * graphDebt G active ≤
      widthBase N + graphMarkedExcess G active +
        2 * (∑ v : Fin N, graphPureExcess G active v) :=
  width_contact_inequality_of_vertices N hn _ _ _ _
    (graphWidthVertexData G active)

/-- The exact slack in the raw width-contact upper bound. Inactive marked
incidences and inactive degrees below C−4 both contribute to it. -/
noncomputable def graphWidthSlack {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) : ℤ :=
  ∑ v : Fin N, if active v then 0 else
    (graphMarkedDegree G v : ℤ) +
      2 * max 0 (((safeSetCap N : ℤ) - 4) - graphDegree G v)

theorem graphWidthSlack_nonneg {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) : 0 ≤ graphWidthSlack G active := by
  apply Finset.sum_nonneg
  intro v _
  split
  · exact le_rfl
  · have h := le_max_left (0 : ℤ) (((safeSetCap N : ℤ) - 4) - graphDegree G v)
    omega

/-- Ambient crossing marks are already included in the inactive marked
degree part of the slack. They need not be charged in the width price. -/
theorem graphCrossingMarks_le_widthSlack {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) : graphCrossingMarks G active ≤ graphWidthSlack G active := by
  classical
  let term (x y : Fin N) : ℤ :=
    if active x ∧ graphMarkedAdj G x y ∧ ¬ active y then 1 else 0
  have row (x : Fin N) :
      (if active x then (graphCrossingMarkedAt G active x : ℤ) else 0) = ∑ y, term x y := by
    by_cases hx : active x
    · simp only [hx, if_true, term, true_and, Finset.sum_boole]
      unfold graphCrossingMarkedAt gcount graphSupport
      congr 2
      ext y
      simp
    · simp [term, hx]
  unfold graphCrossingMarks graphWidthSlack
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : active y
  · simp [term, hy]
  simp only [hy, if_false]
  have bound : (∑ x, term x y) ≤ (graphMarkedDegree G y : ℤ) := by
    unfold graphMarkedDegree gcount graphSupport
    rw [← Finset.sum_boole]
    apply Finset.sum_le_sum
    intro x _
    by_cases h : active x ∧ graphMarkedAdj G x y ∧ ¬ active y
    · have edge : graphMarkedAdj G y x := by
        obtain ⟨xy,z,zx,zy⟩ := h.2.1
        exact ⟨xy.symm,z,zy,zx⟩
      simp [term, h, edge]
    · simp [term, h]
      split <;> omega
  have nonneg := le_max_left (0 : ℤ) (((safeSetCap N : ℤ) - 4) - graphDegree G y)
  omega

theorem graph_width_contact_identity {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) :
    graphWidth G + 2 * graphDebt G active + graphWidthSlack G active =
      widthBase N + graphMarkedExcess G active + 2 * (∑ v, graphPureExcess G active v) := by
  have point (v : Fin N) :
      graphWidthTerm G active v +
        (if active v then 0 else (graphMarkedDegree G v : ℤ) +
          2 * max 0 (((safeSetCap N : ℤ) - 4) - graphDegree G v)) =
        capWidthCoeff N + (if active v then (graphMarkedDegree G v : ℤ) - 8 else 0) +
          2 * graphPureExcess G active v := by
    have d : (graphDegree G v : ℤ) = graphMarkedDegree G v + graphBareDegree G v := by
      have h := graphDegree_split G v
      exact_mod_cast h.symm
    by_cases a : active v
    · simp [a, graphWidthTerm, graphContactDebtAt, capWidthCoeff, graphPureExcess]
      omega
    · simp [a, graphWidthTerm, graphContactDebtAt, capWidthCoeff, graphPureExcess]
      omega
  have total := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin N)))
    rfl (fun v _ => point v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, graphWidthTerm_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  unfold graphWidthSlack graphMarkedExcess widthBase
  rw [mul_comm (capWidthCoeff N)]
  exact total

/-- Graph width-contact inequality written with the induced marked excess `e`
and the explicit crossing-mark term `crossing`. -/
theorem graph_width_contact_inequality_induced {N : ℕ}
    (G : SimpleGraph (Fin N)) (hn : 67 ≤ N) (_h4 : G.CliqueFree 4)
    (active : Fin N → Prop) :
    graphWidth G + 2 * graphDebt G active ≤
      widthBase N + graphInducedExcess G active +
        graphCrossingMarks G active +
        2 * (∑ v : Fin N, graphPureExcess G active v) := by
  have h := graph_width_contact_inequality G hn _h4 active
  have hE := graphMarkedExcess_eq_induced_add_crossing G active
  linarith

/-- Exact order-67 graph width-contact inequality `W + 2D ≤ 1206 + E + 2X`
when `H 67 = 14`, with `E` the full ambient marked excess. -/
theorem graph_width_contact_inequality_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) (active : Fin 67 → Prop) :
    graphWidth G + 2 * graphDebt G active ≤
      1206 + graphMarkedExcess G active +
        2 * (∑ v : Fin 67, graphPureExcess G active v) := by
  have h := graph_width_contact_inequality G (by decide) h4 active
  have hC := safeSetCap_at_67 hH
  simpa [widthBase, capWidthCoeff, hC] using h

/-- Exact order-67 graph width-contact inequality with induced excess `e` and
the crossing-mark term kept explicit. -/
theorem graph_width_contact_inequality_induced_at_67
    (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) (active : Fin 67 → Prop) :
    graphWidth G + 2 * graphDebt G active ≤
      1206 + graphInducedExcess G active + graphCrossingMarks G active +
        2 * (∑ v : Fin 67, graphPureExcess G active v) := by
  have h := graph_width_contact_inequality_induced G (by decide) h4 active
  have hC := safeSetCap_at_67 hH
  simpa [widthBase, capWidthCoeff, hC] using h

/-- At order 67 the unclipped debt term recovers the order-67 `5 - b` term
when `H 67 = 14`. -/
theorem graphContactDebtAt_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67)) (active : Fin 67 → Prop) (v : Fin 67) :
    graphContactDebtAt G active v =
      if active v then 5 - (graphBareDegree G v : ℤ) else 0 := by
  have hC := safeSetCap_at_67 hH
  unfold graphContactDebtAt
  simp [hC]

/-- At order 67 the sum debt recovers `5 * |active| - ∑_{active} bareDegree`
when `H 67 = 14`. -/
theorem graphDebt_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67)) (active : Fin 67 → Prop) :
    graphDebt G active =
      5 * activeCount 67 active -
        ∑ v : Fin 67, if active v then (graphBareDegree G v : ℤ) else 0 := by
  classical
  have hC := safeSetCap_at_67 hH
  unfold graphDebt graphContactDebtAt
  have hfun :
      (fun v : Fin 67 =>
          if active v then (safeSetCap 67 : ℤ) - 8 - (graphBareDegree G v : ℤ) else 0) =
        (fun v : Fin 67 =>
          if active v then 5 - (graphBareDegree G v : ℤ) else 0) := by
    funext v
    rw [hC]
    by_cases hv : active v <;> simp [hv]
  rw [hfun]
  have hsplit :
      (∑ v : Fin 67, if active v then 5 - (graphBareDegree G v : ℤ) else 0) =
        (∑ v : Fin 67, if active v then (5 : ℤ) else 0) -
          (∑ v : Fin 67, if active v then (graphBareDegree G v : ℤ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : active v <;> simp [hv]
  rw [hsplit]
  congr 1
  have hfive :
      (∑ v : Fin 67, if active v then (5 : ℤ) else 0) =
        5 * activeCount 67 active := by
    calc
      (∑ v : Fin 67, if active v then (5 : ℤ) else 0)
          = ∑ v ∈ Finset.univ.filter active, (5 : ℤ) := by
              rw [Finset.sum_filter]
      _ = ((Finset.univ.filter active).card : ℤ) * 5 := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ = 5 * activeCount 67 active := by
              unfold activeCount
              ring
  exact hfive

/-- Nonnegativity of the unclipped debt term under the degree cap and the
active marked-degree lower bound `8 ≤ markedDegree`.  This is the exact
condition under which the cap formula `C - 8 - b` is nonnegative; without it
the unclipped expression can be negative, so it is kept as an explicit
hypothesis. -/
theorem graphContactDebtAt_nonneg {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) (v : Fin N)
    (hdeg : graphDegree G v ≤ safeSetCap N)
    (hmark : active v → 8 ≤ graphMarkedDegree G v) :
    0 ≤ graphContactDebtAt G active v := by
  unfold graphContactDebtAt
  by_cases hv : active v
  · simp only [hv, if_true]
    have hdm : (graphDegree G v : ℤ) =
        (graphMarkedDegree G v : ℤ) + (graphBareDegree G v : ℤ) := by
      have h := graphDegree_split G v
      exact_mod_cast h.symm
    have hdegI : (graphDegree G v : ℤ) ≤ (safeSetCap N : ℤ) := by exact_mod_cast hdeg
    have hmarkI : (8 : ℤ) ≤ (graphMarkedDegree G v : ℤ) := by exact_mod_cast hmark hv
    omega
  · simp [hv]

theorem graphContactDebtAt_le {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) (v : Fin N) :
    graphContactDebtAt G active v ≤ maxDebtPerVertex N := by
  unfold graphContactDebtAt maxDebtPerVertex
  by_cases h : active v
  · simp only [h, if_true]
    have hb : (0 : ℤ) ≤ (graphBareDegree G v : ℤ) := by positivity
    have h1 : (safeSetCap N : ℤ) - 8 - (graphBareDegree G v : ℤ) ≤
        (safeSetCap N : ℤ) - 8 := by omega
    exact le_trans h1 (le_max_right _ _)
  · simp only [h, if_false]
    exact le_max_left _ _

/-- Graph-level contact data.  The local excess/debt bounds are derived from
the graph degree cap and the active marked-degree lower bound; the remaining
dual-price inequality is carried as the explicit graph-incidence hypothesis
`price_bound`. -/
structure GraphContactData {N : ℕ} (G : SimpleGraph (Fin N)) where
  /-- The active-vertex predicate. -/
  active : Fin N → Prop
  /-- Degree cap, giving the per-vertex pure-excess cap. -/
  degree_le_cap : ∀ v : Fin N, graphDegree G v ≤ degreeCap N
  /-- Active vertices have marked degree at least eight, ensuring that the
  unclipped debt `C - 8 - b` is nonnegative. -/
  active_marked_ge_eight : ∀ v : Fin N, active v → 8 ≤ graphMarkedDegree G v
  /-- The residual dual contact-price bound on the graph-derived totals. -/
  price_bound :
    contactLocalPrice N
      (∑ v : Fin N, graphPureExcess G active v)
      (∑ v : Fin N, graphContactDebtAt G active v) ≤ (contactRhs N : ℤ)

/-- Total pure excess derived from a graph contact datum. -/
noncomputable def GraphContactData.excess {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : GraphContactData G) : ℤ :=
  ∑ v : Fin N, graphPureExcess G data.active v

/-- Total debt derived from a graph contact datum. -/
noncomputable def GraphContactData.debt {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : GraphContactData G) : ℤ :=
  ∑ v : Fin N, graphContactDebtAt G data.active v

/-- A graph contact datum yields `ContactScalarFeasible` for its derived
totals. -/
theorem GraphContactData.toContactScalarFeasible {N : ℕ}
    {G : SimpleGraph (Fin N)} (data : GraphContactData G) (_hn : 67 ≤ N) :
    ContactScalarFeasible N data.excess data.debt := by
  refine ⟨?_, ?_, ?_, ?_, data.price_bound⟩
  · unfold GraphContactData.excess
    exact Finset.sum_nonneg fun v _ => graphPureExcess_nonneg G data.active v
  · unfold GraphContactData.debt
    refine Finset.sum_nonneg fun v _ => ?_
    have hdeg : graphDegree G v ≤ safeSetCap N := by
      simpa [degreeCap] using data.degree_le_cap v
    exact graphContactDebtAt_nonneg G data.active v hdeg
      (fun hv => data.active_marked_ge_eight v hv)
  · unfold GraphContactData.excess
    calc
      (∑ v : Fin N, graphPureExcess G data.active v)
          ≤ ∑ v : Fin N, maxExcessPerVertex N :=
            Finset.sum_le_sum fun v _ =>
              graphPureExcess_le_cap G data.active data.degree_le_cap v
      _ = excessCapacity N := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            unfold excessCapacity
            ring
  · unfold GraphContactData.debt
    calc
      (∑ v : Fin N, graphContactDebtAt G data.active v)
          ≤ ∑ v : Fin N, maxDebtPerVertex N :=
            Finset.sum_le_sum fun v _ => graphContactDebtAt_le G data.active v
      _ = debtCapacity N := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            unfold debtCapacity
            ring

/-- Contact inequality for an actual `K₄`-free ambient graph equipped with a
`GraphContactData` datum. -/
theorem graph_contact_inequality {N : ℕ} (G : SimpleGraph (Fin N))
    (hn : 67 ≤ N) (_h4 : G.CliqueFree 4) (data : GraphContactData G) :
    (contactCoeffX N : ℤ) * data.excess +
      (contactCoeffD N : ℤ) * data.debt ≤ (contactRhs N : ℤ) :=
  contact_inequality_of_scalar N hn data.excess data.debt
    (data.toContactScalarFeasible hn)

/-- Exact order-67 graph contact inequality when `H 67 = 14`. -/
theorem graph_contact_inequality_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) (data : GraphContactData G) :
    26 * data.excess + 17 * data.debt ≤ 2856 := by
  have h := graph_contact_inequality G (by decide) h4 data
  have hC := safeSetCap_at_67 hH
  simpa [contactCoeffX, contactCoeffD, contactRhs, hC] using h

end GraphIncidenceBridge

section ContactDualPrice

/-! ### Parametric contact objects and dual price certificates

This section generalizes the order-67 `ContactBridge` / `ContactBounds`
contact objects (`contactB`, `contactU`, `contactLambda2`) and the local
dual-price aggregation of `ExcessDebt34` / `CapPrice34`.  The key graph
identity is the antisymmetry of the pair charge on bare edges, which cancels
the pairwise terms after summing the vertex price inequalities.
-/

/-- The ambient bare-edge relation is symmetric. -/
theorem graphBare_symm {N : ℕ} (G : SimpleGraph (Fin N)) {u v : Fin N}
    (h : graphBare G u v) : graphBare G v u := by
  rcases h with ⟨huv, hno⟩
  refine ⟨G.adj_symm huv, ?_⟩
  rintro ⟨w, hwv, hwu⟩
  exact hno ⟨w, hwu, hwv⟩

/-- Forbidden contacts from an outsider `x` into the neighbourhood of `v`. -/
noncomputable def graphContactB {N : ℕ} (G : SimpleGraph (Fin N))
    (v x : Fin N) : ℕ :=
  (Finset.univ.filter (fun y : Fin N => G.Adj v y ∧ graphBare G x y)).card

/-- Common neighbours of `v` and `x`. -/
noncomputable def graphCommonNeighbours {N : ℕ} (G : SimpleGraph (Fin N))
    (v x : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun z : Fin N => G.Adj v z ∧ G.Adj x z)

/-- Nonisolated common neighbours of `v` and `x`, matching `contactU`. -/
noncomputable def graphContactU {N : ℕ} (G : SimpleGraph (Fin N))
    (v x : Fin N) : ℕ :=
  ((graphCommonNeighbours G v x).filter (fun y : Fin N =>
    ∃ z ∈ graphCommonNeighbours G v x, G.Adj y z)).card

/-- Twice the clipped contact, matching `contactLambda2`. -/
noncomputable def graphContactLambda2 {N : ℕ} (G : SimpleGraph (Fin N))
    (v x : Fin N) : ℕ :=
  min 4 (2 * graphContactB G v x + graphContactU G v x)

/-- Outsiders of a root, matching `coverOutsiders`. -/
noncomputable def graphCoverOutsiders {N : ℕ} (G : SimpleGraph (Fin N))
    (v : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun x : Fin N => x ≠ v ∧ ¬ G.Adj v x)

/-- The rooted contact floor sum. -/
noncomputable def graphContactFloorSum {N : ℕ} (G : SimpleGraph (Fin N))
    (v : Fin N) : ℤ :=
  ∑ x ∈ graphCoverOutsiders G v, (graphContactLambda2 G v x : ℤ)

theorem graphContactLambda2_le {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) :
    graphContactLambda2 G v x ≤ 2 * graphContactB G v x + graphContactU G v x :=
  min_le_right _ _

theorem graphContactLambda2_le_four {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) :
    graphContactLambda2 G v x ≤ 4 :=
  min_le_left _ _

theorem graphContactB_le_bareDegree {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) :
    graphContactB G v x ≤ graphBareDegree G x := by
  unfold graphContactB graphBareDegree
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact hy.2

theorem graphContactB_le_degree {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) :
    graphContactB G v x ≤ graphDegree G v := by
  unfold graphContactB graphDegree
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact hy.1

theorem graphContactU_le_common {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) :
    graphContactU G v x ≤ (graphCommonNeighbours G v x).card :=
  Finset.card_filter_le _ _

/-- Twice the unclipped contact cost `2 B + U`. -/
noncomputable def graphContactCost {N : ℕ} (G : SimpleGraph (Fin N))
    (v x : Fin N) : ℕ :=
  2 * graphContactB G v x + graphContactU G v x

/-- Contact fuel: the part of the unclipped contact cost above the clipping
threshold `4`, generalizing the `cost - 4` fuel of `FuelTight`. -/
noncomputable def graphContactFuel {N : ℕ} (G : SimpleGraph (Fin N))
    (v x : Fin N) : ℕ :=
  max 0 (graphContactCost G v x - 4)

theorem graphContactFuel_le_cost {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) :
    graphContactFuel G v x ≤ graphContactCost G v x := by
  unfold graphContactFuel
  exact Nat.max_le.mpr ⟨Nat.zero_le _, Nat.sub_le _ _⟩

/-- Tight fuel identity: clipped contact plus fuel is the full contact cost.
This is the parametric form of the cost/fuel split in `FuelTight`. -/
theorem graphContactCost_eq_lambda2_add_fuel {N : ℕ} (G : SimpleGraph (Fin N))
    (v x : Fin N) :
    (graphContactCost G v x : ℤ) =
      (graphContactLambda2 G v x : ℤ) + (graphContactFuel G v x : ℤ) := by
  simp only [graphContactCost, graphContactLambda2, graphContactFuel]
  by_cases h : 2 * graphContactB G v x + graphContactU G v x ≤ 4
  · have hmin : min 4 (2 * graphContactB G v x + graphContactU G v x) =
        2 * graphContactB G v x + graphContactU G v x := min_eq_right h
    have hsub : 2 * graphContactB G v x + graphContactU G v x - 4 = 0 :=
      Nat.sub_eq_zero_of_le h
    rw [hmin, hsub]
    simp
  · have hge : 4 ≤ 2 * graphContactB G v x + graphContactU G v x :=
      Nat.le_of_not_ge h
    have hmin : min 4 (2 * graphContactB G v x + graphContactU G v x) = 4 :=
      min_eq_left hge
    have hmax : max 0 (2 * graphContactB G v x + graphContactU G v x - 4) =
        2 * graphContactB G v x + graphContactU G v x - 4 :=
      Nat.max_eq_right (Nat.zero_le _)
    rw [hmin, hmax]
    have hsum : 4 + (2 * graphContactB G v x + graphContactU G v x - 4) =
        2 * graphContactB G v x + graphContactU G v x :=
      Nat.add_sub_of_le hge
    have hcast : ((2 * graphContactB G v x + graphContactU G v x : ℕ) : ℤ) =
        (4 : ℤ) +
          ((2 * graphContactB G v x + graphContactU G v x - 4 : ℕ) : ℤ) := by
      have hc := congrArg (fun n : ℕ => (n : ℤ)) hsum.symm
      push_cast at hc
      exact hc
    rw [hcast]
    norm_num

/-- Sum of graph contact fuel over the outsiders of a root. -/
noncomputable def graphContactFuelSum {N : ℕ} (G : SimpleGraph (Fin N))
    (v : Fin N) : ℤ :=
  ∑ x ∈ graphCoverOutsiders G v, (graphContactFuel G v x : ℤ)

/-- Antisymmetry of a pair charge on bare edges.  This is the parametric
version of `antisymm_total` used in the order-67 price certificates. -/
theorem sum_bare_charge_nonpos {N : ℕ} (G : SimpleGraph (Fin N))
    (charge : Fin N → Fin N → ℤ)
    (hanti : ∀ x y : Fin N, charge x y + charge y x ≤ 0) :
    (∑ x : Fin N, ∑ y : Fin N,
      if graphBare G x y then charge x y else 0) ≤ 0 := by
  let f : Fin N → Fin N → ℤ := fun x y =>
    if graphBare G x y then charge x y else 0
  have hsym : ∀ x y : Fin N, f y x = if graphBare G x y then charge y x else 0 := by
    intro x y
    unfold f
    by_cases h : graphBare G x y
    · have hs : graphBare G y x := graphBare_symm G h
      simp [h, hs]
    · have hs : ¬ graphBare G y x := fun h' => h (graphBare_symm G h')
      simp [h, hs]
  have hpair : ∀ x y : Fin N, f x y + f y x ≤ 0 := by
    intro x y
    rw [hsym x y]
    by_cases h : graphBare G x y
    · simp [f, h, hanti x y]
    · simp [f, h]
  have hdouble : 2 * (∑ x : Fin N, ∑ y : Fin N, f x y) ≤ 0 := by
    have hswap : (∑ x : Fin N, ∑ y : Fin N, f x y) =
        ∑ x : Fin N, ∑ y : Fin N, f y x := by
      rw [Finset.sum_comm]
    calc
      2 * (∑ x : Fin N, ∑ y : Fin N, f x y)
          = (∑ x : Fin N, ∑ y : Fin N, f x y) +
              (∑ x : Fin N, ∑ y : Fin N, f y x) := by
            rw [hswap]
            ring
      _ = ∑ x : Fin N, ∑ y : Fin N, (f x y + f y x) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.sum_add_distrib]
      _ ≤ ∑ x : Fin N, ∑ y : Fin N, (0 : ℤ) :=
            Finset.sum_le_sum fun x _ =>
              Finset.sum_le_sum fun y _ => hpair x y
      _ = 0 := by simp
  change (∑ x : Fin N, ∑ y : Fin N, f x y) ≤ 0
  omega

/-- A vertex-indexed dual contact-price certificate on an ambient graph.

The field `local_price` is the generalized vertex inequality of
`ExcessDebt34.vertex`; `charge_antisymm` is the pairwise antisymmetry checked
by `CapPrice34`; `price_total_le` is the remaining aggregate price budget
(generalizing `term_total` plus the numerical row check). -/
structure ContactDualCertificate {N : ℕ} (G : SimpleGraph (Fin N)) where
  active : Fin N → Prop
  degree_le_cap : ∀ v : Fin N, graphDegree G v ≤ degreeCap N
  active_marked_ge_eight : ∀ v : Fin N, active v → 8 ≤ graphMarkedDegree G v
  priceAt : Fin N → ℤ
  charge : Fin N → Fin N → ℤ
  local_price : ∀ x : Fin N,
    (contactCoeffX N : ℤ) * graphPureExcess G active x +
        (contactCoeffD N : ℤ) * graphContactDebtAt G active x ≤
      priceAt x + ∑ y : Fin N, if graphBare G x y then charge x y else 0
  charge_antisymm : ∀ x y : Fin N, charge x y + charge y x ≤ 0
  price_total_le : (∑ x : Fin N, priceAt x) ≤ (contactRhs N : ℤ)

/-- A dual contact-price certificate yields a `GraphContactData` datum. -/
noncomputable def ContactDualCertificate.toGraphContactData {N : ℕ}
    {G : SimpleGraph (Fin N)} (cert : ContactDualCertificate G) :
    GraphContactData G where
  active := cert.active
  degree_le_cap := cert.degree_le_cap
  active_marked_ge_eight := cert.active_marked_ge_eight
  price_bound := by
    have hlocal :
        contactLocalPrice N
            (∑ v : Fin N, graphPureExcess G cert.active v)
            (∑ v : Fin N, graphContactDebtAt G cert.active v) ≤
          (∑ x : Fin N, cert.priceAt x) +
            (∑ x : Fin N, ∑ y : Fin N,
              if graphBare G x y then cert.charge x y else 0) := by
      calc
        contactLocalPrice N
            (∑ v : Fin N, graphPureExcess G cert.active v)
            (∑ v : Fin N, graphContactDebtAt G cert.active v)
            = ∑ x : Fin N,
                ((contactCoeffX N : ℤ) * graphPureExcess G cert.active x +
                  (contactCoeffD N : ℤ) * graphContactDebtAt G cert.active x) := by
              unfold contactLocalPrice
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ ∑ x : Fin N,
              (cert.priceAt x +
                ∑ y : Fin N, if graphBare G x y then cert.charge x y else 0) :=
              Finset.sum_le_sum fun x _ => cert.local_price x
        _ = (∑ x : Fin N, cert.priceAt x) +
              (∑ x : Fin N, ∑ y : Fin N,
                if graphBare G x y then cert.charge x y else 0) := by
              rw [Finset.sum_add_distrib]
    have hcharge :=
      sum_bare_charge_nonpos G cert.charge cert.charge_antisymm
    have htotal := cert.price_total_le
    linarith

/-- Parametric contact inequality from a graph dual-price certificate. -/
theorem contact_inequality_of_dual_certificate {N : ℕ}
    (G : SimpleGraph (Fin N)) (hn : 67 ≤ N) (h4 : G.CliqueFree 4)
    (cert : ContactDualCertificate G) :
    (contactCoeffX N : ℤ) *
        (∑ v : Fin N, graphPureExcess G cert.active v) +
      (contactCoeffD N : ℤ) *
        (∑ v : Fin N, graphContactDebtAt G cert.active v) ≤
      (contactRhs N : ℤ) :=
  graph_contact_inequality G hn h4 cert.toGraphContactData

/-- Exact order-67 contact inequality from a graph dual-price certificate
when `H 67 = 14`. -/
theorem contact_inequality_of_dual_certificate_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) (cert : ContactDualCertificate G) :
    26 * (∑ v : Fin 67, graphPureExcess G cert.active v) +
      17 * (∑ v : Fin 67, graphContactDebtAt G cert.active v) ≤ 2856 := by
  have h := contact_inequality_of_dual_certificate G (by decide) h4 cert
  have hC := safeSetCap_at_67 hH
  simpa [contactCoeffX, contactCoeffD, contactRhs, hC] using h

/-- Floor/fuel incidence data generalizing the order-67 `ContactFloor` /
`FuelTight` layer.  `floor` is bounded by the rooted contact floor sum, `fuel`
by the rooted contact-fuel sum, and the remaining fields are the local price
rows and aggregate budget needed for the dual certificate. -/
structure ContactFloorFuelCertificate {N : ℕ} (G : SimpleGraph (Fin N)) where
  active : Fin N → Prop
  degree_le_cap : ∀ v : Fin N, graphDegree G v ≤ degreeCap N
  active_marked_ge_eight : ∀ v : Fin N, active v → 8 ≤ graphMarkedDegree G v
  charge : Fin N → Fin N → ℤ
  floor : Fin N → ℤ
  fuel : Fin N → ℤ
  floor_le_contactFloorSum : ∀ v : Fin N, floor v ≤ graphContactFloorSum G v
  fuel_le_contactFuelSum : ∀ v : Fin N, fuel v ≤ graphContactFuelSum G v
  local_price : ∀ x : Fin N,
    (contactCoeffX N : ℤ) * graphPureExcess G active x +
        (contactCoeffD N : ℤ) * graphContactDebtAt G active x ≤
      (floor x + fuel x) +
        ∑ y : Fin N, if graphBare G x y then charge x y else 0
  charge_antisymm : ∀ x y : Fin N, charge x y + charge y x ≤ 0
  total_budget : (∑ x : Fin N, (floor x + fuel x)) ≤ (contactRhs N : ℤ)

/-- A floor/fuel certificate yields a `ContactDualCertificate`. -/
noncomputable def ContactFloorFuelCertificate.toContactDualCertificate {N : ℕ}
    {G : SimpleGraph (Fin N)} (data : ContactFloorFuelCertificate G) :
    ContactDualCertificate G where
  active := data.active
  degree_le_cap := data.degree_le_cap
  active_marked_ge_eight := data.active_marked_ge_eight
  priceAt := fun x => data.floor x + data.fuel x
  charge := data.charge
  local_price := data.local_price
  charge_antisymm := data.charge_antisymm
  price_total_le := data.total_budget

/-- Parametric contact inequality from a floor/fuel incidence certificate. -/
theorem contact_inequality_of_floor_fuel {N : ℕ}
    (G : SimpleGraph (Fin N)) (hn : 67 ≤ N) (h4 : G.CliqueFree 4)
    (data : ContactFloorFuelCertificate G) :
    (contactCoeffX N : ℤ) *
        (∑ v : Fin N, graphPureExcess G data.active v) +
      (contactCoeffD N : ℤ) *
        (∑ v : Fin N, graphContactDebtAt G data.active v) ≤
      (contactRhs N : ℤ) :=
  contact_inequality_of_dual_certificate G hn h4 data.toContactDualCertificate

/-- Exact order-67 contact inequality from a floor/fuel certificate when
`H 67 = 14`. -/
theorem contact_inequality_of_floor_fuel_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) (data : ContactFloorFuelCertificate G) :
    26 * (∑ v : Fin 67, graphPureExcess G data.active v) +
      17 * (∑ v : Fin 67, graphContactDebtAt G data.active v) ≤ 2856 := by
  have h := contact_inequality_of_floor_fuel G (by decide) h4 data
  have hC := safeSetCap_at_67 hH
  simpa [contactCoeffX, contactCoeffD, contactRhs, hC] using h

/-! ### Actual graph repair/fuel incidence

These definitions mirror the order-67 `ContactFloor`, `Fuel` and
`FuelAssignment` objects on an ambient `SimpleGraph (Fin N)`. -/

/-- A vertex outside the root and not adjacent to it. -/
def graphOutsider {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) : Prop :=
  x ≠ v ∧ ¬ G.Adj v x

/-- A triangle in the ambient graph. -/
def graphTri {N : ℕ} (G : SimpleGraph (Fin N)) (x y z : Fin N) : Prop :=
  G.Adj x y ∧ G.Adj y z ∧ G.Adj z x

/-- A central vertex for `(v, x)`: adjacent to `v`, `x`, and a common
neighbour of `v` and `x`. -/
def graphCentral {N : ℕ} (G : SimpleGraph (Fin N)) (v x y : Fin N) : Prop :=
  G.Adj v y ∧ G.Adj x y ∧ ∃ z, G.Adj v z ∧ G.Adj x z ∧ G.Adj y z

/-- `x` can be adjoined to the set `A` without creating a bare edge or a
triangle. -/
def graphFits {N : ℕ} (G : SimpleGraph (Fin N)) (A : Fin N → Prop)
    (x : Fin N) : Prop :=
  (∀ y : Fin N, A y → ¬ graphBare G x y) ∧
    (∀ y : Fin N, A y → ∀ z : Fin N, A z → ¬ graphTri G x y z)

/-- A repair of the anchor `y` for the root `v` and outsider `x`. -/
def graphRepair {N : ℕ} (G : SimpleGraph (Fin N)) (v x y : Fin N) : Prop :=
  graphOutsider G v x ∧ G.Adj v y ∧ G.Adj x y ∧
    graphFits G (fun z : Fin N => G.Adj v z ∧ z ≠ y) x

/-- Repair weight at anchor `y`. -/
noncomputable def graphWeightAt {N : ℕ} (G : SimpleGraph (Fin N))
    (v x y : Fin N) : ℤ :=
  if graphRepair G v x y then (if graphBare G x y then 2 else 1) else 0

theorem graphWeightAt_nonneg {N : ℕ} (G : SimpleGraph (Fin N))
    (v x y : Fin N) : 0 ≤ graphWeightAt G v x y := by
  unfold graphWeightAt
  split_ifs <;> norm_num

theorem graphRepair_outsider {N : ℕ} (G : SimpleGraph (Fin N)) {v x y : Fin N}
    (h : graphRepair G v x y) : graphOutsider G v x :=
  h.1

/-- Saturated repair columns at a root. -/
def graphFullColumns {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : Prop :=
  ∀ i : Fin N, G.Adj v i → (∑ x : Fin N, graphWeightAt G v x i) = 2

/-- Clean supports at a root, matching `FuelClean.CleanSupports`. -/
def graphCleanSupports {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : Prop :=
  ∀ a x y : Fin N, G.Adj v a → graphOutsider G v x → graphOutsider G v y →
    G.Adj x a → G.Adj y a → G.Adj x y →
      ¬ graphCentral G v x a → ¬ graphCentral G v y a → graphBare G v a

/-- Actual graph incidence data for the floor/fuel certificate.  The floor and
fuel are the graph's rooted contact-floor and contact-fuel sums; the repair
column/support conditions mirror `ContactFloor`/`Fuel`/`FuelAssignment`; the
local price rows and aggregate budget remain the explicit residual price
obligations. -/
structure ContactFloorFuelIncidence {N : ℕ} (G : SimpleGraph (Fin N)) where
  active : Fin N → Prop
  degree_le_cap : ∀ v : Fin N, graphDegree G v ≤ degreeCap N
  active_marked_ge_eight : ∀ v : Fin N, active v → 8 ≤ graphMarkedDegree G v
  charge : Fin N → Fin N → ℤ
  full_columns : ∀ v : Fin N, graphDegree G v = degreeCap N → graphFullColumns G v
  clean_supports : ∀ v : Fin N, graphDegree G v = degreeCap N → graphCleanSupports G v
  local_price : ∀ x : Fin N,
    (contactCoeffX N : ℤ) * graphPureExcess G active x +
        (contactCoeffD N : ℤ) * graphContactDebtAt G active x ≤
      (graphContactFloorSum G x + graphContactFuelSum G x) +
        ∑ y : Fin N, if graphBare G x y then charge x y else 0
  charge_antisymm : ∀ x y : Fin N, charge x y + charge y x ≤ 0
  total_budget :
    (∑ x : Fin N, (graphContactFloorSum G x + graphContactFuelSum G x)) ≤
      (contactRhs N : ℤ)

/-- Actual graph floor/fuel incidence yields a `ContactFloorFuelCertificate`. -/
noncomputable def ContactFloorFuelIncidence.toContactFloorFuelCertificate {N : ℕ}
    {G : SimpleGraph (Fin N)} (data : ContactFloorFuelIncidence G) :
    ContactFloorFuelCertificate G where
  active := data.active
  degree_le_cap := data.degree_le_cap
  active_marked_ge_eight := data.active_marked_ge_eight
  charge := data.charge
  floor := graphContactFloorSum G
  fuel := graphContactFuelSum G
  floor_le_contactFloorSum := fun _ => le_rfl
  fuel_le_contactFuelSum := fun _ => le_rfl
  local_price := data.local_price
  charge_antisymm := data.charge_antisymm
  total_budget := data.total_budget

/-- Parametric contact inequality from actual graph floor/fuel incidence. -/
theorem contact_inequality_of_floor_fuel_incidence {N : ℕ}
    (G : SimpleGraph (Fin N)) (hn : 67 ≤ N) (h4 : G.CliqueFree 4)
    (data : ContactFloorFuelIncidence G) :
    (contactCoeffX N : ℤ) *
        (∑ v : Fin N, graphPureExcess G data.active v) +
      (contactCoeffD N : ℤ) *
        (∑ v : Fin N, graphContactDebtAt G data.active v) ≤
      (contactRhs N : ℤ) :=
  contact_inequality_of_floor_fuel G hn h4 data.toContactFloorFuelCertificate

/-- Exact order-67 contact inequality from actual graph floor/fuel incidence
when `H 67 = 14`. -/
theorem contact_inequality_of_floor_fuel_incidence_at_67
    (hH : Erdos151.H 67 = 14) (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) (data : ContactFloorFuelIncidence G) :
    26 * (∑ v : Fin 67, graphPureExcess G data.active v) +
      17 * (∑ v : Fin 67, graphContactDebtAt G data.active v) ≤ 2856 := by
  have h := contact_inequality_of_floor_fuel_incidence G (by decide) h4 data
  have hC := safeSetCap_at_67 hH
  simpa [contactCoeffX, contactCoeffD, contactRhs, hC] using h

end ContactDualPrice

section PriceConstructionTheory

/-! ### Parametric price/construction theory

This section mirrors the structural part of the order-67
`Fuel`, `FuelAssignment`, `FuelClean`, `ActiveFive` and `HistoricContacts`
modules.  The finite order-67 census/price tables remain conditional inputs;
the graph-theoretic repair, reverse-payment, matching and purity arguments are
proved for an arbitrary ambient graph. -/

open scoped Classical
open Finset

theorem gcount_congr {N : ℕ} {A B : Fin N → Prop} (h : ∀ x, A x ↔ B x) :
    gcount A = gcount B := by
  unfold gcount graphSupport
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h x

theorem gcount_mono {N : ℕ} {A B : Fin N → Prop} (h : ∀ x, A x → B x) :
    gcount A ≤ gcount B := by
  unfold gcount graphSupport
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact h x hx

theorem gcount_empty {N : ℕ} {A : Fin N → Prop} (h : ∀ x, ¬ A x) :
    gcount A = 0 := by
  unfold gcount graphSupport
  have hf : Finset.univ.filter A = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _ hx
    exact h x hx
  rw [hf]
  simp

theorem gcount_all {N : ℕ} :
    gcount (fun _ : Fin N => True) = N := by
  unfold gcount graphSupport
  simp

theorem gcount_singleton {N : ℕ} (v : Fin N) :
    gcount (fun x : Fin N => x = v) = 1 := by
  unfold gcount graphSupport
  rw [Finset.card_eq_one]
  exact ⟨v, by ext x; simp⟩

theorem gcount_lt {N : ℕ} {S T : Fin N → Prop}
    (h : ∀ x, S x → T x) (v : Fin N) (hv : T v) (hs : ¬ S v) :
    gcount S < gcount T := by
  have hle := gcount_disjoint_le (S := S) (T := fun x : Fin N => x = v) (U := T)
    h (fun x hx => by subst hx; exact hv)
    (fun x hx e => hs (e ▸ hx))
  rw [gcount_singleton] at hle
  omega

/-- Safe-set predicate on an ambient graph, matching `Reduction.Safe`. -/
def graphSafe {N : ℕ} (G : SimpleGraph (Fin N)) (A : Fin N → Prop) : Prop :=
  (∀ x, A x → ∀ y, A y → ∀ z, A z → ¬ graphTri G x y z) ∧
    (∀ x, A x → ∀ y, A y → ¬ graphBare G x y)

/-- A cardinality cap on safe sets, with cap parameter `C`. -/
def graphCap {N : ℕ} (G : SimpleGraph (Fin N)) (C : ℕ) : Prop :=
  ∀ A : Fin N → Prop, graphSafe G A → gcount A ≤ C

/-- Fitting an outsider into a safe set preserves safety. -/
theorem graphSafe_fit {N : ℕ} {G : SimpleGraph (Fin N)} {A : Fin N → Prop}
    {x : Fin N} (s : graphSafe G A) (f : graphFits G A x) :
    graphSafe G (fun t => t = x ∨ A t) := by
  constructor
  · intro a ha b hb c hc h
    simp only [graphTri] at h
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact G.irrefl h.1
      · rcases hc with rfl | hc
        · exact G.irrefl h.2.2
        · exact f.2 _ hb _ hc h
    · rcases hb with rfl | hb
      · rcases hc with rfl | hc
        · exact G.irrefl h.2.1
        · exact f.2 _ hc _ ha ⟨h.2.1, h.2.2, h.1⟩
      · rcases hc with rfl | hc
        · exact f.2 _ ha _ hb ⟨h.2.2, h.1, h.2.1⟩
        · exact s.1 _ ha _ hb _ hc h
  · intro a ha b hb h
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact G.irrefl h.1
      · exact f.1 _ hb h
    · rcases hb with rfl | hb
      · exact f.1 _ ha (graphBare_symm G h)
      · exact s.2 _ ha _ hb h

/-- The neighbourhood of a vertex is safe in a `K₄`-free graph. -/
theorem graphSafe_neighbourhood {N : ℕ} {G : SimpleGraph (Fin N)}
    (h4 : G.CliqueFree 4) (v : Fin N) :
    graphSafe G (fun x => G.Adj v x) := by
  constructor
  · intro x hx y hy z hz h
    simp only [graphTri] at h
    let s : Finset (Fin N) := {v, x, y, z}
    have hvx : v ≠ x := G.ne_of_adj hx
    have hvy : v ≠ y := G.ne_of_adj hy
    have hvz : v ≠ z := G.ne_of_adj hz
    have hxy : x ≠ y := G.ne_of_adj h.1
    have hxz : x ≠ z := (G.ne_of_adj h.2.2).symm
    have hyz : y ≠ z := G.ne_of_adj h.2.1
    have hclique : G.IsClique (s : Set (Fin N)) := by
      intro a ha b hb hne
      have ha' : a ∈ s := by simpa using ha
      have hb' : b ∈ s := by simpa using hb
      have hmem : ∀ (t : Fin N), t ∈ s ↔ t = v ∨ t = x ∨ t = y ∨ t = z := by
        intro t
        simp [s]
      rw [hmem] at ha' hb'
      rcases ha' with rfl | rfl | rfl | rfl <;>
        rcases hb' with rfl | rfl | rfl | rfl
      all_goals
        first
        | exact (hne rfl).elim
        | exact hx | exact G.adj_symm hx
        | exact hy | exact G.adj_symm hy
        | exact hz | exact G.adj_symm hz
        | exact h.1 | exact G.adj_symm h.1
        | exact h.2.1 | exact G.adj_symm h.2.1
        | exact h.2.2 | exact G.adj_symm h.2.2
    have hcard : s.card = 4 := by
      rw [Finset.card_eq_four]
      exact ⟨v, x, y, z, hvx, hvy, hvz, hxy, hxz, hyz, rfl⟩
    exact h4 s ⟨hclique, hcard⟩
  · intro x hx y hy hbare
    exact hbare.2 ⟨v, hx, hy⟩

/-- A safe-set cap bounds every degree via the safe neighbourhood. -/
theorem graphDegree_le_of_cap {N : ℕ} {G : SimpleGraph (Fin N)} {C : ℕ}
    (h4 : G.CliqueFree 4) (cap : graphCap G C) (v : Fin N) :
    graphDegree G v ≤ C := by
  have h := cap (fun x => G.Adj v x) (graphSafe_neighbourhood h4 v)
  simpa [graphDegree, gcount, graphSupport] using h

/-- High vertex: bare degree at least the safe-cap-derived threshold
`highDegreeThreshold N = H N - 8`.  At `N = 67` with `H 67 = 14` this is the
order-67 threshold `6`. -/
def graphHigh {N : ℕ} (G : SimpleGraph (Fin N)) (x : Fin N) : Prop :=
  highDegreeThreshold N ≤ graphBareDegree G x

/-- Exact order-67 high-degree criterion when `H 67 = 14`. -/
theorem graphHigh_iff_six_at_67 {G : SimpleGraph (Fin 67)} (x : Fin 67)
    (hH : Erdos151.H 67 = 14) :
    graphHigh G x ↔ 6 ≤ graphBareDegree G x := by
  unfold graphHigh highDegreeThreshold
  omega

/-- The high-degree threshold is exactly the safe-set cap minus seven. -/
theorem highDegreeThreshold_eq_safeSetCap_sub_seven (N : ℕ) :
    highDegreeThreshold N = safeSetCap N - 7 := by
  unfold highDegreeThreshold safeSetCap
  omega

/-- Number of high bare neighbours of a vertex. -/
noncomputable def graphHighBare {N : ℕ} (G : SimpleGraph (Fin N))
    (v : Fin N) : ℕ :=
  gcount (fun x : Fin N => graphBare G v x ∧ graphHigh G x)

/-- Number of high marked neighbours of a vertex. -/
noncomputable def graphHighMarked {N : ℕ} (G : SimpleGraph (Fin N))
    (v : Fin N) : ℕ :=
  gcount (fun x : Fin N => graphMarkedAdj G v x ∧ graphHigh G x)

/-- Total number of high vertices. -/
noncomputable def graphHighCount {N : ℕ} (G : SimpleGraph (Fin N)) : ℕ :=
  gcount (fun x : Fin N => graphHigh G x)

/-- A `K₄` vertex centered at `a` with a triangle on `x,y,z`. -/
theorem graphCliqueFour_false {N : ℕ} {G : SimpleGraph (Fin N)}
    (h4 : G.CliqueFree 4) {a x y z : Fin N}
    (hax : G.Adj a x) (hay : G.Adj a y) (haz : G.Adj a z)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False := by
  let s : Finset (Fin N) := {a, x, y, z}
  have hax' : a ≠ x := G.ne_of_adj hax
  have hay' : a ≠ y := G.ne_of_adj hay
  have haz' : a ≠ z := G.ne_of_adj haz
  have hxy' : x ≠ y := G.ne_of_adj hxy
  have hxz' : x ≠ z := (G.ne_of_adj hzx).symm
  have hyz' : y ≠ z := G.ne_of_adj hyz
  have hclique : G.IsClique (s : Set (Fin N)) := by
    intro u hu v hv huv
    have hu' : u ∈ s := by simpa using hu
    have hv' : v ∈ s := by simpa using hv
    have hmem : ∀ (t : Fin N), t ∈ s ↔ t = a ∨ t = x ∨ t = y ∨ t = z := by
      intro t
      simp [s]
    rw [hmem] at hu' hv'
    rcases hu' with rfl | rfl | rfl | rfl <;>
      rcases hv' with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact (huv rfl).elim
      | exact hax | exact G.adj_symm hax
      | exact hay | exact G.adj_symm hay
      | exact haz | exact G.adj_symm haz
      | exact hxy | exact G.adj_symm hxy
      | exact hyz | exact G.adj_symm hyz
      | exact hzx | exact G.adj_symm hzx
  have hcard : s.card = 4 := by
    rw [Finset.card_eq_four]
    exact ⟨a, x, y, z, hax', hay', haz', hxy', hxz', hyz', rfl⟩
  exact h4 s ⟨hclique, hcard⟩

theorem graphContactB_eq_gcount {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) :
    graphContactB G v x = gcount (fun y : Fin N => G.Adj v y ∧ graphBare G x y) := by
  unfold graphContactB gcount graphSupport
  apply congrArg Finset.card
  ext y
  simp

theorem graphContactU_eq_gcount_central {N : ℕ} (G : SimpleGraph (Fin N))
    (v x : Fin N) :
    graphContactU G v x = gcount (graphCentral G v x) := by
  unfold graphContactU graphCentral graphCommonNeighbours gcount graphSupport
  apply congrArg Finset.card
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hyv, hyx⟩, z, hzmem, hyz⟩
    exact ⟨hyv, hyx, z, hzmem.1, hzmem.2, hyz⟩
  · rintro ⟨hyv, hyx, z, hzv, hzx, hyz⟩
    exact ⟨⟨hyv, hyx⟩, z, ⟨hzv, hzx⟩, hyz⟩

/-- Two distinct members of a vertex predicate give count at least two. -/
theorem graphTwoVertices {N : ℕ} {P : Fin N → Prop} {y z : Fin N}
    (hy : P y) (hz : P z) (ne : y ≠ z) : 2 ≤ gcount P := by
  have h := gcount_disjoint_le (S := fun x : Fin N => x = y)
    (T := fun x : Fin N => x = z) (U := P)
    (fun x hx => by subst hx; exact hy)
    (fun x hx => by subst hx; exact hz)
    (fun x hx hmem => ne (hx.symm.trans hmem))
  rw [gcount_singleton, gcount_singleton] at h
  omega

theorem graphContactU_le_degree {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) :
    graphContactU G v x ≤ graphDegree G v := by
  rw [graphContactU_eq_gcount_central]
  apply gcount_mono
  intro y hy
  exact hy.1

/-- Contact cost is bounded by three times the degree cap. -/
theorem graphContactCost_le {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) :
    graphContactCost G v x ≤ 3 * graphDegree G v := by
  unfold graphContactCost
  have hb := graphContactB_le_degree G v x
  have hu := graphContactU_le_degree G v x
  omega

/-- Contact charge, the parametric analogue of `Pay.charge`. -/
noncomputable def graphCharge {N : ℕ} (G : SimpleGraph (Fin N))
    (v x : Fin N) : ℤ :=
  if 5 ≤ graphMarkedDegree G v ∧ graphOutsider G v x ∧ ¬ graphHigh G x then
    max 0 ((graphContactCost G v x : ℤ) - 4)
  else 0

/-- Rebate, the parametric analogue of `Pay.rebate`. -/
noncomputable def graphRebate {N : ℕ} (G : SimpleGraph (Fin N))
    (v x : Fin N) : ℤ :=
  if ¬ graphHigh G v ∧ graphOutsider G v x ∧ graphHigh G x then
    max 0 (4 - 2 * (graphContactB G v x : ℤ))
  else 0

/-- Incoming charge at a vertex (fixed first argument). -/
noncomputable def graphIncoming {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : ℤ :=
  ∑ x : Fin N, graphCharge G v x

/-- Outgoing charge at a vertex (fixed second argument). -/
noncomputable def graphOutgoing {N : ℕ} (G : SimpleGraph (Fin N)) (x : Fin N) : ℤ :=
  ∑ v : Fin N, graphCharge G v x

noncomputable def graphSigma {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : ℤ :=
  ∑ x : Fin N, graphRebate G v x

noncomputable def graphTau {N : ℕ} (G : SimpleGraph (Fin N)) (x : Fin N) : ℤ :=
  ∑ v : Fin N, graphRebate G v x

noncomputable def graphSlack {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : ℤ :=
  graphSigma G v + graphTau G v

/-- Contact fuel, matching `Pay.fuel`: excess bare contact beyond two. -/
noncomputable def graphFuelAt {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) : ℤ :=
  if graphOutsider G v x then max 0 ((graphContactB G v x : ℤ) - 2) else 0

/-- Sum of contact fuel over the outsiders of a root, matching `Pay.fuel`. -/
noncomputable def graphFuel {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : ℤ :=
  ∑ x : Fin N, graphFuelAt G v x

theorem graphCharge_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) :
    0 ≤ graphCharge G v x := by
  unfold graphCharge
  split_ifs <;> first | exact le_rfl | exact le_max_left _ _

theorem graphCharge_le_of_degree {N : ℕ} (G : SimpleGraph (Fin N)) {v x : Fin N}
    {D : ℕ} (hd : graphDegree G v ≤ D) :
    graphCharge G v x ≤ max 0 (3 * (D : ℤ) - 4) := by
  unfold graphCharge
  split_ifs with h
  · apply max_le
    · exact le_max_left _ _
    · have hc : (graphContactCost G v x : ℤ) ≤ 3 * (D : ℤ) := by
        have := graphContactCost_le G v x
        have : graphContactCost G v x ≤ 3 * D := le_trans this (Nat.mul_le_mul_left 3 hd)
        omega
      omega
  · exact le_max_left 0 (3 * (D : ℤ) - 4)

theorem graphRebate_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) :
    0 ≤ graphRebate G v x := by
  unfold graphRebate
  split_ifs <;> first | exact le_rfl | exact le_max_left _ _

theorem graphRebate_le_four {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) :
    graphRebate G v x ≤ 4 := by
  unfold graphRebate
  split_ifs
  · have hb : (0 : ℤ) ≤ 2 * (graphContactB G v x : ℤ) := by positivity
    have : max 0 (4 - 2 * (graphContactB G v x : ℤ)) ≤ 4 := by
      apply max_le <;> omega
    exact this
  · norm_num

theorem graphFuelAt_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) (v x : Fin N) :
    0 ≤ graphFuelAt G v x := by
  unfold graphFuelAt
  split_ifs <;> first | exact le_rfl | exact le_max_left _ _

theorem graphRebate_exchange {N : ℕ} (G : SimpleGraph (Fin N)) :
    (∑ v : Fin N, graphSigma G v) = ∑ x : Fin N, graphTau G x := by
  simp only [graphSigma, graphTau]
  rw [Finset.sum_comm]

theorem graphCharge_flow {N : ℕ} (G : SimpleGraph (Fin N)) :
    (∑ v : Fin N, graphIncoming G v) = ∑ x : Fin N, graphOutgoing G x := by
  simp only [graphIncoming, graphOutgoing]
  rw [Finset.sum_comm]

/-- Full repair columns give a repair for every neighbour of the root. -/
theorem graphFullRepair {N : ℕ} {G : SimpleGraph (Fin N)} {v i : Fin N}
    (col : graphFullColumns G v) (hi : G.Adj v i) :
    ∃ p : Fin N, graphRepair G v p i := by
  apply Classical.byContradiction
  intro no
  have hsum := col i hi
  have hzero : (∑ x : Fin N, graphWeightAt G v x i) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have nr : ¬ graphRepair G v x i := fun r => no ⟨x, r⟩
    simp [graphWeightAt, nr]
  rw [hzero] at hsum
  norm_num at hsum

/-- A repair at a non-bare anchor is accompanied by a second, distinct outside repair. -/
theorem graphRepairMate {N : ℕ} {G : SimpleGraph (Fin N)} {v x i : Fin N}
    (col : graphFullColumns G v) (r : graphRepair G v x i)
    (nb : ¬ graphBare G x i) :
    ∃ y : Fin N, graphRepair G v y i ∧ x ≠ y := by
  apply Classical.byContradiction
  intro no
  have hsum := col i r.2.1
  have hsingle : (∑ z : Fin N, graphWeightAt G v z i) = 1 := by
    rw [Finset.sum_eq_single x]
    · have hxw : graphWeightAt G v x i = 1 := by
        simp [graphWeightAt, r, nb]
      simpa using hxw
    · intro z _ hz
      have nr : ¬ graphRepair G v z i := fun h => no ⟨z, h, hz.symm⟩
      simp [graphWeightAt, nr]
    · intro hxnot
      exact (hxnot (Finset.mem_univ x)).elim
  rw [hsingle] at hsum
  norm_num at hsum

/-- Two distinct repairs at one anchor force the outsiders to be adjacent. -/
theorem graphPairAdj {N : ℕ} {G : SimpleGraph (Fin N)} {C : ℕ} {v x z y : Fin N}
    (h4 : G.CliqueFree 4) (cap : graphCap G C) (hdeg : graphDegree G v = C)
    (a : graphRepair G v x y) (b : graphRepair G v z y) (ne : x ≠ z) :
    G.Adj x z := by
  apply Classical.byContradiction
  intro no
  let S : Fin N → Prop := fun t => G.Adj v t ∧ t ≠ y
  have s : graphSafe G S := by
    constructor
    · intro i pi j pj l pl tri
      exact (graphSafe_neighbourhood h4 v).1 i pi.1 j pj.1 l pl.1 tri
    · intro i pi j pj bare
      exact (graphSafe_neighbourhood h4 v).2 i pi.1 j pj.1 bare
  have fit : graphFits G (fun t => t = x ∨ S t) z := by
    constructor
    · intro t ht
      rcases ht with rfl | ht
      · intro h; exact no (G.adj_symm h.1)
      · exact b.2.2.2.1 t ht
    · intro l hl m hm h
      rcases hl with rfl | hl
      · rcases hm with rfl | hm
        · exact no (G.adj_symm h.1)
        · exact no (G.adj_symm h.1)
      · rcases hm with rfl | hm
        · exact no h.2.2
        · exact b.2.2.2.2 l hl m hm h
  have lim := cap _
    (graphSafe_fit (graphSafe_fit s a.2.2.2) fit)
  have one : gcount S < gcount (fun t : Fin N => t = x ∨ S t) :=
    gcount_lt (S := S) (T := fun t => t = x ∨ S t) (fun t ht => Or.inr ht)
      x (Or.inl rfl) (fun h => a.1.2 h.1)
  have two : gcount (fun t : Fin N => t = x ∨ S t) <
      gcount (fun t : Fin N => t = z ∨ (t = x ∨ S t)) :=
    gcount_lt (S := fun t => t = x ∨ S t)
      (T := fun t => t = z ∨ (t = x ∨ S t)) (fun t ht => Or.inr ht)
      z (Or.inl rfl) (fun h => by
        rcases h with h | h
        · exact ne h.symm
        · exact b.1.2 h.1)
  have hbound : gcount S + 2 ≤ C := by
    have hmono := cap (fun t : Fin N => t = z ∨ (t = x ∨ S t))
      (graphSafe_fit (graphSafe_fit s a.2.2.2) fit)
    omega
  have size : graphDegree G v ≤ gcount S + gcount (fun t : Fin N => t = y) := by
    apply gcount_cover_le
    intro t ht
    by_cases e : t = y
    · exact Or.inr e
    · exact Or.inl ⟨ht, e⟩
  rw [gcount_singleton] at size
  omega

/-- Joining a fitting outsider to a nearly full safe set requires a common anchor. -/
theorem graphRepairJoint {N : ℕ} {G : SimpleGraph (Fin N)} {C : ℕ}
    {A : Fin N → Prop} {x y : Fin N}
    (cap : graphCap G C) (s : graphSafe G A) (size : C ≤ gcount A + 1)
    (fx : graphFits G A x) (fy : graphFits G A y) (ox : ¬ A x) (oy : ¬ A y)
    (ne : x ≠ y) (mark : ¬ graphBare G x y) :
    ∃ a : Fin N, A a ∧ G.Adj x a ∧ G.Adj y a := by
  apply Classical.byContradiction
  intro no
  have fits' : graphFits G (fun z => z = y ∨ A z) x := by
    constructor
    · intro z hz
      rcases hz with rfl | hz
      · exact mark
      · exact fx.1 _ hz
    · rintro j hj l hl h
      rcases hj with rfl | hj
      · rcases hl with rfl | hl
        · exact G.irrefl h.2.1
        · exact no ⟨l, hl, G.adj_symm h.2.2, h.2.1⟩
      · rcases hl with rfl | hl
        · exact no ⟨j, hj, h.1, G.adj_symm h.2.1⟩
        · exact fx.2 _ hj _ hl h
  have bound := cap _ (graphSafe_fit (graphSafe_fit s fy) fits')
  have first : gcount A < gcount (fun t : Fin N => t = y ∨ A t) :=
    gcount_lt (S := A) (T := fun t => t = y ∨ A t) (fun t ht => Or.inr ht)
      y (Or.inl rfl) oy
  have second : gcount (fun t : Fin N => t = y ∨ A t) <
      gcount (fun t : Fin N => t = x ∨ (t = y ∨ A t)) :=
    gcount_lt (S := fun t => t = y ∨ A t)
      (T := fun t => t = x ∨ (t = y ∨ A t)) (fun t ht => Or.inr ht)
      x (Or.inl rfl) (fun h => by
        rcases h with h | h
        · exact ne h
        · exact ox h)
  omega

/-- Clean-support propagation for two repairs at one anchor. -/
theorem graphRepairClean {N : ℕ} {G : SimpleGraph (Fin N)}
    {v a x y i : Fin N}
    (h4 : G.CliqueFree 4) (clean : graphCleanSupports G v)
    (r : graphRepair G v x i) (t : graphRepair G v y i) (xy : G.Adj x y)
    (va : G.Adj v a) (ai : a ≠ i) (xa : G.Adj x a) (ya : G.Adj y a) :
    graphBare G v a := by
  have off : ¬ G.Adj a i := by
    intro e
    exact graphCliqueFour_false h4 (G.adj_symm xa) (G.adj_symm ya) e
      xy t.2.2.1 (G.adj_symm r.2.2.1)
  have zero (z : Fin N) (hz : graphRepair G v z i) : ¬ graphCentral G v z a := by
    rintro ⟨_, za, u, vu, zu, au⟩
    exact hz.2.2.2.2 a ⟨va, ai⟩ u ⟨vu, fun e => off (e ▸ au)⟩
      ⟨za, au, G.adj_symm zu⟩
  exact clean _ _ _ va r.1 t.1 xa ya xy (zero x r) (zero y t)

/-- If a repair anchor is not bare, there is a triangle through it. -/
theorem graphRepairTriangle {N : ℕ} {G : SimpleGraph (Fin N)} {C : ℕ}
    {v x i : Fin N} (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (hdeg : graphDegree G v = C) (r : graphRepair G v x i)
    (nb : ¬ graphBare G x i) :
    ∃ j : Fin N, G.Adj v j ∧ G.Adj x j ∧ G.Adj i j := by
  apply Classical.byContradiction
  intro no
  have f : graphFits G (fun j => G.Adj v j) x := by
    constructor
    · intro j hj
      by_cases e : j = i
      · subst j
        exact nb
      · exact r.2.2.2.1 j ⟨hj, e⟩
    · intro j hj l hl t
      by_cases e : j = i
      · subst j
        exact no ⟨l, hl, G.adj_symm t.2.2, t.2.1⟩
      by_cases e' : l = i
      · subst l
        exact no ⟨j, hj, t.1, G.adj_symm t.2.1⟩
      exact r.2.2.2.2 j ⟨hj, e⟩ l ⟨hl, e'⟩ t
  have hlt : graphDegree G v < C := by
    have a1 : gcount (fun t : Fin N => G.Adj v t) <
        gcount (fun t : Fin N => t = x ∨ G.Adj v t) :=
      gcount_lt (S := fun t : Fin N => G.Adj v t)
        (T := fun t => t = x ∨ G.Adj v t) (fun t ht => Or.inr ht)
        x (Or.inl rfl) r.1.2
    have a2 := cap _ (graphSafe_fit (graphSafe_neighbourhood h4 v) f)
    have hdeg' : graphDegree G v = gcount (fun t : Fin N => G.Adj v t) := by
      simp [graphDegree, gcount, graphSupport]
    omega
  omega

/-- Two simultaneous repairs produce two distinct common bare anchors. -/
theorem graphRepairTwice {N : ℕ} {G : SimpleGraph (Fin N)} {C : ℕ}
    {v x y i : Fin N} (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (hdeg : graphDegree G v = C) (col : graphFullColumns G v)
    (clean : graphCleanSupports G v)
    (r : graphRepair G v x i) (t : graphRepair G v y i) (ne : x ≠ y) :
    ∃ a b : Fin N, a ≠ b ∧ graphBare G v a ∧ graphBare G v b ∧
      G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b := by
  let S : Fin N → Prop := fun z => G.Adj v z ∧ z ≠ i
  have s : graphSafe G S := by
    constructor
    · intro a ha b hb c hc tri
      exact (graphSafe_neighbourhood h4 v).1 a ha.1 b hb.1 c hc.1 tri
    · intro a ha b hb bare
      exact (graphSafe_neighbourhood h4 v).2 a ha.1 b hb.1 bare
  have hsize : C ≤ gcount S + 1 := by
    have bound : graphDegree G v ≤ gcount S + gcount (fun z : Fin N => z = i) := by
      apply gcount_cover_le
      intro z hz
      by_cases e : z = i
      · exact Or.inr e
      · exact Or.inl ⟨hz, e⟩
    rw [gcount_singleton] at bound
    omega
  have xy : G.Adj x y := graphPairAdj h4 cap hdeg r t ne
  have mark : ¬ graphBare G x y := by
    intro e
    exact e.2 ⟨i, G.adj_symm r.2.2.1, G.adj_symm t.2.2.1⟩
  obtain ⟨a, ha, xa, ya⟩ := graphRepairJoint (C := C) cap s hsize
    r.2.2.2 t.2.2.2 (fun h => r.1.2 h.1) (fun h => t.1.2 h.1) ne mark
  have ba : graphBare G v a := graphRepairClean h4 clean r t xy ha.1 ha.2 xa ya
  obtain ⟨p, hp⟩ := graphFullRepair col ha.1
  have bp : graphBare G p a := by
    refine ⟨hp.2.2.1, ?_⟩
    intro hno
    obtain ⟨u, vu, _, au⟩ :=
      graphRepairTriangle h4 cap hdeg hp (fun b => b.2 hno)
    exact ba.2 ⟨u, G.adj_symm vu, G.adj_symm au⟩
  let T : Fin N → Prop := fun z => S z ∧ z ≠ a
  let W : Fin N → Prop := fun z => z = p ∨ T z
  have sw : graphSafe G W := by
    refine graphSafe_fit (A := T) (x := p) ?_ ?_
    · constructor
      · intro a' ha' b' hb' c' hc' tri
        exact s.1 a' ha'.1 b' hb'.1 c' hc'.1 tri
      · intro a' ha' b' hb' bare
        exact s.2 a' ha'.1 b' hb'.1 bare
    · constructor
      · intro u hu
        exact hp.2.2.2.1 u ⟨hu.1.1, hu.2⟩
      · intro u hu v hv tri
        exact hp.2.2.2.2 u ⟨hu.1.1, hu.2⟩ v ⟨hv.1.1, hv.2⟩ tri
  have hmany : C ≤ gcount W + 1 := by
    have lower : gcount S ≤ gcount T + gcount (fun z : Fin N => z = a) := by
      apply gcount_cover_le
      intro z hz
      by_cases e : z = a
      · exact Or.inr e
      · exact Or.inl ⟨hz, e⟩
    rw [gcount_singleton] at lower
    have up : gcount T < gcount W :=
      gcount_lt (S := T) (T := W) (fun z hz => Or.inr hz) p (Or.inl rfl)
        (fun h => hp.1.2 h.1.1)
    omega
  have fit (z : Fin N) (rz : graphRepair G v z i) (za : G.Adj z a)
      (notBare : ¬ graphBare G z a) :
      graphFits G W z ∧ ¬ W z ∧ ¬ G.Adj z p := by
    have off : ¬ G.Adj z p := fun e => bp.2 ⟨z, e, za⟩
    refine ⟨⟨?_, ?_⟩, ?_, off⟩
    · intro l hl
      rcases hl with rfl | hl
      · intro b; exact off b.1
      · exact rz.2.2.2.1 l hl.1
    · intro l hl u hu tri
      rcases hl with rfl | hl
      · rcases hu with rfl | hu
        · exact off tri.1
        · exact off tri.1
      · rcases hu with rfl | hu
        · exact off (G.adj_symm tri.2.2)
        · exact rz.2.2.2.2 l hl.1 u hu.1 tri
    · intro hw
      rcases hw with h | h
      · exact notBare (h.symm ▸ bp)
      · exact rz.1.2 h.1.1
  obtain ⟨fx, ox, offx⟩ :=
    fit x r xa (fun b => b.2 ⟨y, G.adj_symm xy, ya⟩)
  obtain ⟨fy, oy, _⟩ :=
    fit y t ya (fun b => b.2 ⟨x, xy, xa⟩)
  obtain ⟨b, hb, xb, yb⟩ := graphRepairJoint (C := C) cap sw hmany
    fx fy ox oy ne mark
  have bt : T b := hb.resolve_left (fun e => offx (e ▸ xb))
  exact ⟨a, b, bt.2.symm, ba, graphRepairClean h4 clean r t xy bt.1.1 bt.1.2 xb yb,
    xa, ya, xb, yb⟩

/-- Reverse payment: two repairs at an anchor force at least two units back. -/
theorem graphRepairReverse {N : ℕ} {G : SimpleGraph (Fin N)} {C : ℕ}
    {v x y i : Fin N} (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (low : ¬ graphHigh G v) (hdeg : graphDegree G v = C)
    (col : graphFullColumns G v) (clean : graphCleanSupports G v)
    (r : graphRepair G v x i) (t : graphRepair G v y i) (ne : x ≠ y) :
    2 ≤ graphContactU G v x ∧
      (graphContactU G v x : ℤ) ≤ graphCharge G x v := by
  obtain ⟨a, b, ab, ba, bb, xa, ya, xb, yb⟩ :=
    graphRepairTwice h4 cap hdeg col clean r t ne
  have xy : G.Adj x y := graphPairAdj h4 cap hdeg r t ne
  obtain ⟨j, vj, xj, ij⟩ :=
    graphRepairTriangle h4 cap hdeg r (fun h => h.2 ⟨y, G.adj_symm xy, t.2.2.1⟩)
  have lo : 2 ≤ graphContactU G v x := by
    rw [graphContactU_eq_gcount_central]
    exact graphTwoVertices (P := graphCentral G v x)
      ⟨r.2.1, r.2.2.1, j, vj, xj, ij⟩
      ⟨vj, xj, i, r.2.1, r.2.2.1, G.adj_symm ij⟩
      (fun e => G.irrefl (e ▸ ij))
  have rev : 2 ≤ graphContactB G x v := by
    rw [graphContactB_eq_gcount]
    exact graphTwoVertices (P := fun z : Fin N => G.Adj x z ∧ graphBare G v z)
      ⟨xa, ba⟩ ⟨xb, bb⟩ ab
  have flip : graphContactU G x v = graphContactU G v x := by
    rw [graphContactU_eq_gcount_central, graphContactU_eq_gcount_central]
    apply gcount_congr
    intro y
    unfold graphCentral
    constructor
    · rintro ⟨hy, yx, u, hu, xu, yu⟩
      exact ⟨yx, hy, u, xu, hu, yu⟩
    · rintro ⟨hy, yx, u, hu, xu, yu⟩
      exact ⟨yx, hy, u, xu, hu, yu⟩
  let P : Fin N → Prop := fun z => z = a ∨ z = b ∨ z = y
  have three : 3 ≤ gcount P := by
    have two := graphTwoVertices (P := fun z : Fin N => z = b ∨ z = y)
      (Or.inl rfl) (Or.inr rfl) (fun e => G.irrefl (e ▸ yb))
    have up : gcount (fun z : Fin N => z = b ∨ z = y) < gcount P :=
      gcount_lt (S := fun z : Fin N => z = b ∨ z = y) (T := P)
        (fun z hz => Or.inr hz) a (Or.inl rfl) (fun h => by
          rcases h with h | h
          · exact ab h
          · exact G.irrefl (h ▸ ya))
    omega
  have many : 5 ≤ graphMarkedDegree G x := by
    have total : gcount (graphCentral G v x) + gcount P ≤
        gcount (fun z : Fin N => graphMarkedAdj G x z) := by
      apply gcount_disjoint_le
      · rintro z ⟨_, xz, u, vu, xu, zu⟩
        exact ⟨xz, u, G.adj_symm xu, G.adj_symm zu⟩
      · intro z hzP
        rcases hzP with rfl | rfl | rfl
        · exact ⟨xa, y, G.adj_symm xy, ya⟩
        · exact ⟨xb, y, G.adj_symm xy, yb⟩
        · exact ⟨xy, i, G.adj_symm r.2.2.1, G.adj_symm t.2.2.1⟩
      · intro z hz hzP
        rcases hzP with rfl | rfl | rfl
        · rcases hz with ⟨_, _, u, vu, _, au⟩
          exact ba.2 ⟨u, G.adj_symm vu, G.adj_symm au⟩
        · rcases hz with ⟨_, _, u, vu, _, bu⟩
          exact bb.2 ⟨u, G.adj_symm vu, G.adj_symm bu⟩
        · exact t.1.2 hz.1
    have hcen : gcount (graphCentral G v x) = graphContactU G v x :=
      (graphContactU_eq_gcount_central G v x).symm
    have hU : gcount (fun z : Fin N => graphMarkedAdj G x z) =
        graphMarkedDegree G x := rfl
    omega
  have out : graphOutsider G x v :=
    ⟨r.1.1.symm, fun e => r.1.2 (G.adj_symm e)⟩
  refine ⟨lo, ?_⟩
  unfold graphCharge
  rw [if_pos ⟨many, out, low⟩]
  have hU : graphContactU G x v = graphContactU G v x := flip
  have hcost : (graphContactCost G x v : ℤ) =
      2 * (graphContactB G x v : ℤ) + (graphContactU G x v : ℤ) := by
    unfold graphContactCost
    push_cast
    ring
  have hU' : (graphContactU G x v : ℤ) = (graphContactU G v x : ℤ) := by
    exact_mod_cast hU
  have hge : 0 ≤ (graphContactCost G x v : ℤ) - 4 := by
    have hb : (2 : ℤ) ≤ graphContactB G x v := by exact_mod_cast rev
    omega
  rw [max_eq_right hge]
  omega

/-- Reverse payments at three distinct outsiders sum into `outgoing`. -/
theorem graphReverseTotal {N : ℕ} (G : SimpleGraph (Fin N)) (v x y z : Fin N)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    graphCharge G x v + graphCharge G y v + graphCharge G z v ≤
      graphOutgoing G v := by
  unfold graphOutgoing
  have hx : x ∉ ({y, z} : Finset (Fin N)) := by simp [xy, xz]
  have hy : y ∉ ({z} : Finset (Fin N)) := by simp [yz]
  have hsum : (∑ i ∈ ({x, y, z} : Finset (Fin N)), graphCharge G i v) =
      graphCharge G x v + graphCharge G y v + graphCharge G z v := by
    rw [Finset.sum_insert hx, Finset.sum_insert hy, Finset.sum_singleton]
    ring
  calc
    graphCharge G x v + graphCharge G y v + graphCharge G z v
        = ∑ i ∈ ({x, y, z} : Finset (Fin N)), graphCharge G i v := hsum.symm
    _ ≤ ∑ i : Fin N, graphCharge G i v :=
      Finset.sum_le_univ_sum_of_nonneg
        (s := ({x, y, z} : Finset (Fin N)))
        (f := fun i : Fin N => graphCharge G i v)
        (fun i => graphCharge_nonneg G i v)

/-- Two central vertices from a triangle and two root neighbours. -/
theorem graphEndpoints {N : ℕ} {G : SimpleGraph (Fin N)} {v x a b : Fin N}
    (p : G.Adj v a) (q : G.Adj v b) (t : graphTri G x a b) :
    graphCentral G v x a ∧ graphCentral G v x b := by
  simp only [graphTri] at t
  constructor
  · exact ⟨p, t.1, b, q, G.adj_symm t.2.2, t.2.1⟩
  · exact ⟨q, G.adj_symm t.2.2, a, p, t.1, G.adj_symm t.2.1⟩

/-- Cheap reverse branch: if one contact count is exactly two, three reverse
payments force at least six outgoing units. -/
theorem graphReverseCheap {N : ℕ} {G : SimpleGraph (Fin N)} {C : ℕ}
    {v x y i : Fin N} (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (low : ¬ graphHigh G v) (hdeg : graphDegree G v = C)
    (col : graphFullColumns G v) (clean : graphCleanSupports G v)
    (r : graphRepair G v x i) (t : graphRepair G v y i) (ne : x ≠ y)
    (cheap : graphContactU G v x = 2) :
    6 ≤ graphOutgoing G v := by
  have xy : G.Adj x y := graphPairAdj h4 cap hdeg r t ne
  obtain ⟨j, vj, xj, ij⟩ :=
    graphRepairTriangle h4 cap hdeg r (fun h => h.2 ⟨y, G.adj_symm xy, t.2.2.1⟩)
  have other : graphRepair G v x j := by
    refine ⟨r.1, vj, xj, ?_, ?_⟩
    · intro a ha
      by_cases e : a = i
      · subst a
        intro h
        exact h.2 ⟨j, G.adj_symm xj, G.adj_symm ij⟩
      · exact r.2.2.2.1 a ⟨ha.1, e⟩
    · intro a ha b hb tri
      have ca := (graphEndpoints ha.1 hb.1 tri).1
      have cb := (graphEndpoints ha.1 hb.1 tri).2
      let S : Fin N → Prop := fun z => graphCentral G v x z ∧ z ≠ j
      have lt : gcount S < graphContactU G v x := by
        rw [graphContactU_eq_gcount_central]
        apply gcount_lt (S := S) (T := graphCentral G v x)
        · intro z hz
          exact hz.1
        · exact ⟨vj, xj, i, r.2.1, r.2.2.1, G.adj_symm ij⟩
        · intro h
          exact h.2 rfl
      have two : 2 ≤ gcount S :=
        graphTwoVertices (P := S) ⟨ca, ha.2⟩ ⟨cb, hb.2⟩
          (fun e => G.irrefl (e ▸ tri.2.1))
      omega
  obtain ⟨z, hz, xz⟩ := graphRepairMate col other
    (fun h => h.2 ⟨i, G.adj_symm r.2.2.1, ij⟩)
  have yz : y ≠ z := by
    intro e
    subst z
    exact graphCliqueFour_false h4 xy r.2.2.1 xj t.2.2.1 ij
      (G.adj_symm hz.2.2.1)
  have h1 := graphRepairReverse h4 cap low hdeg col clean r t ne
  have h2 := graphRepairReverse h4 cap low hdeg col clean t r ne.symm
  have h3 := graphRepairReverse h4 cap low hdeg col clean hz other xz.symm
  have htot := graphReverseTotal G v x y z ne xz yz
  have h1' : (2 : ℤ) ≤ graphCharge G x v := le_trans (by exact_mod_cast h1.1) h1.2
  have h2' : (2 : ℤ) ≤ graphCharge G y v := le_trans (by exact_mod_cast h2.1) h2.2
  have h3' : (2 : ℤ) ≤ graphCharge G z v := le_trans (by exact_mod_cast h3.1) h3.2
  omega

/-- Parametric fuel split / repair alternative, generalizing
`Fuel.split_repairs`: either every root neighbour has a private bare repair, or
at least six units are paid back out of the root. -/
theorem graphSplitRepairs {N : ℕ} {G : SimpleGraph (Fin N)} {C : ℕ}
    {v : Fin N} (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (low : ¬ graphHigh G v) (hdeg : graphDegree G v = C)
    (col : graphFullColumns G v) (clean : graphCleanSupports G v) :
    (∀ i : Fin N, G.Adj v i → ∃ p : Fin N, graphRepair G v p i ∧ graphBare G p i) ∨
      6 ≤ graphOutgoing G v := by
  by_cases all : ∀ i : Fin N, G.Adj v i → ∃ p : Fin N, graphRepair G v p i ∧ graphBare G p i
  · exact Or.inl all
  right
  apply Int.le_of_not_gt
  intro no
  apply all
  intro i hi
  obtain ⟨x, hx⟩ := graphFullRepair col hi
  by_cases b : graphBare G x i
  · exact ⟨x, hx, b⟩
  obtain ⟨y, hy, ne⟩ := graphRepairMate col hx b
  have large : graphContactU G v x ≠ 2 :=
    fun eq => Int.not_lt_of_ge
      (graphReverseCheap h4 cap low hdeg col clean hx hy ne eq) no
  have large' : graphContactU G v y ≠ 2 :=
    fun eq => Int.not_lt_of_ge
      (graphReverseCheap h4 cap low hdeg col clean hy hx ne.symm eq) no
  have h1 := graphRepairReverse h4 cap low hdeg col clean hx hy ne
  have h2 := graphRepairReverse h4 cap low hdeg col clean hy hx ne.symm
  have htot := graphReverseTotal G v x y v ne hx.1.1 hy.1.1
  have zero : graphCharge G v v = 0 := by
    unfold graphCharge
    rw [if_neg]
    rintro ⟨_, ho, _⟩
    exact ho.1 rfl
  have hx3 : (3 : ℤ) ≤ graphCharge G x v := by
    have hu : 3 ≤ graphContactU G v x := by omega
    exact le_trans (by exact_mod_cast hu) h1.2
  have hy3 : (3 : ℤ) ≤ graphCharge G y v := by
    have hu : 3 ≤ graphContactU G v y := by omega
    exact le_trans (by exact_mod_cast hu) h2.2
  rw [zero] at htot
  omega

/-- Finite Hall matching from option fibres, the Hall argument used by the
private bare repair assignment (`G11.PrivatePath.match_pairs`). -/
theorem finite_matching_of_option_fibres {α β : Type} [Inhabited β]
    (X : Finset α) (t : α → Finset β)
    (pos : ∀ x ∈ X, (t x).Nonempty)
    (many : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ t x, P ∈ t y → x ≠ y → 2 ≤ (t x).card)
    (three : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ P ∈ t x, P ∈ t y → P ∈ t z →
      x ≠ y → x ≠ z → y ≠ z → False) :
    ∃ ends : α → β, Set.InjOn ends X ∧ ∀ x ∈ X, ends x ∈ t x := by
  classical
  let f (i : X) := t i
  let w (i : X) := if (f i).card = 1 then 2 else 1
  have hall (S : Finset X) : S.card ≤ (S.biUnion f).card := by
    let T := S.biUnion f
    have left (i : X) (hi : i ∈ S) : 2 ≤ ∑ P ∈ T, if P ∈ f i then w i else 0 := by
      have sub : f i ⊆ T := subset_biUnion_of_mem f hi
      have eq : T.filter (· ∈ f i) = f i :=
        filter_mem_eq_inter.trans (inter_eq_right.mpr sub)
      rw [← sum_filter, eq, sum_const, smul_eq_mul]
      have h : 0 < (f i).card := card_pos.mpr (pos i i.property)
      unfold w
      split <;> omega
    have right (P : β) (_ : P ∈ T) :
        (∑ i ∈ S, if P ∈ f i then w i else 0) ≤ 2 := by
      let R := S.filter fun i => P ∈ f i
      rw [← sum_filter]
      change (∑ i ∈ R, w i) ≤ 2
      by_cases one : ∃ i ∈ R, (f i).card = 1
      · obtain ⟨i, hi, h⟩ := one
        have eq : R = {i} := by
          refine Subset.antisymm ?_ (singleton_subset_iff.mpr hi)
          intro j hj
          apply mem_singleton.mpr
          by_contra ne
          have := many i i.property j j.property P (mem_filter.mp hi).2
            (mem_filter.mp hj).2 (fun e => ne (Subtype.ext e.symm))
          change (t i).card = 1 at h
          omega
        simp [eq, w, h]
      have small : R.card ≤ 2 := by
        by_contra! big
        obtain ⟨i, hi, j, hj, k, hk, ij, ik, jk⟩ := two_lt_card.mp big
        exact three i i.property j j.property k k.property P
          (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2
          (fun e => ij (Subtype.ext e)) (fun e => ik (Subtype.ext e))
          (fun e => jk (Subtype.ext e))
      refine le_trans (b := ∑ _i ∈ R, (1 : ℕ)) (sum_le_sum ?_) (by simpa using small)
      exact fun i hi => le_of_eq (if_neg (fun h => one ⟨i, hi, h⟩))
    have h := (sum_le_sum left).trans
      (le_trans (le_of_eq sum_comm) (sum_le_sum right))
    rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h
    change S.card ≤ T.card
    omega
  obtain ⟨g, inj, hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' f).mp hall
  refine ⟨fun x => if hx : x ∈ X then g ⟨x, hx⟩ else default, ?_, ?_⟩
  · intro i hi j hj eq
    simp only [dif_pos (show i ∈ X from hi), dif_pos (show j ∈ X from hj)] at eq
    exact congrArg Subtype.val (inj eq)
  · intro i hi
    simp only [dif_pos hi]
    exact hg ⟨i, hi⟩

/-- The option family hypotheses for the Hall matching of a private repair
assignment. -/
structure GraphOptionFamily {N : ℕ} (X : Finset (Fin N))
    (t : Fin N → Finset (Fin N)) : Prop where
  pos : ∀ x ∈ X, (t x).Nonempty
  many : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ t x, P ∈ t y → x ≠ y → 2 ≤ (t x).card
  three : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ P ∈ t x, P ∈ t y → P ∈ t z →
    x ≠ y → x ≠ z → y ≠ z → False

/-- Private bare repair matching by Hall's theorem. -/
theorem graph_private_bare_matching {N : ℕ} (hN : 0 < N)
    (X : Finset (Fin N)) (t : Fin N → Finset (Fin N))
    (fam : GraphOptionFamily X t) :
    ∃ ends : Fin N → Fin N, Set.InjOn ends X ∧ ∀ x ∈ X, ends x ∈ t x := by
  have : Inhabited (Fin N) := ⟨⟨0, hN⟩⟩
  exact finite_matching_of_option_fibres X t fam.pos fam.many fam.three

/-- The all-private bare repair alternative of `Fuel.split_repairs`. -/
def GraphPrivateBareRepair {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : Prop :=
  ∀ i : Fin N, G.Adj v i → ∃ p : Fin N, graphRepair G v p i ∧ graphBare G p i

/-- Parametric version of `Fuel.split_repairs` in private-repair form. -/
theorem graphFuelSplit_private {N : ℕ} {G : SimpleGraph (Fin N)} {C : ℕ}
    {v : Fin N} (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (low : ¬ graphHigh G v) (hdeg : graphDegree G v = C)
    (col : graphFullColumns G v) (clean : graphCleanSupports G v) :
    GraphPrivateBareRepair G v ∨ 6 ≤ graphOutgoing G v :=
  graphSplitRepairs h4 cap low hdeg col clean

/-- Fuel split with an arbitrary arithmetic conclusion derived from the private
repair assignment.  This is the parametric form of `Fuel.fuel_split`: the
private branch is closed by the private assignment obstruction, and the other
branch is the reverse payment `6 ≤ outgoing`. -/
theorem graphFuelSplit_or {N : ℕ} {G : SimpleGraph (Fin N)} {C : ℕ}
    {v : Fin N} (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (low : ¬ graphHigh G v) (hdeg : graphDegree G v = C)
    (col : graphFullColumns G v) (clean : graphCleanSupports G v)
    {A : Prop} (hA : GraphPrivateBareRepair G v → A) :
    A ∨ 6 ≤ graphOutgoing G v := by
  rcases graphFuelSplit_private h4 cap low hdeg col clean with h | h
  · exact Or.inl (hA h)
  · exact Or.inr h

/-- Normalized bare supply: sum of bare-contact counts over root outsiders,
the parametric form of `Pay.rawBare_eq`. -/
noncomputable def graphRawBare {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : ℤ :=
  ∑ x ∈ graphCoverOutsiders G v, (graphContactB G v x : ℤ)

/-- Raw supply from an incoming unit vector `M`. -/
noncomputable def graphRawSupply {N : ℕ} (G : SimpleGraph (Fin N))
    (M : Fin N → ℤ) (v : Fin N) : ℤ :=
  M v + 2 * graphRawBare G v

/-- Parametric fuel split with the tight raw-supply hypothesis and an explicit
private-assignment obstruction conclusion. -/
theorem graphFuelSplit_tight {N : ℕ} {G : SimpleGraph (Fin N)} {C : ℕ}
    {v : Fin N} {M : Fin N → ℤ} {base : ℤ}
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (low : ¬ graphHigh G v) (hdeg : graphDegree G v = C)
    (col : graphFullColumns G v) (clean : graphCleanSupports G v)
    (_htight : graphRawSupply G M v = base + 2 * graphFuel G v)
    (_hbase : base = graphContactFloorSum G v)
    (hpriv : GraphPrivateBareRepair G v →
      graphFuel G v ≤ 2 → False) :
    graphFuel G v ≤ 2 → graphIncoming G v = 0 →
      (False ∨ 6 ≤ graphOutgoing G v) := by
  intro hfuel _
  rcases graphFuelSplit_private h4 cap low hdeg col clean with h | h
  · exact Or.inl (hpriv h hfuel)
  · exact Or.inr h

/-- Arithmetic core of the active-five bare-vertex bound: a floor above the
marked/bare supply ceiling forces at least three high bare neighbours. -/
theorem activeFiveArithmetic {F M B b D high basic incoming raw : ℤ}
    (hD : 0 < D) (hfloor : F ≤ basic) (hin : 0 ≤ incoming)
    (hbasic : basic + incoming ≤ raw) (hraw : raw ≤ M + B * b + D * high)
    (hgap : M + B * b + 2 * D < F) : 3 ≤ high := by
  by_contra hnot
  have hle : high ≤ 2 := by omega
  have hmul : D * high ≤ D * 2 :=
    mul_le_mul_of_nonneg_left hle (le_of_lt hD)
  have : raw ≤ M + B * b + D * 2 := by linarith
  linarith

/-- The active-five bare-vertex bound from a floor, a raw supply comparison,
and the finite marked-neighbour capacity `112`. -/
theorem graphActiveFiveBound {N : ℕ} {G : SimpleGraph (Fin N)} {x : Fin N}
    {raw : ℤ} (hfloor : 186 ≤ graphContactFloorSum G x)
    (hin : 0 ≤ graphIncoming G x)
    (hbasic : graphContactFloorSum G x + graphIncoming G x ≤ raw)
    (hraw : raw ≤ 112 + 8 * (graphBareDegree G x : ℤ) +
      16 * (graphHighBare G x : ℤ))
    (hb : graphBareDegree G x = 5) : 3 ≤ graphHighBare G x := by
  have h : (3 : ℤ) ≤ (graphHighBare G x : ℤ) := by
    apply activeFiveArithmetic (F := 186) (M := 112) (B := 8) (b := 5) (D := 16)
      (high := (graphHighBare G x : ℤ)) (basic := graphContactFloorSum G x)
      (incoming := graphIncoming G x) (raw := raw)
    · norm_num
    · exact hfloor
    · exact hin
    · exact hbasic
    · simpa [hb] using hraw
    · omega
  exact_mod_cast h

/-- Exact order-67 numeral check for the active-five gap. -/
theorem activeFiveGap_at_67 : (112 : ℤ) + 8 * 5 + 2 * 16 < 186 := by norm_num

/-! ### Purity and contact bounds at higher bare degrees

These definitions and lemmas mirror `HistoricContacts.historic_raw`,
`historic_clip` and the pure-root identities in `Payments. -/

/-- A pure root has no marked neighbours: its degree equals its bare degree. -/
def graphPureRoot {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : Prop :=
  graphDegree G v = graphBareDegree G v

/-- `gcount` as a sum of `0/1` indicators over `ℤ`. -/
theorem gcount_eq_sum_ite {N : ℕ} (A : Fin N → Prop) :
    (gcount A : ℤ) = ∑ x : Fin N, if A x then (1 : ℤ) else 0 := by
  classical
  have hc : gcount A = ∑ x : Fin N, (if A x then (1 : ℕ) else 0) := by
    unfold gcount graphSupport
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hc]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : A x <;> simp [h]

/-- Binary partition of a vertex count. -/
theorem gcount_partition2 {N : ℕ} {A B C : Fin N → Prop}
    (hcover : ∀ x, C x → A x ∨ B x)
    (hA : ∀ x, A x → C x) (hB : ∀ x, B x → C x)
    (hdisj : ∀ x, A x → ¬ B x) :
    gcount C = gcount A + gcount B := by
  apply Nat.le_antisymm
  · exact gcount_cover_le hcover
  · exact gcount_disjoint_le hA hB hdisj

/-- At a pure root every adjacent edge is bare. -/
theorem graphPure_allBare {N : ℕ} {G : SimpleGraph (Fin N)} {v : Fin N}
    (pure : graphPureRoot G v) {x : Fin N} (h : G.Adj v x) :
    graphBare G v x := by
  unfold graphPureRoot at pure
  by_contra hb
  have hc : ∃ w : Fin N, G.Adj w v ∧ G.Adj w x := by
    apply Classical.byContradiction
    intro hno
    exact hb ⟨h, hno⟩
  have hm : graphMarkedAdj G v x := ⟨h, hc⟩
  have hpos : 1 ≤ graphMarkedDegree G v := by
    have hmono : gcount (fun z : Fin N => z = x) ≤
        gcount (fun z : Fin N => graphMarkedAdj G v z) := by
      apply gcount_mono
      intro z hz
      simpa [hz] using hm
    rw [gcount_singleton] at hmono
    exact hmono
  have hsplit := graphDegree_split G v
  omega

/-- At a pure root the nonisolated common-neighbour contact count vanishes. -/
theorem graphPure_contactU_eq_zero {N : ℕ} {G : SimpleGraph (Fin N)} {v : Fin N}
    (pure : graphPureRoot G v) (x : Fin N) :
    graphContactU G v x = 0 := by
  rw [graphContactU_eq_gcount_central]
  apply gcount_empty
  intro y hy
  rcases hy with ⟨hyv, _, z, hzv, _, hyz⟩
  have bare := graphPure_allBare pure hyv
  exact bare.2 ⟨z, G.adj_symm hzv, G.adj_symm hyz⟩

/-- Clipped contact at a pure root is `min 4 (2 B)`. -/
theorem graphContactLambda2_eq_min4_of_pure {N : ℕ} {G : SimpleGraph (Fin N)}
    {v x : Fin N} (pure : graphPureRoot G v) :
    graphContactLambda2 G v x = min 4 (2 * graphContactB G v x) := by
  unfold graphContactLambda2
  rw [graphPure_contactU_eq_zero pure x, Nat.add_zero]

/-- Pure roots have no high marked neighbours. -/
theorem graphPure_highMarked_eq_zero {N : ℕ} {G : SimpleGraph (Fin N)} {v : Fin N}
    (pure : graphPureRoot G v) :
    graphHighMarked G v = 0 := by
  apply gcount_empty
  intro x hx
  rcases hx with ⟨hm, _⟩
  rcases hm with ⟨hadj, w, hwv, hwx⟩
  have bare := graphPure_allBare pure hadj
  exact bare.2 ⟨w, hwv, hwx⟩

/-- High bare neighbours and high marked neighbours partition high neighbours. -/
theorem graphHighNeighbour_eq {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) :
    gcount (fun x : Fin N => G.Adj v x ∧ graphHigh G x) =
      graphHighBare G v + graphHighMarked G v := by
  apply gcount_partition2
    (A := fun x : Fin N => graphBare G v x ∧ graphHigh G x)
    (B := fun x : Fin N => graphMarkedAdj G v x ∧ graphHigh G x)
    (C := fun x : Fin N => G.Adj v x ∧ graphHigh G x)
  · intro x hx
    by_cases hb : graphBare G v x
    · exact Or.inl ⟨hb, hx.2⟩
    · refine Or.inr ⟨⟨hx.1, ?_⟩, hx.2⟩
      apply Classical.byContradiction
      intro hno
      exact hb ⟨hx.1, hno⟩
  · intro x hx
    exact ⟨hx.1.1, hx.2⟩
  · intro x hx
    exact ⟨hx.1.1, hx.2⟩
  · intro x hx hx'
    exact hx.1.2 hx'.1.2

/-- The high vertices partition into high outsiders, the root itself, and high
neighbours (bare or marked). -/
theorem graphHighCount_eq_out_add {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) :
    graphHighCount G =
      gcount (fun x : Fin N => graphOutsider G v x ∧ graphHigh G x) +
      (if graphHigh G v then 1 else 0) +
      graphHighBare G v + graphHighMarked G v := by
  let Hout : Fin N → Prop := fun x => graphOutsider G v x ∧ graphHigh G x
  let Rest : Fin N → Prop := fun x => graphHigh G x ∧ ¬ graphOutsider G v x
  have hpart1 : graphHighCount G = gcount Hout + gcount Rest := by
    apply gcount_partition2 (A := Hout) (B := Rest) (C := fun x => graphHigh G x)
    · intro x hx
      by_cases ho : graphOutsider G v x
      · exact Or.inl ⟨ho, hx⟩
      · exact Or.inr ⟨hx, ho⟩
    · intro x hx; exact hx.2
    · intro x hx; exact hx.1
    · intro x hx hx'; exact hx'.2 hx.1
  let Nv : Fin N → Prop := fun x => x = v ∧ graphHigh G x
  let Nn : Fin N → Prop := fun x => G.Adj v x ∧ graphHigh G x
  have hpart2 : gcount Rest = gcount Nv + gcount Nn := by
    apply gcount_partition2 (A := Nv) (B := Nn) (C := Rest)
    · intro x hx
      by_cases e : x = v
      · exact Or.inl ⟨e, hx.1⟩
      · have hadj : G.Adj v x := by
          apply Classical.byContradiction
          intro hno
          exact hx.2 ⟨e, hno⟩
        exact Or.inr ⟨hadj, hx.1⟩
    · intro x hx
      exact ⟨hx.2, fun ho => ho.1 hx.1⟩
    · intro x hx
      exact ⟨hx.2, fun ho => ho.2 hx.1⟩
    · intro x hx hx'
      have hxv : x = v := hx.1
      have e : G.Adj v v := by simpa [hxv] using hx'.1
      exact G.irrefl e
  have hNv : gcount Nv = if graphHigh G v then 1 else 0 := by
    dsimp only [Nv]
    by_cases h : graphHigh G v
    · have heq : (fun x : Fin N => x = v ∧ graphHigh G x) =
          (fun x : Fin N => x = v) := by
        funext x
        apply propext
        constructor
        · intro hx; exact hx.1
        · intro hx; subst hx; exact ⟨rfl, h⟩
      rw [heq, gcount_singleton, if_pos h]
    · have hzero : gcount (fun x : Fin N => x = v ∧ graphHigh G x) = 0 :=
        gcount_empty (fun x hx => h (hx.1 ▸ hx.2))
      rw [hzero, if_neg h]
  have hNn : gcount Nn = graphHighBare G v + graphHighMarked G v :=
    graphHighNeighbour_eq G v
  rw [hpart1, hpart2, hNv, hNn]
  simp only [Hout]
  omega

/-- Sum of bare-contact counts against a predicate, swapped between roots and
neighbour anchors. -/
theorem sum_contactB_eq_sum_neighbourBare {N : ℕ} (G : SimpleGraph (Fin N))
    (v : Fin N) (P : Fin N → Prop) :
    (∑ x : Fin N, if P x then (graphContactB G v x : ℤ) else 0) =
      ∑ y : Fin N, if G.Adj v y then
        (gcount (fun x : Fin N => P x ∧ graphBare G y x) : ℤ) else 0 := by
  classical
  have hL : ∀ x : Fin N, (if P x then (graphContactB G v x : ℤ) else 0) =
      ∑ y : Fin N,
        if P x ∧ (G.Adj v y ∧ graphBare G x y) then 1 else 0 := by
    intro x
    by_cases hx : P x
    · rw [if_pos hx, graphContactB_eq_gcount, gcount_eq_sum_ite]
      apply Finset.sum_congr rfl
      intro y _
      simp [hx]
    · simp [hx]
  have hR : ∀ y : Fin N,
      (if G.Adj v y then
        (gcount (fun x : Fin N => P x ∧ graphBare G y x) : ℤ) else 0) =
      ∑ x : Fin N,
        if P x ∧ (G.Adj v y ∧ graphBare G x y) then 1 else 0 := by
    intro y
    by_cases hy : G.Adj v y
    · rw [if_pos hy, gcount_eq_sum_ite]
      apply Finset.sum_congr rfl
      intro x _
      have hsym : graphBare G y x ↔ graphBare G x y :=
        ⟨graphBare_symm G, graphBare_symm G⟩
      by_cases hx : P x <;> simp [hy, hx, hsym]
    · rw [if_neg hy]
      symm
      apply Finset.sum_eq_zero
      intro x _
      simp [hy]
  calc
    (∑ x : Fin N, if P x then (graphContactB G v x : ℤ) else 0)
        = ∑ x : Fin N, ∑ y : Fin N,
            if P x ∧ (G.Adj v y ∧ graphBare G x y) then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          exact hL x
    _ = ∑ y : Fin N, ∑ x : Fin N,
            if P x ∧ (G.Adj v y ∧ graphBare G x y) then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ y : Fin N, if G.Adj v y then
            (gcount (fun x : Fin N => P x ∧ graphBare G y x) : ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          exact (hR y).symm

/-- Pure history estimate for the unclipped contact count, matching
`HistoricContacts.historic_raw`. -/
theorem graphHistoric_raw {N : ℕ} {G : SimpleGraph (Fin N)} {v : Fin N}
    (pure : graphPureRoot G v) :
    (∑ x ∈ graphCoverOutsiders G v, (graphContactLambda2 G v x : ℤ)) ≤
      2 * graphRawBare G v := by
  unfold graphRawBare
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [graphContactLambda2_eq_min4_of_pure (G := G) (v := v) (x := x) pure]
  have hle : min 4 (2 * graphContactB G v x) ≤ 2 * graphContactB G v x :=
    min_le_right _ _
  have hleZ : ((min 4 (2 * graphContactB G v x) : ℕ) : ℤ) ≤
      ((2 * graphContactB G v x : ℕ) : ℤ) := by exact_mod_cast hle
  simpa [Int.natCast_mul] using hleZ

/-- Contrast between bare degree and high bare degree is the number of low bare
neighbours. -/
theorem graphBareDegree_sub_highBare {N : ℕ} (G : SimpleGraph (Fin N))
    (y : Fin N) :
    (graphBareDegree G y : ℤ) - (graphHighBare G y : ℤ) =
      (gcount (fun x : Fin N => graphBare G y x ∧ ¬ graphHigh G x) : ℤ) := by
  have heq : graphBareDegree G y =
      graphHighBare G y +
        gcount (fun x : Fin N => graphBare G y x ∧ ¬ graphHigh G x) := by
    apply gcount_partition2
      (A := fun x : Fin N => graphBare G y x ∧ graphHigh G x)
      (B := fun x : Fin N => graphBare G y x ∧ ¬ graphHigh G x)
      (C := fun x : Fin N => graphBare G y x)
    · intro x hx
      by_cases h : graphHigh G x
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · intro x hx; exact hx.1
    · intro x hx; exact hx.1
    · intro x hx hx'; exact hx'.2 hx.2
  have hZ : (graphBareDegree G y : ℤ) =
      (graphHighBare G y : ℤ) +
        (gcount (fun x : Fin N => graphBare G y x ∧ ¬ graphHigh G x) : ℤ) := by
    exact_mod_cast heq
  omega

/-- Clipped bare contribution at a root, matching `Pay.clipBare`. -/
noncomputable def graphClipBare {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : ℤ :=
  ∑ y : Fin N, if G.Adj v y then
    ((graphBareDegree G y : ℤ) - (graphHighBare G y : ℤ) -
      if graphBare G v y ∧ ¬ graphHigh G v then 1 else 0)
  else 0

/-- Unused clipped allowance over high outsiders. -/
noncomputable def graphClipSlack {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : ℤ :=
  ∑ x ∈ graphCoverOutsiders G v,
    if graphHigh G x then 4 - (graphContactLambda2 G v x : ℤ) else 0

/-- Canonical private contact bound, matching `Pay.privateContact`. -/
noncomputable def graphPrivateContact {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : ℤ :=
  4 * ((graphHighCount G : ℤ) - (graphHighBare G v : ℤ) - 1) +
    ∑ y : Fin N, if graphBare G v y then
      2 * ((graphBareDegree G y : ℤ) - (graphHighBare G y : ℤ))
    else 0

/-- The neighbor-sum `clipBare` equals the low-outsider bare-contact sum. -/
theorem graphClipBare_eq_lowOut {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N)
    (_pure : graphPureRoot G v) (hvhigh : graphHigh G v) :
    (∑ y : Fin N, if G.Adj v y then
        ((graphBareDegree G y : ℤ) - (graphHighBare G y : ℤ)) else 0) =
      ∑ x : Fin N,
        if graphOutsider G v x ∧ ¬ graphHigh G x then
          (graphContactB G v x : ℤ) else 0 := by
  have hmain : (∑ y : Fin N, if G.Adj v y then
        ((graphBareDegree G y : ℤ) - (graphHighBare G y : ℤ)) else 0) =
      ∑ y : Fin N, if G.Adj v y then
        (gcount (fun x : Fin N =>
          (graphOutsider G v x ∧ ¬ graphHigh G x) ∧ graphBare G y x) : ℤ) else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : G.Adj v y
    · rw [if_pos hy, if_pos hy]
      rw [graphBareDegree_sub_highBare G y]
      apply congrArg (fun z : ℕ => (z : ℤ))
      apply gcount_congr
      intro x
      constructor
      · rintro ⟨hb, hnx⟩
        have hxv : x ≠ v := by
          intro e
          subst x
          exact hnx hvhigh
        have hnotadj : ¬ G.Adj v x := by
          intro e
          exact hb.2 ⟨v, hy, e⟩
        exact ⟨⟨⟨hxv, hnotadj⟩, hnx⟩, hb⟩
      · rintro ⟨⟨_, hnx⟩, hb⟩
        exact ⟨hb, hnx⟩
    · rw [if_neg hy, if_neg hy]
  refine Eq.trans hmain ?_
  refine Eq.trans
    (sum_contactB_eq_sum_neighbourBare (G := G) (v := v)
      (P := fun x => graphOutsider G v x ∧ ¬ graphHigh G x)).symm ?_
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : graphOutsider G v x ∧ ¬ graphHigh G x <;> simp [h]

/-- Historical clipped contact estimate at a pure root satisfying the
safe-cap-derived high-degree threshold.  The old order-67 bare-degree-nine
hypothesis implies this condition when `H 67 = 14`. -/
theorem graphHistoric_clip {N : ℕ} {G : SimpleGraph (Fin N)} {v : Fin N}
    (pure : graphPureRoot G v) (hvhigh : graphHigh G v) :
    (∑ x ∈ graphCoverOutsiders G v, (graphContactLambda2 G v x : ℤ)) +
      (∑ x ∈ graphCoverOutsiders G v,
        if graphHigh G x then 4 - (graphContactLambda2 G v x : ℤ) else 0) ≤
      graphPrivateContact G v := by
  -- Rewrite the left side as a single sum over outsiders.
  have hcover : ∀ (f : Fin N → ℤ),
      (∑ x ∈ graphCoverOutsiders G v, f x) =
        ∑ x : Fin N, if graphOutsider G v x then f x else 0 := by
    intro f
    unfold graphCoverOutsiders
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x ≠ v ∧ ¬ G.Adj v x <;> simp [graphOutsider, h]
  have hleft : (∑ x ∈ graphCoverOutsiders G v, (graphContactLambda2 G v x : ℤ)) +
      (∑ x ∈ graphCoverOutsiders G v,
        if graphHigh G x then 4 - (graphContactLambda2 G v x : ℤ) else 0) =
      ∑ x : Fin N, if graphOutsider G v x then
        ((graphContactLambda2 G v x : ℤ) +
          if graphHigh G x then 4 - (graphContactLambda2 G v x : ℤ) else 0)
        else 0 := by
    rw [hcover (fun x => (graphContactLambda2 G v x : ℤ)),
      hcover (fun x => if graphHigh G x then 4 - (graphContactLambda2 G v x : ℤ) else 0),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases ho : graphOutsider G v x <;> simp [ho]
  rw [hleft]
  -- Identify the private contact with the high/low-outer decomposition.
  have hpart := graphHighCount_eq_out_add G v
  have hm := graphPure_highMarked_eq_zero pure
  rw [hm, if_pos hvhigh] at hpart
  have hdiff : (graphHighCount G : ℤ) - (graphHighBare G v : ℤ) - 1 =
      (gcount (fun x : Fin N => graphOutsider G v x ∧ graphHigh G x) : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hpart
    push_cast at this
    omega
  have hclipLow := graphClipBare_eq_lowOut G v pure hvhigh
  have hpriv : graphPrivateContact G v =
      4 * (gcount (fun x : Fin N => graphOutsider G v x ∧ graphHigh G x) : ℤ) +
        2 * ∑ x : Fin N,
          if graphOutsider G v x ∧ ¬ graphHigh G x then
            (graphContactB G v x : ℤ) else 0 := by
    unfold graphPrivateContact
    rw [hdiff]
    have hsum : (∑ y : Fin N, if graphBare G v y then
        2 * ((graphBareDegree G y : ℤ) - (graphHighBare G y : ℤ)) else 0) =
        2 * ∑ y : Fin N, if G.Adj v y then
          ((graphBareDegree G y : ℤ) - (graphHighBare G y : ℤ)) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : G.Adj v y
      · have hb : graphBare G v y := graphPure_allBare pure hy
        simp [hy, hb]
      · have hb : ¬ graphBare G v y := fun h => hy h.1
        simp [hy, hb]
    rw [hsum, hclipLow]
  rw [hpriv]
  -- Compare termwise after expanding the two counts into sums.
  have hfour : 4 * (gcount (fun x : Fin N => graphOutsider G v x ∧ graphHigh G x) : ℤ) =
      ∑ x : Fin N,
        if graphOutsider G v x ∧ graphHigh G x then (4 : ℤ) else 0 := by
    rw [gcount_eq_sum_ite, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : graphOutsider G v x ∧ graphHigh G x <;> simp [h]
  have htwo : 2 * (∑ x : Fin N,
      if graphOutsider G v x ∧ ¬ graphHigh G x then
        (graphContactB G v x : ℤ) else 0) =
      ∑ x : Fin N,
        if graphOutsider G v x ∧ ¬ graphHigh G x then
          2 * (graphContactB G v x : ℤ) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> ring
  rw [hfour, htwo, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases ho : graphOutsider G v x
  · by_cases hh : graphHigh G x
    · have hnot : ¬ (graphOutsider G v x ∧ ¬ graphHigh G x) :=
        fun hc => hc.2 hh
      have hho : graphOutsider G v x ∧ graphHigh G x := ⟨ho, hh⟩
      simp only [if_pos ho, if_pos hh, if_pos hho, if_neg hnot]
      omega
    · have hho : ¬ (graphOutsider G v x ∧ graphHigh G x) :=
        fun hc => hh hc.2
      have hlow : graphOutsider G v x ∧ ¬ graphHigh G x := ⟨ho, hh⟩
      simp only [if_pos ho, if_neg hh, if_neg hho, if_pos hlow]
      have hleZ : (graphContactLambda2 G v x : ℤ) ≤
          2 * (graphContactB G v x : ℤ) := by
        rw [graphContactLambda2_eq_min4_of_pure (G := G) (v := v) (x := x) pure]
        have hmin : min 4 (2 * graphContactB G v x) ≤ 2 * graphContactB G v x :=
          min_le_right _ _
        exact_mod_cast hmin
      omega
  · have hho : ¬ (graphOutsider G v x ∧ graphHigh G x) := fun hc => ho hc.1
    have hlow : ¬ (graphOutsider G v x ∧ ¬ graphHigh G x) := fun hc => ho hc.1
    simp only [if_neg ho, if_neg hho, if_neg hlow]
    omega

/-- Exact order-67 historic raw estimate numeral shape. -/
theorem graphHistoric_raw_at_67 (G : SimpleGraph (Fin 67)) {v : Fin 67}
    (pure : graphPureRoot G v) :
    (∑ x ∈ graphCoverOutsiders G v, (graphContactLambda2 G v x : ℤ)) ≤
      2 * graphRawBare G v :=
  graphHistoric_raw pure

/-- Clipped contact bound written with `graphClipSlack`. -/
theorem graphHistoric_clip_slack {N : ℕ} {G : SimpleGraph (Fin N)} {v : Fin N}
    (pure : graphPureRoot G v) (hvhigh : graphHigh G v) :
    (∑ x ∈ graphCoverOutsiders G v, (graphContactLambda2 G v x : ℤ)) +
      graphClipSlack G v ≤ graphPrivateContact G v := by
  simpa [graphClipSlack] using graphHistoric_clip pure hvhigh

/-- Contact price/construction datum for an ambient graph.  The fields mirror
the construction outputs of the order-67 `Fuel`, `FuelAssignment`, `FuelClean`
and price-row layers: a safe-set cap, tight repair columns and clean supports
at saturated roots, and the per-vertex dual price rows with their aggregate
budget. -/
structure GraphContactConstruction {N : ℕ} (G : SimpleGraph (Fin N)) where
  active : Fin N → Prop
  cap : graphCap G (degreeCap N)
  active_marked_ge_eight : ∀ v : Fin N, active v → 8 ≤ graphMarkedDegree G v
  charge : Fin N → Fin N → ℤ
  tightRoots : ∀ v : Fin N, graphDegree G v = degreeCap N →
    graphFullColumns G v ∧ graphCleanSupports G v
  local_price : ∀ x : Fin N,
    (contactCoeffX N : ℤ) * graphPureExcess G active x +
        (contactCoeffD N : ℤ) * graphContactDebtAt G active x ≤
      (graphContactFloorSum G x + graphContactFuelSum G x) +
        ∑ y : Fin N, if graphBare G x y then charge x y else 0
  charge_antisymm : ∀ x y : Fin N, charge x y + charge y x ≤ 0
  total_budget :
    (∑ x : Fin N, (graphContactFloorSum G x + graphContactFuelSum G x)) ≤
      (contactRhs N : ℤ)

/-- Build `ContactFloorFuelIncidence` from an ambient graph and its contact
construction datum; the degree cap is derived from the safe-set cap via the
safe neighbourhood. -/
noncomputable def GraphContactConstruction.toContactFloorFuelIncidence {N : ℕ}
    {G : SimpleGraph (Fin N)} (h4 : G.CliqueFree 4)
    (data : GraphContactConstruction G) : ContactFloorFuelIncidence G where
  active := data.active
  degree_le_cap := fun v => graphDegree_le_of_cap h4 data.cap v
  active_marked_ge_eight := data.active_marked_ge_eight
  charge := data.charge
  full_columns := fun v hdeg => (data.tightRoots v hdeg).1
  clean_supports := fun v hdeg => (data.tightRoots v hdeg).2
  local_price := data.local_price
  charge_antisymm := data.charge_antisymm
  total_budget := data.total_budget

/-- Contact inequality from an ambient graph contact construction datum. -/
theorem contact_inequality_of_construction {N : ℕ} (G : SimpleGraph (Fin N))
    (hn : 67 ≤ N) (h4 : G.CliqueFree 4) (data : GraphContactConstruction G) :
    (contactCoeffX N : ℤ) *
        (∑ v : Fin N, graphPureExcess G data.active v) +
      (contactCoeffD N : ℤ) *
        (∑ v : Fin N, graphContactDebtAt G data.active v) ≤
      (contactRhs N : ℤ) :=
  contact_inequality_of_floor_fuel_incidence G hn h4
    (data.toContactFloorFuelIncidence h4)

/-- Exact order-67 contact inequality from an ambient graph construction datum
when `H 67 = 14`. -/
theorem contact_inequality_of_construction_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) (data : GraphContactConstruction G) :
    26 * (∑ v : Fin 67, graphPureExcess G data.active v) +
      17 * (∑ v : Fin 67, graphContactDebtAt G data.active v) ≤ 2856 := by
  have h := contact_inequality_of_construction G (by decide) h4 data
  have hC := safeSetCap_at_67 hH
  simpa [contactCoeffX, contactCoeffD, contactRhs, hC] using h

/-! ### Residual discharge package for `GraphContactConstruction`

The order-67 proof feeds the construction bridge from five separate layers:

1. the safe-set cap (`Cap`, equivalently the absence of a safe set larger than
   the cap; `safe_neighbourhood` then caps every degree);
2. the tight-root outputs `FullColumns` and `CleanSupports`
   (`FuelTight`, `FuelAssignment`, `FuelClean`);
3. the local contact-price rows (`ContactBounds`, `HistoricContacts`,
   `ExcessDebt34.vertex`);
4. pair-charge antisymmetry (`CapPrice34`, `ContactBridge`);
5. the aggregate price budget (`term_total`, `ActiveFive`, `Fuel`).

The structures below expose these five residual inputs separately and prove
that they assemble into `GraphContactConstruction`.  The genuinely open
combinatorial inputs remain explicit fields; nothing is postulated as a global
axiom and no new `sorry` is introduced. -/

/-- The safe-set cap residual, with the same content as the order-67 `Cap`
predicate: every safe set has at most `degreeCap N` vertices. -/
structure GraphSafeSetCapResidual {N : ℕ} (G : SimpleGraph (Fin N)) where
  cap : graphCap G (degreeCap N)

/-- `graphCap` is equivalent to the absence of a safe set exceeding the cap,
mirroring `Adapters.cap_iff_no_fourteen`. -/
theorem graphCap_iff_no_largeSafe {N : ℕ} (G : SimpleGraph (Fin N)) (C : ℕ) :
    graphCap G C ↔ ¬ ∃ A : Fin N → Prop, graphSafe G A ∧ C < gcount A := by
  constructor
  · rintro h ⟨A, hs, hgt⟩
    exact (not_lt_of_ge (h A hs)) hgt
  · intro h A hs
    exact Nat.le_of_not_lt fun hlt => h ⟨A, hs, hlt⟩

/-- A safe-set cap bounds every degree through the safe neighbourhood. -/
theorem GraphSafeSetCapResidual.degree_le {N : ℕ} {G : SimpleGraph (Fin N)}
    (h4 : G.CliqueFree 4) (data : GraphSafeSetCapResidual G) (v : Fin N) :
    graphDegree G v ≤ degreeCap N :=
  graphDegree_le_of_cap h4 data.cap v

/-- The cap equivalently forbids a safe set larger than `degreeCap N`. -/
theorem GraphSafeSetCapResidual.no_largeSafe {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : GraphSafeSetCapResidual G) :
    ¬ ∃ A : Fin N → Prop, graphSafe G A ∧ degreeCap N < gcount A :=
  (graphCap_iff_no_largeSafe G (degreeCap N)).mp data.cap

/-- Build the safe-set cap residual from the no-large-safe-set form. -/
theorem GraphSafeSetCapResidual.ofNoLarge
    {N : ℕ} {G : SimpleGraph (Fin N)}
    (h : ¬ ∃ A : Fin N → Prop, graphSafe G A ∧ degreeCap N < gcount A) :
    GraphSafeSetCapResidual G :=
  ⟨(graphCap_iff_no_largeSafe G (degreeCap N)).mpr h⟩

/-- Full repair-column output at saturated roots, the parametric form of the
`FuelAssignment`/`FuelTight` column conclusion. -/
structure GraphFullColumnResidual {N : ℕ} (G : SimpleGraph (Fin N)) where
  full_columns : ∀ v : Fin N, graphDegree G v = degreeCap N → graphFullColumns G v

/-- Clean support output at saturated roots, the parametric form of
`FuelClean.CleanSupports`. -/
structure GraphCleanSupportResidual {N : ℕ} (G : SimpleGraph (Fin N)) where
  clean_supports : ∀ v : Fin N, graphDegree G v = degreeCap N → graphCleanSupports G v

/-- Combined tight-root output `FullColumns ∧ CleanSupports`. -/
structure GraphTightRootResidual {N : ℕ} (G : SimpleGraph (Fin N)) where
  full_columns : ∀ v : Fin N, graphDegree G v = degreeCap N → graphFullColumns G v
  clean_supports : ∀ v : Fin N, graphDegree G v = degreeCap N → graphCleanSupports G v

/-- Project the tight-root output to its conjunction at a saturated root. -/
theorem GraphTightRootResidual.tightRoots {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : GraphTightRootResidual G) {v : Fin N}
    (hdeg : graphDegree G v = degreeCap N) :
    graphFullColumns G v ∧ graphCleanSupports G v :=
  ⟨data.full_columns v hdeg, data.clean_supports v hdeg⟩

theorem GraphTightRootResidual.toFullColumnResidual
    {N : ℕ} {G : SimpleGraph (Fin N)} (data : GraphTightRootResidual G) :
    GraphFullColumnResidual G :=
  ⟨data.full_columns⟩

theorem GraphTightRootResidual.toCleanSupportResidual
    {N : ℕ} {G : SimpleGraph (Fin N)} (data : GraphTightRootResidual G) :
    GraphCleanSupportResidual G :=
  ⟨data.clean_supports⟩

/-- Assemble the tight-root output from its two order-67 components. -/
theorem GraphTightRootResidual.ofComponents
    {N : ℕ} {G : SimpleGraph (Fin N)}
    (fc : GraphFullColumnResidual G) (cs : GraphCleanSupportResidual G) :
    GraphTightRootResidual G :=
  ⟨fc.full_columns, cs.clean_supports⟩

theorem GraphFullColumnResidual.ofIncidence {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : ContactFloorFuelIncidence G) : GraphFullColumnResidual G :=
  ⟨data.full_columns⟩

theorem GraphCleanSupportResidual.ofIncidence {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : ContactFloorFuelIncidence G) : GraphCleanSupportResidual G :=
  ⟨data.clean_supports⟩

/-- Tight-root outputs are supplied by the actual graph floor/fuel incidence. -/
theorem GraphTightRootResidual.ofIncidence {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : ContactFloorFuelIncidence G) : GraphTightRootResidual G :=
  ⟨data.full_columns, data.clean_supports⟩

/-- Local contact-price rows, the parametric form of the vertex price
inequalities in `ExcessDebt34` and the contact bounds of `ContactBounds` /
`HistoricContacts`. -/
structure GraphLocalPriceResidual {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) (charge : Fin N → Fin N → ℤ) : Prop where
  active_marked_ge_eight : ∀ v : Fin N, active v → 8 ≤ graphMarkedDegree G v
  local_price : ∀ x : Fin N,
    (contactCoeffX N : ℤ) * graphPureExcess G active x +
        (contactCoeffD N : ℤ) * graphContactDebtAt G active x ≤
      (graphContactFloorSum G x + graphContactFuelSum G x) +
        ∑ y : Fin N, if graphBare G x y then charge x y else 0

/-- Local price rows from actual graph floor/fuel incidence. -/
theorem GraphLocalPriceResidual.ofIncidence {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : ContactFloorFuelIncidence G) :
    GraphLocalPriceResidual G data.active data.charge :=
  ⟨data.active_marked_ge_eight, data.local_price⟩

/-- Local price rows for the actual floor/fuel sums follow from a floor/fuel
certificate using smaller floor and fuel bounds. -/
theorem GraphLocalPriceResidual.ofFloorFuelCertificate {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : ContactFloorFuelCertificate G) :
    GraphLocalPriceResidual G data.active data.charge := by
  refine ⟨data.active_marked_ge_eight, fun x => ?_⟩
  have hsum : data.floor x + data.fuel x ≤
      graphContactFloorSum G x + graphContactFuelSum G x :=
    add_le_add (data.floor_le_contactFloorSum x) (data.fuel_le_contactFuelSum x)
  linarith [data.local_price x, hsum]

/-- Local price rows for the actual floor/fuel sums follow from a dual
certificate whose row prices are dominated by the floor/fuel sum. -/
theorem GraphLocalPriceResidual.ofDualCertificate {N : ℕ} {G : SimpleGraph (Fin N)}
    (cert : ContactDualCertificate G)
    (hprice : ∀ x : Fin N,
      cert.priceAt x ≤ graphContactFloorSum G x + graphContactFuelSum G x) :
    GraphLocalPriceResidual G cert.active cert.charge := by
  refine ⟨cert.active_marked_ge_eight, fun x => ?_⟩
  linarith [cert.local_price x, hprice x]

/-- Pair-charge antisymmetry, the parametric form of the `CapPrice34` pair
check used through `ContactBridge`. -/
structure GraphChargeAntisymResidual {N : ℕ} (G : SimpleGraph (Fin N))
    (charge : Fin N → Fin N → ℤ) : Prop where
  antisymm : ∀ x y : Fin N, charge x y + charge y x ≤ 0

/-- Pair-charge antisymmetry from actual floor/fuel incidence. -/
theorem GraphChargeAntisymResidual.ofIncidence {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : ContactFloorFuelIncidence G) :
    GraphChargeAntisymResidual G data.charge :=
  ⟨data.charge_antisymm⟩

/-- The zero charge is trivially antisymmetric. -/
theorem GraphChargeAntisymResidual.zero {N : ℕ} (G : SimpleGraph (Fin N)) :
    GraphChargeAntisymResidual G (fun _ _ => 0) := by
  refine ⟨fun _ _ => ?_⟩
  norm_num

/-- Any skew-symmetric charge is antisymmetric. -/
theorem GraphChargeAntisymResidual.ofSkew {N : ℕ} (G : SimpleGraph (Fin N))
    (charge : Fin N → Fin N → ℤ)
    (hskew : ∀ x y : Fin N, charge y x = -charge x y) :
    GraphChargeAntisymResidual G charge := by
  refine ⟨fun x y => ?_⟩
  have h := hskew x y
  omega

/-- A symmetric nonpositive charge is antisymmetric. -/
theorem GraphChargeAntisymResidual.ofNonposSymmetric {N : ℕ} (G : SimpleGraph (Fin N))
    (charge : Fin N → Fin N → ℤ)
    (hsym : ∀ x y : Fin N, charge x y = charge y x)
    (hnonpos : ∀ x y : Fin N, charge x y ≤ 0) :
    GraphChargeAntisymResidual G charge := by
  refine ⟨fun x y => ?_⟩
  have h := hsym x y
  have hle := hnonpos x y
  omega

/-- Antisymmetry makes the total charge over ordered bare pairs nonpositive,
matching the `antisymm_total` cancellation in `ContactBridge`. -/
theorem GraphChargeAntisymResidual.bare_sum_nonpos {N : ℕ} {G : SimpleGraph (Fin N)}
    {charge : Fin N → Fin N → ℤ} (data : GraphChargeAntisymResidual G charge) :
    (∑ x : Fin N, ∑ y : Fin N,
      if graphBare G x y then charge x y else 0) ≤ 0 :=
  sum_bare_charge_nonpos G charge data.antisymm

/-- Aggregate price budget, the parametric form of the total row-price bound
obtained by `term_total` and the finite row checks of `ActiveFive` / `Fuel`. -/
structure GraphAggregateBudgetResidual {N : ℕ} (G : SimpleGraph (Fin N)) : Prop where
  total_budget :
    (∑ x : Fin N, (graphContactFloorSum G x + graphContactFuelSum G x)) ≤
      (contactRhs N : ℤ)

/-- Aggregate budget from actual graph floor/fuel incidence. -/
theorem GraphAggregateBudgetResidual.ofIncidence {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : ContactFloorFuelIncidence G) : GraphAggregateBudgetResidual G :=
  ⟨data.total_budget⟩

/-- Aggregate budget obtained by summing row-wise upper budgets. -/
theorem GraphAggregateBudgetResidual.ofRowBudget {N : ℕ} {G : SimpleGraph (Fin N)}
    (B : Fin N → ℤ)
    (hrow : ∀ x : Fin N,
      graphContactFloorSum G x + graphContactFuelSum G x ≤ B x)
    (hbudget : (∑ x : Fin N, B x) ≤ (contactRhs N : ℤ)) :
    GraphAggregateBudgetResidual G := by
  refine ⟨?_⟩
  exact (Finset.sum_le_sum fun x _ => hrow x).trans hbudget

/-- The five residual layers packaged together with a shared active predicate
and shared pair charge. -/
structure GraphContactResiduals {N : ℕ} (G : SimpleGraph (Fin N)) where
  active : Fin N → Prop
  cap : GraphSafeSetCapResidual G
  charge : Fin N → Fin N → ℤ
  tightRoots : GraphTightRootResidual G
  localPrice : GraphLocalPriceResidual G active charge
  chargeAntisym : GraphChargeAntisymResidual G charge
  budget : GraphAggregateBudgetResidual G

/-- Assemble `GraphContactConstruction` from the separated residual layers. -/
noncomputable def GraphContactResiduals.toConstruction {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : GraphContactResiduals G) : GraphContactConstruction G where
  active := data.active
  cap := data.cap.cap
  active_marked_ge_eight := data.localPrice.active_marked_ge_eight
  charge := data.charge
  tightRoots := fun v hdeg => data.tightRoots.tightRoots (v := v) hdeg
  local_price := data.localPrice.local_price
  charge_antisymm := data.chargeAntisym.antisymm
  total_budget := data.budget.total_budget

/-- Forget the residual decomposition of an existing construction datum. -/
noncomputable def GraphContactConstruction.toResiduals {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : GraphContactConstruction G) : GraphContactResiduals G where
  active := data.active
  cap := ⟨data.cap⟩
  charge := data.charge
  tightRoots :=
    ⟨fun v hdeg => (data.tightRoots v hdeg).1,
      fun v hdeg => (data.tightRoots v hdeg).2⟩
  localPrice := ⟨data.active_marked_ge_eight, data.local_price⟩
  chargeAntisym := ⟨data.charge_antisymm⟩
  budget := ⟨data.total_budget⟩

/-- Constructor from the separated residual layers. -/
noncomputable def GraphContactConstruction.ofResiduals {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : GraphContactResiduals G) : GraphContactConstruction G :=
  data.toConstruction

/-- The residual package is equivalent to the original construction datum. -/
theorem GraphContactConstruction.toResiduals_toConstruction {N : ℕ}
    {G : SimpleGraph (Fin N)} (data : GraphContactConstruction G) :
    data.toResiduals.toConstruction = data := by
  cases data
  rfl

/-- Build the residual package for an ambient graph from a safe-set cap and
its actual floor/fuel incidence data. -/
noncomputable def GraphContactResiduals.ofIncidence {N : ℕ} {G : SimpleGraph (Fin N)}
    (cap : GraphSafeSetCapResidual G) (data : ContactFloorFuelIncidence G) :
    GraphContactResiduals G where
  active := data.active
  cap := cap
  charge := data.charge
  tightRoots := GraphTightRootResidual.ofIncidence data
  localPrice := GraphLocalPriceResidual.ofIncidence data
  chargeAntisym := GraphChargeAntisymResidual.ofIncidence data
  budget := GraphAggregateBudgetResidual.ofIncidence data

/-- Build `GraphContactConstruction` directly from a safe-set cap and actual
floor/fuel incidence data on an ambient graph. -/
noncomputable def GraphContactConstruction.ofIncidence {N : ℕ} {G : SimpleGraph (Fin N)}
    (cap : GraphSafeSetCapResidual G) (data : ContactFloorFuelIncidence G) :
    GraphContactConstruction G :=
  (GraphContactResiduals.ofIncidence cap data).toConstruction

theorem GraphContactConstruction.degree_le {N : ℕ} {G : SimpleGraph (Fin N)}
    (h4 : G.CliqueFree 4) (data : GraphContactConstruction G) (v : Fin N) :
    graphDegree G v ≤ degreeCap N :=
  graphDegree_le_of_cap h4 data.cap v

theorem GraphContactConstruction.fullColumns {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : GraphContactConstruction G) {v : Fin N}
    (hdeg : graphDegree G v = degreeCap N) :
    graphFullColumns G v :=
  (data.tightRoots v hdeg).1

theorem GraphContactConstruction.cleanSupports {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : GraphContactConstruction G) {v : Fin N}
    (hdeg : graphDegree G v = degreeCap N) :
    graphCleanSupports G v :=
  (data.tightRoots v hdeg).2

/-- Contact inequality from the separated construction residuals. -/
theorem contact_inequality_of_residuals {N : ℕ} (G : SimpleGraph (Fin N))
    (hn : 67 ≤ N) (h4 : G.CliqueFree 4)
    (data : GraphContactResiduals G) :
    (contactCoeffX N : ℤ) *
        (∑ v : Fin N, graphPureExcess G data.active v) +
      (contactCoeffD N : ℤ) *
        (∑ v : Fin N, graphContactDebtAt G data.active v) ≤
      (contactRhs N : ℤ) :=
  contact_inequality_of_construction G hn h4 data.toConstruction

/-- Exact order-67 contact inequality from the separated residuals when
`H 67 = 14`. -/
theorem contact_inequality_of_residuals_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) (data : GraphContactResiduals G) :
    26 * (∑ v : Fin 67, graphPureExcess G data.active v) +
      17 * (∑ v : Fin 67, graphContactDebtAt G data.active v) ≤ 2856 := by
  have h := contact_inequality_of_residuals G (by decide) h4 data
  have hC := safeSetCap_at_67 hH
  simpa [contactCoeffX, contactCoeffD, contactRhs, hC] using h

/-- Contact inequality from a safe-set cap and actual graph floor/fuel
incidence. -/
theorem contact_inequality_of_cap_incidence {N : ℕ} (G : SimpleGraph (Fin N))
    (hn : 67 ≤ N) (h4 : G.CliqueFree 4)
    (cap : GraphSafeSetCapResidual G) (data : ContactFloorFuelIncidence G) :
    (contactCoeffX N : ℤ) *
        (∑ v : Fin N, graphPureExcess G data.active v) +
      (contactCoeffD N : ℤ) *
        (∑ v : Fin N, graphContactDebtAt G data.active v) ≤
      (contactRhs N : ℤ) :=
  contact_inequality_of_construction G hn h4
    (GraphContactConstruction.ofIncidence cap data)

/-- Exact order-67 contact inequality from a safe-set cap and actual graph
floor/fuel incidence when `H 67 = 14`. -/
theorem contact_inequality_of_cap_incidence_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4)
    (cap : GraphSafeSetCapResidual G) (data : ContactFloorFuelIncidence G) :
    26 * (∑ v : Fin 67, graphPureExcess G data.active v) +
      17 * (∑ v : Fin 67, graphContactDebtAt G data.active v) ≤ 2856 := by
  have h := contact_inequality_of_cap_incidence G (by decide) h4 cap data
  have hC := safeSetCap_at_67 hH
  simpa [contactCoeffX, contactCoeffD, contactRhs, hC] using h

/-- Exact order-67 degree cap value when `H 67 = 14`. -/
theorem degreeCap_at_67 (hH : Erdos151.H 67 = 14) :
    degreeCap 67 = 13 := by
  simpa [degreeCap] using safeSetCap_at_67 hH

/-- Exact order-67 consequence of the safe-set cap residual. -/
theorem GraphSafeSetCapResidual.degree_le_at_67 (hH : Erdos151.H 67 = 14)
    {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (data : GraphSafeSetCapResidual G) (v : Fin 67) :
    graphDegree G v ≤ 13 := by
  have h := data.degree_le h4 v
  simpa [degreeCap_at_67 hH] using h

/-- Exact order-67 form of the safe-set cap field. -/
theorem GraphContactConstruction.cap_at_67 (hH : Erdos151.H 67 = 14)
    {G : SimpleGraph (Fin 67)}
    (data : GraphContactConstruction G) : graphCap G 13 := by
  simpa [degreeCap_at_67 hH] using data.cap

/-- Exact order-67 tight-root output at a degree-thirteen root. -/
theorem GraphContactConstruction.tightRoots_at_67 (hH : Erdos151.H 67 = 14)
    {G : SimpleGraph (Fin 67)}
    (data : GraphContactConstruction G) {v : Fin 67}
    (hdeg : graphDegree G v = 13) :
    graphFullColumns G v ∧ graphCleanSupports G v :=
  data.tightRoots v (by simpa [degreeCap_at_67 hH] using hdeg)

end PriceConstructionTheory

end Erdos151.GeneralContactEstimates
