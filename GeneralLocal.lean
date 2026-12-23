import GeneralLower
import order67_lean.master.Local

/-! # Structured parametric local hypothesis

This module packages the local-density and comparison obligations used by the
general lower-layer argument into a structured `GeneralLocal.Local n` object,
mirroring the treatment of `GeneralLower.Lower n`.

The structural data consists of:

* `density : GeneralLower.Local P`, the generalized local-density and
  comparison obligations already exposed by `GeneralLower`;
* `order67Local : n = 67 → Master.Local`, the order-67 catalogue interface.

At `n = 67` the translations `toMasterLocal` and `ofMasterLocal` identify
`GeneralLocal.Local 67` with `Master.Local` together with an explicit package of
generalized local obligations.  The round-trip lemmas are proved without
`sorry`.
-/

namespace Erdos151.GeneralLocal

open Erdos151.GeneralLower

/-- Generalized local-density and comparison obligations at ambient order `n`. -/
abbrev Obligations (n : ℕ) : Prop :=
  GeneralLower.Local (GeneralLower.defaultParams n)

/-- Structured local hypothesis with an explicit parameter tuple. -/
structure LocalWithParams {n : ℕ} (P : FactsParams n) where
  /-- The generalized local-density and comparison obligations. -/
  density : GeneralLower.Local P
  /-- The order-67 local-catalogue interface, vacuous away from `n = 67`. -/
  order67Local : n = 67 → Erdos151.Order67.Master.Local

/-- Structured local hypothesis indexed by the ambient order `n`. -/
abbrev Local (n : ℕ) := LocalWithParams (GeneralLower.defaultParams n)

/-- Project the generalized local-density obligations from a structured local
hypothesis. -/
theorem Local.toObligations {n : ℕ} (a : Local n) : Obligations n :=
  a.density

/-- The order-67 specialization of the generalized local obligations. -/
theorem Local.toObligations_at_67 {a : Local 67} :
    a.toObligations = a.density :=
  rfl

/-- Project a structured order-67 local hypothesis to the order-67 master
catalogue. -/
def toMasterLocal (a : Local 67) : Erdos151.Order67.Master.Local :=
  a.order67Local rfl

/-- Construct a structured order-67 local hypothesis from an order-67 master
catalogue and an explicit package of generalized local obligations. -/
def ofMasterLocal (a : Erdos151.Order67.Master.Local)
    (density : GeneralLower.Local Erdos151.GeneralLower.factsParams67) :
    Local 67 where
  density := density
  order67Local := fun _ => a

/-- Projecting after reconstructing recovers the order-67 master catalogue. -/
theorem toMasterLocal_ofMasterLocal (a : Erdos151.Order67.Master.Local)
    (density : GeneralLower.Local Erdos151.GeneralLower.factsParams67) :
    toMasterLocal (ofMasterLocal a density) = a :=
  rfl

/-- Reconstructing from the projections recovers the structured order-67 local
hypothesis. -/
theorem ofMasterLocal_toMasterLocal (a : Local 67) :
    ofMasterLocal (toMasterLocal a) a.density = a := by
  cases a with
  | mk density order67Local =>
    dsimp [ofMasterLocal, toMasterLocal]

/-- Exact order-67 specialization of the generalized local obligations to the
order-67 parameter tuple. -/
theorem obligations_at_67 :
    Obligations 67 = GeneralLower.Local Erdos151.GeneralLower.factsParams67 :=
  rfl

/- ## Discharged small density sub-obligations

The following lemmas generalize small density ingredients from
`order67_lean/lowerdensity/` without the full local census.  They are
parametric in the ambient order `n` and specialize exactly at `n = 67`. -/

/-- Parametric excess comparison (the `Lower33.exc_le` density obligation):
the excess of any witness is at most the excess of the marked active-support
graph `J G`.  This is the `GeneralLocal` presentation of the obligation
discharged in `GeneralLower.exc_le`. -/
theorem exc_le {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Witness G Q) :
    exc Q ≤ exc (J G) :=
  GeneralLower.exc_le h4 w

/-- Parametric path-floor transfer (the `LowerDensity.pathFloor` density
bound): under the order floor `27`, the rank bound
`(26, 31, 18, 64, 102)`, and witness order at most `31`, parity forces excess
at least `18`. -/
theorem pathFloor {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (fl : OrderFloor G 27)
    (rank : RankBound G 26 31 18 64 102)
    (w : Witness G Q) (small : order Q ≤ 31) :
    18 ≤ exc Q := by
  have even := even_exc Q
  by_contra h
  have lo : 27 ≤ order Q := fl Q w
  have h16 : exc Q ≤ 16 := by omega
  have ri := rank Q w (by omega) small (by omega : exc Q ≤ (18 : ℤ))
  omega

/-- Strictness/parity density floors (the `LowerDensity.floors` density
bound): a strict density inequality together with even excess yields the
`14, 16, 18, 20` excess floors at orders `24, 28, 32, 36`. -/
theorem densityFloors {n : ℕ} (Q : SimpleGraph (Fin n))
    (strict : (order Q : ℤ) < 2 * exc Q) (lo : 24 ≤ order Q) :
    14 ≤ exc Q ∧
      (28 ≤ order Q → 16 ≤ exc Q) ∧
      (32 ≤ order Q → 18 ≤ exc Q) ∧
      (36 ≤ order Q → 20 ≤ exc Q) := by
  have even := even_exc Q
  omega

/-- Exact order-67 specialization of the path-floor transfer with the
order-67 constants `26, 31, 18, 64, 102`. -/
theorem pathFloor_at_67 {G Q : SimpleGraph (Fin 67)}
    (fl : OrderFloor G 27)
    (rank : RankBound G 26 31 18 64 102)
    (w : Witness G Q) (small : order Q ≤ 31) :
    18 ≤ exc Q :=
  pathFloor fl rank w small

/-- Exact order-67 specialization of the strictness/parity density floors. -/
theorem densityFloors_at_67 (Q : SimpleGraph (Fin 67))
    (strict : (order Q : ℤ) < 2 * exc Q) (lo : 24 ≤ order Q) :
    14 ≤ exc Q ∧
      (28 ≤ order Q → 16 ≤ exc Q) ∧
      (32 ≤ order Q → 18 ≤ exc Q) ∧
      (36 ≤ order Q → 20 ≤ exc Q) :=
  densityFloors Q strict lo

end Erdos151.GeneralLocal
