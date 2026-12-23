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

end Erdos151.GeneralLocal
