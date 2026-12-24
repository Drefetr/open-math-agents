import GeneralLocal
import order67_lean.master.Core

/-! # Structured parametric late-region (`Local28`) hypothesis

This module packages the generalized late-region obligations used by the
parametric lower-order argument, mirroring the treatment of
`GeneralLower.Lower n` and `GeneralLocal.Local n`.

The structure consists of:

* three explicit generalized late-region obligations:
  * `ledger`: the generalized score-ledger/order-floor obligation;
  * `census`: the generalized region high-count bound;
  * `pairs`: the generalized paired-census support bound;
* `order67Local28 : n = 67 → ∀ a, Master.Local28 a`, exposing the exact
  order-67 master late-region hypothesis for every catalogue.

At `n = 67`, `toMasterLocal28` projects the structured hypothesis to
`Erdos151.Order67.Master.Local28` for any chosen master catalogue, and
`ofMasterLocal28` reconstructs it from generalized obligations and a family of
order-67 master late-region hypotheses. -/

namespace Erdos151.GeneralLocal28

open Erdos151.GeneralLower
open Erdos151.GeneralContactEstimates

/-- Generalized late-region ledger obligation under the actual safe-set cap
`H n - 1`. -/
def LateLedger (n : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (safeSetCap n) → NoSigning G → Complete G →
    ∀ Q : SimpleGraph (Fin n), Witness G Q → order Q ≤ n

/-- Generalized region-census high-count obligation under the actual
safe-set cap. -/
def LateCensus (n : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (safeSetCap n) → graphHighCount G ≤ n

/-- Generalized paired-census support obligation under the actual safe-set
cap.  The active/high disjointness is now derived from
`highDegreeThreshold n = H n - 8` and the safe cap `H n - 1`. -/
def LatePairs (n : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (safeSetCap n) →
    supportSize G + graphHighCount G ≤ n

/-- Generalized late-region witness floor above the high-count threshold.

In the order-67 reduction, after `lower33` produces at least `33` highs,
`chartInputs` and `order28` raise the witness order floor from `27` to `28`.
The parametric obligation records the same one-step late-region floor under
the safe-set cap and the threshold `highCountThreshold n`. -/
def LateFloor (n : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (safeSetCap n) → NoSigning G → Complete G →
    ¬ Erdos151.General.Colourable G →
    highCountThreshold n ≤ graphHighCount G →
    OrderFloor G ((defaultParams n).orderFloor + 1)

/-- Generalized late-region upper bound on the high count.

At order 67 this is the `high39` conclusion `highCount G ≤ 39`; parametrically
it bounds the high count by `highCountThreshold n + 6`. -/
def LateUpper (n : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (safeSetCap n) → NoSigning G → Complete G →
    ¬ Erdos151.General.Colourable G →
    highCountThreshold n ≤ graphHighCount G →
    graphHighCount G ≤ highCountThreshold n + 6

/-- Package of the generalized late-region obligations. -/
structure Obligations (n : ℕ) : Prop where
  /-- The generalized late-region score ledger. -/
  ledger : LateLedger n
  /-- The generalized region-census bound. -/
  census : LateCensus n
  /-- The generalized paired-census bound. -/
  pairs : LatePairs n
  /-- The late-region witness order floor after `lower33`. -/
  floor : LateFloor n
  /-- The late-region high-count upper bound mirroring `high39`. -/
  upper : LateUpper n

/-- Structured late-region hypothesis with an explicit parameter tuple. -/
structure Local28WithParams {n : ℕ} (_P : FactsParams n) : Prop
    extends Obligations n where
  /-- The order-67 late-region interface for every order-67 catalogue. -/
  order67Local28 : n = 67 →
    ∀ a : Erdos151.Order67.Master.Local,
      Erdos151.Order67.Master.Local28 a

/-- Structured late-region hypothesis indexed by the ambient order `n`. -/
abbrev Local28 (n : ℕ) : Prop :=
  Local28WithParams (defaultParams n)

/-- Project a structured order-67 late-region hypothesis to the order-67
master `Local28` hypothesis for a chosen catalogue. -/
theorem toMasterLocal28 (l : Local28 67)
    (a : Erdos151.Order67.Master.Local) :
    Erdos151.Order67.Master.Local28 a :=
  l.order67Local28 rfl a

/-- Project the whole family of order-67 master late-region hypotheses. -/
theorem toMasterLocal28Family (l : Local28 67) :
    ∀ a : Erdos151.Order67.Master.Local,
      Erdos151.Order67.Master.Local28 a :=
  l.order67Local28 rfl

/-- Build a structured order-67 late-region hypothesis from generalized
obligations and a family of order-67 master late-region hypotheses. -/
theorem ofMasterLocal28 (obligations : Obligations 67)
    (family : ∀ a : Erdos151.Order67.Master.Local,
      Erdos151.Order67.Master.Local28 a) : Local28 67 where
  ledger := obligations.ledger
  census := obligations.census
  pairs := obligations.pairs
  floor := obligations.floor
  upper := obligations.upper
  order67Local28 := fun _ => family

/-- The order-67 projection after reconstruction recovers the chosen master
late-region hypothesis. -/
theorem toMasterLocal28_ofMasterLocal28 (obligations : Obligations 67)
    (family : ∀ a : Erdos151.Order67.Master.Local,
      Erdos151.Order67.Master.Local28 a)
    (a : Erdos151.Order67.Master.Local) :
    toMasterLocal28 (ofMasterLocal28 obligations family) a = family a :=
  rfl

/-- Reconstructing from the projections recovers the structured order-67
late-region hypothesis. -/
theorem ofMasterLocal28_toMasterLocal28 (l : Local28 67) :
    ofMasterLocal28 l.toObligations (toMasterLocal28Family l) = l := by
  cases l with
  | mk obligations order67Local28 => rfl

end Erdos151.GeneralLocal28
