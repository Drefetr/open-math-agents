import GeneralN
import GeneralNoObstruction
import GeneralLower
import GeneralLocal
import GeneralLocal28
import GeneralRecurrence
import GeneralAllowance
import GeneralContactEstimates
import Order67Reduction
import Mathlib

/-! # Integration of the general recurrence, allowance, and contact estimates

This module assembles the n-parametric pieces from `GeneralN`,
`GeneralRecurrence`, `GeneralAllowance`, `GeneralContactEstimates`, and
`GeneralNoObstruction` into a general `of_upper`-style proof path.  The
colourability bridge, cap equivalence, and capped noncolourable exclusion
interface are discharged in `GeneralColourability.lean`; `NoObstruction n` is
derived from the structured `local`, `lower`, and `local28` inputs through the
parametric reduction and core-reduction theorem in
`GeneralNoObstruction.lean`.  The structured `local` input is the reduced
`GeneralLocal.Local n` whose five former local fields are supplied by the
parametric theorems in `GeneralLocal.lean`; there are no `sorry`s in this
module.
-/

namespace Erdos151.GeneralIntegration

set_option linter.unusedVariables false

open SimpleGraph
open scoped Classical

/-- Ramsey-size bound `H n ≤ n`.  This is the general analogue of the
    `H_le` fact used by the order-67 threshold bridge. -/
theorem H_le (n : ℕ) : Erdos151.H n ≤ n := by
  unfold Erdos151.H
  apply csSup_le
  · exact ⟨0, fun G _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  · intro k hk
    obtain ⟨S, hS⟩ := hk ⊥ (cliqueFree_bot (by decide : 2 ≤ 3))
    simpa [hS.card_eq] using Finset.card_le_univ S

/-- Parametric colourability predicate: a good edge-colouring of the marked
(nonbare) graph.  For `n = 67` this is the order-67 `Threshold.Colourable`
predicate.  It is re-exported from `Erdos151.General` so that the integration
layer uses the actual colourability notion rather than a placeholder. -/
abbrev Colourable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  Erdos151.General.Colourable G

/-- General bridge from a colourable graph to a safe set of Ramsey size.
This is the parametric version of `Erdos151.Order67.Threshold.safe_of_colourable`;
the colourability-to-comparison-graph argument is proved in
`GeneralColourability.lean`. -/
theorem safe_of_colourable_general {n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : Colourable G) :
    ∃ S, S.card = Erdos151.H n ∧ Erdos151.Order67.Safe G S :=
  Erdos151.General.safe_of_colourable hc

/-- General high-count/exclusion bridge.

    This mirrors `Erdos151.Order67.Threshold.safe_fourteen_of_exclusion`.  A
    capped noncolourable host is ruled out by the supplied exclusion function;
    the cap equivalence is `cap_iff_no_largeSafe` / `cap_iff_no_fourteen_at_67`
    below.  The high-count threshold is the incidence-derived
    `Erdos151.General.h n` (equivalently the `highCount` field of
    `Erdos151.General.Inputs n`). -/
theorem safe_of_exclusion_general {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4)
    (close : G.CliqueFree 4 →
      Erdos151.General.GeneralCapped G → ¬ Colourable G → False) :
    ∃ S, Erdos151.H n ≤ S.card ∧ Erdos151.Order67.Safe G S :=
  Erdos151.General.safe_of_exclusion h4 close

/-- Parametric cap equivalence: a safe-set cap is equivalent to the absence of
a safe set larger than the cap.  This is the finset form of
`Erdos151.General.ContactEstimates.graphCap_iff_no_largeSafe`. -/
theorem cap_iff_no_largeSafe {n : ℕ} (G : SimpleGraph (Fin n)) (C : ℕ) :
    Erdos151.GeneralContactEstimates.graphCap G C ↔
      ¬ ∃ S : Finset (Fin n), Erdos151.Order67.Safe G S ∧ C < S.card :=
  Erdos151.General.cap_iff_no_largeSafe G C

/-- Finset-cardinality form of the safe-set cap. -/
theorem graphCap_iff_order67Cap {n : ℕ} (G : SimpleGraph (Fin n)) (C : ℕ) :
    Erdos151.GeneralContactEstimates.graphCap G C ↔
      ∀ S : Finset (Fin n), Erdos151.Order67.Safe G S → S.card ≤ C :=
  Erdos151.General.graphCap_iff_order67Cap G C

/-- Exact order-67 cap equivalence, matching `Adapters.cap_iff_no_fourteen`. -/
theorem cap_iff_no_fourteen_at_67 (G : SimpleGraph (Fin 67)) :
    Erdos151.GeneralContactEstimates.graphCap G 13 ↔
      ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Erdos151.Order67.Safe G S :=
  Erdos151.General.cap_iff_no_fourteen_at_67 G

/-- Exact order-67 colourable-to-safe-set bridge: when `H 67 = 14`, a
colourable host has a safe fourteen-set. -/
theorem safe_fourteen_of_colourable_at_67 (hH : Erdos151.H 67 = 14)
    {G : SimpleGraph (Fin 67)} (hc : Colourable G) :
    ∃ S, S.card = 14 ∧ Erdos151.Order67.Safe G S := by
  obtain ⟨S, hcard, hs⟩ := safe_of_colourable_general hc
  exact ⟨S, by simpa [hH] using hcard, hs⟩

/-- Exact order-67 exclusion bridge: when `H 67 = 14`, a capped noncolourable
host is excluded and a safe fourteen-set exists. -/
theorem safe_fourteen_of_exclusion_at_67 (hH : Erdos151.H 67 = 14)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4)
    (close : G.CliqueFree 4 →
      Erdos151.General.GeneralCapped G → ¬ Colourable G → False) :
    ∃ S, 14 ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  obtain ⟨S, hcard, hs⟩ := safe_of_exclusion_general h4 close
  exact ⟨S, by simpa [hH] using hcard, hs⟩

/-- Parametric capped noncolourable exclusion: a `NoObstruction n` hypothesis
gives the exclusion function consumed by `safe_of_exclusion_general`. -/
theorem close_of_noObstruction {n : ℕ} {G : SimpleGraph (Fin n)}
    (exclude : Erdos151.General.NoObstruction n) (h4 : G.CliqueFree 4)
    (cap : Erdos151.General.GeneralCapped G) (bad : ¬ Colourable G) :
    False :=
  Erdos151.General.close_of_noObstruction exclude h4 cap bad

/-- Derived capped noncolourable exclusion for `Inputs n`.  Together with
`close_of_noObstruction` this is the parametric counterpart of
`Master.noObstruction`; the exclusion is now derived from the structured
`local`, `lower`, and `local28` fields through the general core-reduction
theorem. -/
theorem noObstruction (n : ℕ) (inputs : Erdos151.General.Inputs n) :
    Erdos151.General.NoObstruction n :=
  Erdos151.General.Inputs.noObstruction inputs

/-- Re-export of the parametric reduction existence theorem. -/
theorem reduction_exists {n : ℕ} (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.safeSetCap n))
    (bad : ¬ Colourable G) :
    ∃ F : SimpleGraph (Fin n),
      Erdos151.GeneralNoObstruction.ReductionOutput G F :=
  Erdos151.GeneralNoObstruction.reduction_exists G h4 cap bad

/-- Re-export of the parametric core reduction. -/
theorem coreReduced (n : ℕ)
    (locData : Erdos151.GeneralLocal.Local n)
    (lower : Erdos151.GeneralLower.Lower n)
    (local28 : Erdos151.GeneralLocal28.Local28 n) :
    Erdos151.General.NoObstruction n :=
  Erdos151.GeneralNoObstruction.coreReduced n locData lower local28

/-- Projection of the structured local hypothesis carried by `Inputs n`. -/
def localData (n : ℕ) (inputs : Erdos151.General.Inputs n) :
    Erdos151.GeneralLocal.Local n :=
  inputs.«local»

/-- Projection of the structured lower hypothesis carried by `Inputs n`. -/
theorem lower (n : ℕ) (inputs : Erdos151.General.Inputs n) :
    Erdos151.GeneralLower.Lower n :=
  inputs.lower

/-- Projection of the structured late-region hypothesis carried by `Inputs n`. -/
theorem local28Data (n : ℕ) (inputs : Erdos151.General.Inputs n) :
    Erdos151.GeneralLocal28.Local28 n :=
  inputs.local28

/-- The general high-count exclusion endpoint `through32` re-exported for the
structured local and lower hypotheses indexed by the ambient order. -/
theorem through32_bridge {n : ℕ} {G : SimpleGraph (Fin n)}
    (P : Erdos151.GeneralLower.FactsParams n)
    (a : Erdos151.GeneralLocal.LocalWithParams P)
    (l : Erdos151.GeneralLower.LowerWithParams P)
    (b : Erdos151.GeneralLower.Fixed G P) : False :=
  Erdos151.GeneralLower.through32 a.density l b

/-- The general `lower33` endpoint re-exported for `GeneralLocal.Local n` and
`GeneralLower.Lower n`. -/
theorem lower33_bridge {n : ℕ} {G : SimpleGraph (Fin n)}
    (a : Erdos151.GeneralLocal.Local n)
    (l : Erdos151.GeneralLower.Lower n)
    (b : Erdos151.GeneralLower.Bad G)
    (stop : Erdos151.GeneralLower.NoSigning G)
    (done : Erdos151.GeneralLower.Complete G)
    (lo : Erdos151.GeneralContactEstimates.highCountThreshold n - 7 ≤
      Erdos151.GeneralContactEstimates.graphHighCount G) :
    Erdos151.GeneralContactEstimates.highCountThreshold n ≤
      Erdos151.GeneralContactEstimates.graphHighCount G :=
  Erdos151.GeneralLower.lower33 a.density l b stop done lo

/-- `lower33` consumed directly from the structured `local` and `lower`
fields of `Inputs n`. -/
theorem inputs_lower33_bridge {n : ℕ} {G : SimpleGraph (Fin n)}
    (inputs : Erdos151.General.Inputs n)
    (b : Erdos151.GeneralLower.Bad G)
    (stop : Erdos151.GeneralLower.NoSigning G)
    (done : Erdos151.GeneralLower.Complete G)
    (lo : Erdos151.GeneralContactEstimates.highCountThreshold n - 7 ≤
      Erdos151.GeneralContactEstimates.graphHighCount G) :
    Erdos151.GeneralContactEstimates.highCountThreshold n ≤
      Erdos151.GeneralContactEstimates.graphHighCount G :=
  lower33_bridge inputs.«local» inputs.lower b stop done lo

/-- Deletion-recurrence bridge specialized to the exclusion interface: a
small-order base gives a colourable remainder along any potential-decreasing
deletion sequence. -/
theorem exclusion_recurrence_bridge {n : ℕ}
    (seq : ℕ → Erdos151.GeneralRecurrence.State n)
    (s₀ : Erdos151.GeneralRecurrence.State n)
    (h0 : seq 0 = s₀)
    (hstep : ∀ i, Erdos151.GeneralRecurrence.DeletionStep (seq i) (seq (i + 1)))
    (hpot : ∀ i, Erdos151.GeneralRecurrence.potential (seq (i + 1)) +
      Erdos151.GeneralRecurrence.dStep n ≤
      Erdos151.GeneralRecurrence.potential (seq i))
    (base : Erdos151.GeneralRecurrence.SmallOrderBase n) :
    ∃ k ≤ s₀.t + 1, Erdos151.GeneralRecurrence.ColourableRemainder (seq k) :=
  Erdos151.GeneralRecurrence.eventual_colourable_remainder n seq s₀ h0 hstep hpot base

/-- Same-walk bridge at a general threshold: terminal width, endpoint price,
and the required payment contradict one another. -/
theorem same_walk_bridge {W U e0 e1 p : ℤ}
    (terminal_width : Erdos151.GeneralAllowance.TerminalWidth W e0 e1 p)
    (endpoint_price : Erdos151.GeneralAllowance.EndpointPrice W U)
    (required_payment : Erdos151.GeneralAllowance.RequiredPayment U e0 e1 p) :
    False :=
  Erdos151.GeneralAllowance.same_walk_contradiction terminal_width endpoint_price
    required_payment

/-- Graph-realised payment bridge: any host carrying a `GraphPaymentBounds`
datum is impossible. -/
theorem graph_payment_bridge {N : ℕ} {G : SimpleGraph (Fin N)}
    (data : Erdos151.GeneralAllowance.GraphPaymentBounds N G) : False :=
  Erdos151.GeneralAllowance.GraphPaymentBounds.false data

/-- Order-67 endpoint same-walk bridge: the existing strict endpoint price
together with terminal width and required payment is contradictory. -/
theorem endpoint_same_walk_bridge {W L e0 e1 p : ℤ}
    (terminal_width : Erdos151.GeneralAllowance.TerminalWidth W e0 e1 p)
    (endpoint_price : W + 3 * (L - 1336) < 0)
    (required_payment :
      Erdos151.GeneralAllowance.RequiredPayment
        (Erdos151.GeneralAllowance.endpointUpper L) e0 e1 p) : False :=
  Erdos151.GeneralAllowance.endpoint_same_walk_contradiction terminal_width
    endpoint_price required_payment

/-- Re-export of the proved deletion-recurrence fact, making the base-case
    assumption `SmallOrderBase n` an explicit parameter. -/
theorem recurrence_reaches_colourable_remainder {n : ℕ}
    (seq : ℕ → Erdos151.GeneralRecurrence.State n)
    (s₀ : Erdos151.GeneralRecurrence.State n)
    (h0 : seq 0 = s₀)
    (hstep : ∀ i, Erdos151.GeneralRecurrence.DeletionStep (seq i) (seq (i + 1)))
    (hpot : ∀ i, Erdos151.GeneralRecurrence.potential (seq (i + 1)) +
      Erdos151.GeneralRecurrence.dStep n ≤
      Erdos151.GeneralRecurrence.potential (seq i))
    (base : Erdos151.GeneralRecurrence.SmallOrderBase n) :
    ∃ k ≤ s₀.t + 1, Erdos151.GeneralRecurrence.ColourableRemainder (seq k) :=
  Erdos151.GeneralRecurrence.eventual_colourable_remainder n seq s₀ h0 hstep hpot base

/-- Allowance bridge: the parametric monotonicity target. -/
theorem allowance_bridge (N : ℕ) (hn : 14 ≤ N) (k : ℕ) (g h : ℤ) (le : g ≤ h) :
    Erdos151.GeneralAllowance.allowance N k g ≤
      Erdos151.GeneralAllowance.allowance N k h := by
  exact Erdos151.GeneralAllowance.allowance_mono N hn k g h le

/-- Allowance step bridge: the parametric deletion-step inequality target. -/
theorem allowance_step_bridge (N : ℕ) (hn : 14 ≤ N) (k : ℕ) (g l : ℤ)
    (lt : l ≤ g / ((Erdos151.GeneralAllowance.denominatorOffset N + k) : ℤ)) :
    2 * l + Erdos151.GeneralAllowance.allowance N k
      (g + (Erdos151.GeneralAllowance.slackIncrement N : ℤ) - 2 * l) ≤
      Erdos151.GeneralAllowance.allowance N (k + 1) g := by
  exact Erdos151.GeneralAllowance.allowance_step N hn k g l lt

/-- Contact-estimate bridge: the parametric width-contact inequality target.

The bridge takes the explicit incidence data (active order, nonactive degree
sum, mass identity and pure-excess bound) as a parameter. -/
theorem width_contact_bridge (N : ℕ) (hn : 67 ≤ N) (W D E X : ℤ)
    (inc : Erdos151.GeneralContactEstimates.WidthIncidence N W D E X) :
    W + 2 * D ≤ Erdos151.GeneralContactEstimates.widthBase N + E + 2 * X := by
  exact Erdos151.GeneralContactEstimates.width_contact_inequality N hn W D E X inc

/-- Vertex-indexed width-contact bridge: the mass identity and the nonactive
pure-excess bound are derived from `WidthVertexData`. -/
theorem width_contact_bridge_of_vertices (N : ℕ) (hn : 67 ≤ N) (W D E X : ℤ)
    (data : Erdos151.GeneralContactEstimates.WidthVertexData N W D E X) :
    W + 2 * D ≤ Erdos151.GeneralContactEstimates.widthBase N + E + 2 * X := by
  exact Erdos151.GeneralContactEstimates.width_contact_inequality_of_vertices
    N hn W D E X data

/-- Contact-estimate bridge: the parametric contact inequality target,
conditional on a vertex-indexed contact-price certificate. -/
theorem contact_bridge (N : ℕ) (hn : 67 ≤ N) (X D : ℤ)
    (cert : Erdos151.GeneralContactEstimates.ContactPriceCertificate N X D) :
    (Erdos151.GeneralContactEstimates.contactCoeffX N : ℤ) * X +
      (Erdos151.GeneralContactEstimates.contactCoeffD N : ℤ) * D ≤
      (Erdos151.GeneralContactEstimates.contactRhs N : ℤ) := by
  exact Erdos151.GeneralContactEstimates.contact_inequality N hn X D cert

/-- Scalar contact bridge: the vertex-indexed price certificate is constructed
from the scalar feasibility conditions (local capacity bounds plus the dual
price inequality), using the canonical local dual price. -/
theorem contact_bridge_of_scalar (N : ℕ) (hn : 67 ≤ N) (X D : ℤ)
    (h : Erdos151.GeneralContactEstimates.ContactScalarFeasible N X D) :
    (Erdos151.GeneralContactEstimates.contactCoeffX N : ℤ) * X +
      (Erdos151.GeneralContactEstimates.contactCoeffD N : ℤ) * D ≤
      (Erdos151.GeneralContactEstimates.contactRhs N : ℤ) := by
  exact Erdos151.GeneralContactEstimates.contact_inequality_of_scalar N hn X D h

/-- The vertex-indexed certificate is nonempty exactly when the scalar
feasibility conditions hold. -/
theorem contact_certificate_iff_scalar (N : ℕ) (hn : 67 ≤ N) (X D : ℤ) :
    Nonempty (Erdos151.GeneralContactEstimates.ContactPriceCertificate N X D) ↔
      Erdos151.GeneralContactEstimates.ContactScalarFeasible N X D :=
  Erdos151.GeneralContactEstimates.contactPriceCertificate_iff_scalar N hn X D

/-- The general bare-edge predicate agrees with the order-67 `Bare`
definition. -/
theorem graphBare_eq_order67Bare {N : ℕ} (G : SimpleGraph (Fin N)) :
    Erdos151.GeneralContactEstimates.graphBare G = Erdos151.Order67.Bare G := by
  funext u v
  rfl

/-- Graph-data width-contact bridge: an ambient `K₄`-free graph together with
an active-vertex predicate produces the vertex incidence datum, using the full
ambient marked excess `E`. -/
theorem graph_width_contact_bridge {N : ℕ} (G : SimpleGraph (Fin N))
    (hn : 67 ≤ N) (h4 : G.CliqueFree 4) (active : Fin N → Prop) :
    Erdos151.GeneralContactEstimates.graphWidth G +
        2 * Erdos151.GeneralContactEstimates.graphDebt G active ≤
      Erdos151.GeneralContactEstimates.widthBase N +
        Erdos151.GeneralContactEstimates.graphMarkedExcess G active +
        2 * (∑ v : Fin N,
          Erdos151.GeneralContactEstimates.graphPureExcess G active v) :=
  Erdos151.GeneralContactEstimates.graph_width_contact_inequality G hn h4 active

/-- Graph-data width-contact bridge with induced excess `e` and the explicit
crossing-mark term. -/
theorem graph_width_contact_bridge_induced {N : ℕ} (G : SimpleGraph (Fin N))
    (hn : 67 ≤ N) (h4 : G.CliqueFree 4) (active : Fin N → Prop) :
    Erdos151.GeneralContactEstimates.graphWidth G +
        2 * Erdos151.GeneralContactEstimates.graphDebt G active ≤
      Erdos151.GeneralContactEstimates.widthBase N +
        Erdos151.GeneralContactEstimates.graphInducedExcess G active +
        Erdos151.GeneralContactEstimates.graphCrossingMarks G active +
        2 * (∑ v : Fin N,
          Erdos151.GeneralContactEstimates.graphPureExcess G active v) :=
  Erdos151.GeneralContactEstimates.graph_width_contact_inequality_induced G hn h4 active

/-- Exact order-67 graph-data width-contact bridge when `H 67 = 14`. -/
theorem graph_width_contact_bridge_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) (active : Fin 67 → Prop) :
    Erdos151.GeneralContactEstimates.graphWidth G +
        2 * Erdos151.GeneralContactEstimates.graphDebt G active ≤
      1206 +
        Erdos151.GeneralContactEstimates.graphMarkedExcess G active +
        2 * (∑ v : Fin 67,
          Erdos151.GeneralContactEstimates.graphPureExcess G active v) :=
  Erdos151.GeneralContactEstimates.graph_width_contact_inequality_at_67 hH G h4 active

/-- Exact order-67 induced-excess graph-data width-contact bridge with the
crossing-mark term kept explicit. -/
theorem graph_width_contact_bridge_induced_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) (active : Fin 67 → Prop) :
    Erdos151.GeneralContactEstimates.graphWidth G +
        2 * Erdos151.GeneralContactEstimates.graphDebt G active ≤
      1206 +
        Erdos151.GeneralContactEstimates.graphInducedExcess G active +
        Erdos151.GeneralContactEstimates.graphCrossingMarks G active +
        2 * (∑ v : Fin 67,
          Erdos151.GeneralContactEstimates.graphPureExcess G active v) :=
  Erdos151.GeneralContactEstimates.graph_width_contact_inequality_induced_at_67
    hH G h4 active

/-- Graph-data contact bridge: a `K₄`-free ambient graph with a
`GraphContactData` datum (including the residual dual-price bound) yields the
contact inequality. -/
theorem graph_contact_bridge {N : ℕ} (G : SimpleGraph (Fin N))
    (hn : 67 ≤ N) (h4 : G.CliqueFree 4)
    (data : Erdos151.GeneralContactEstimates.GraphContactData G) :
    (Erdos151.GeneralContactEstimates.contactCoeffX N : ℤ) * data.excess +
      (Erdos151.GeneralContactEstimates.contactCoeffD N : ℤ) * data.debt ≤
      (Erdos151.GeneralContactEstimates.contactRhs N : ℤ) :=
  Erdos151.GeneralContactEstimates.graph_contact_inequality G hn h4 data

/-- Exact order-67 graph-data contact bridge when `H 67 = 14`. -/
theorem graph_contact_bridge_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4)
    (data : Erdos151.GeneralContactEstimates.GraphContactData G) :
    26 * data.excess + 17 * data.debt ≤ 2856 :=
  Erdos151.GeneralContactEstimates.graph_contact_inequality_at_67 hH G h4 data

/-- Dual-price certificate bridge: a vertex-indexed graph dual contact-price
certificate (local price inequalities, pair-charge antisymmetry, and total row
budget) yields the contact inequality. -/
theorem graph_contact_dual_bridge {N : ℕ} (G : SimpleGraph (Fin N))
    (hn : 67 ≤ N) (h4 : G.CliqueFree 4)
    (cert : Erdos151.GeneralContactEstimates.ContactDualCertificate G) :
    (Erdos151.GeneralContactEstimates.contactCoeffX N : ℤ) *
        (∑ v : Fin N,
          Erdos151.GeneralContactEstimates.graphPureExcess G cert.active v) +
      (Erdos151.GeneralContactEstimates.contactCoeffD N : ℤ) *
        (∑ v : Fin N,
          Erdos151.GeneralContactEstimates.graphContactDebtAt G cert.active v) ≤
      (Erdos151.GeneralContactEstimates.contactRhs N : ℤ) :=
  Erdos151.GeneralContactEstimates.contact_inequality_of_dual_certificate G hn h4 cert

/-- Exact order-67 dual-price certificate bridge when `H 67 = 14`. -/
theorem graph_contact_dual_bridge_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4)
    (cert : Erdos151.GeneralContactEstimates.ContactDualCertificate G) :
    26 * (∑ v : Fin 67,
        Erdos151.GeneralContactEstimates.graphPureExcess G cert.active v) +
      17 * (∑ v : Fin 67,
        Erdos151.GeneralContactEstimates.graphContactDebtAt G cert.active v) ≤ 2856 :=
  Erdos151.GeneralContactEstimates.contact_inequality_of_dual_certificate_at_67 hH G h4 cert

/-- Floor/fuel incidence bridge: contact-floor and contact-fuel data (together
with the remaining price rows) yield the contact inequality. -/
theorem graph_contact_floor_fuel_bridge {N : ℕ} (G : SimpleGraph (Fin N))
    (hn : 67 ≤ N) (h4 : G.CliqueFree 4)
    (data : Erdos151.GeneralContactEstimates.ContactFloorFuelCertificate G) :
    (Erdos151.GeneralContactEstimates.contactCoeffX N : ℤ) *
        (∑ v : Fin N,
          Erdos151.GeneralContactEstimates.graphPureExcess G data.active v) +
      (Erdos151.GeneralContactEstimates.contactCoeffD N : ℤ) *
        (∑ v : Fin N,
          Erdos151.GeneralContactEstimates.graphContactDebtAt G data.active v) ≤
      (Erdos151.GeneralContactEstimates.contactRhs N : ℤ) :=
  Erdos151.GeneralContactEstimates.contact_inequality_of_floor_fuel G hn h4 data

/-- Exact order-67 floor/fuel incidence bridge when `H 67 = 14`. -/
theorem graph_contact_floor_fuel_bridge_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4)
    (data : Erdos151.GeneralContactEstimates.ContactFloorFuelCertificate G) :
    26 * (∑ v : Fin 67,
        Erdos151.GeneralContactEstimates.graphPureExcess G data.active v) +
      17 * (∑ v : Fin 67,
        Erdos151.GeneralContactEstimates.graphContactDebtAt G data.active v) ≤ 2856 :=
  Erdos151.GeneralContactEstimates.contact_inequality_of_floor_fuel_at_67 hH G h4 data

/-- Actual graph floor/fuel incidence bridge. -/
theorem graph_contact_floor_fuel_incidence_bridge {N : ℕ} (G : SimpleGraph (Fin N))
    (hn : 67 ≤ N) (h4 : G.CliqueFree 4)
    (data : Erdos151.GeneralContactEstimates.ContactFloorFuelIncidence G) :
    (Erdos151.GeneralContactEstimates.contactCoeffX N : ℤ) *
        (∑ v : Fin N,
          Erdos151.GeneralContactEstimates.graphPureExcess G data.active v) +
      (Erdos151.GeneralContactEstimates.contactCoeffD N : ℤ) *
        (∑ v : Fin N,
          Erdos151.GeneralContactEstimates.graphContactDebtAt G data.active v) ≤
      (Erdos151.GeneralContactEstimates.contactRhs N : ℤ) :=
  Erdos151.GeneralContactEstimates.contact_inequality_of_floor_fuel_incidence G hn h4 data

/-- Exact order-67 actual graph floor/fuel incidence bridge when `H 67 = 14`. -/
theorem graph_contact_floor_fuel_incidence_bridge_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4)
    (data : Erdos151.GeneralContactEstimates.ContactFloorFuelIncidence G) :
    26 * (∑ v : Fin 67,
        Erdos151.GeneralContactEstimates.graphPureExcess G data.active v) +
      17 * (∑ v : Fin 67,
        Erdos151.GeneralContactEstimates.graphContactDebtAt G data.active v) ≤ 2856 :=
  Erdos151.GeneralContactEstimates.contact_inequality_of_floor_fuel_incidence_at_67 hH G h4 data

/-- General `of_upper`-style proof path.

    This mirrors `Erdos151.Order67.Master.of_upper`.  The colourable case uses
    `safe_of_colourable_general`; the case with an already large safe set uses
    the Ramsey upper bound; the capped noncolourable case invokes the derived
    exclusion `noObstruction n inputs` through `close_of_noObstruction` and
    the cap equivalence. -/
theorem general_of_upper
    (n : ℕ)
    (inputs : Erdos151.General.Inputs n)
    (upper : Erdos151.H n ≤ Erdos151.H n)
    (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  apply (Erdos151.Order67.exists_safe_iff_transversal_le h4 (H_le n)).mp
  by_cases good : Colourable G
  · obtain ⟨S, h, s⟩ := safe_of_colourable_general good
    exact ⟨S, by omega, s⟩
  by_cases safe : ∃ S : Finset (Fin n), Erdos151.H n ≤ S.card ∧
      Erdos151.Order67.Safe G S
  · obtain ⟨S, h, s⟩ := safe
    exact ⟨S, upper.trans h, s⟩
  · -- The capped noncolourable branch is discharged from the exclusion
    -- derived from the structured local/lower/local28 inputs; this uses the
    -- cap equivalence and the recurrence/allowance/contact bridges above.
    have hpos : 0 < Erdos151.H n := by
      by_contra hle
      have hzero : Erdos151.H n = 0 := Nat.eq_zero_of_not_pos hle
      apply safe
      exact ⟨∅, by simp [hzero], Erdos151.General.empty_safe G⟩
    have hcap : Erdos151.GeneralContactEstimates.graphCap G (Erdos151.H n - 1) := by
      rw [graphCap_iff_order67Cap]
      intro S hs
      have hlt : ¬ Erdos151.H n ≤ S.card := fun hle => safe ⟨S, hle, hs⟩
      omega
    have capped : Erdos151.General.GeneralCapped G := ⟨hpos, hcap⟩
    have bad : ¬ Colourable G :=
      Erdos151.General.not_colourable_of_cap hpos hcap
    exact (close_of_noObstruction (noObstruction n inputs) h4 capped bad).elim

/-- Parametric fuel split / reverse payment bridge. -/
theorem graph_fuel_split_bridge {N : ℕ} {G : SimpleGraph (Fin N)} {C : ℕ}
    {v : Fin N} (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G C)
    (low : ¬ Erdos151.GeneralContactEstimates.graphHigh G v)
    (hdeg : Erdos151.GeneralContactEstimates.graphDegree G v = C)
    (col : Erdos151.GeneralContactEstimates.graphFullColumns G v)
    (clean : Erdos151.GeneralContactEstimates.graphCleanSupports G v) :
    Erdos151.GeneralContactEstimates.GraphPrivateBareRepair G v ∨
      6 ≤ Erdos151.GeneralContactEstimates.graphOutgoing G v :=
  Erdos151.GeneralContactEstimates.graphFuelSplit_private h4 cap low hdeg col clean

/-- Parametric Hall matching for the private bare repair assignment. -/
theorem graph_private_matching_bridge {N : ℕ} (hN : 0 < N)
    (X : Finset (Fin N)) (t : Fin N → Finset (Fin N))
    (fam : Erdos151.GeneralContactEstimates.GraphOptionFamily X t) :
    ∃ ends : Fin N → Fin N, Set.InjOn ends X ∧ ∀ x ∈ X, ends x ∈ t x :=
  Erdos151.GeneralContactEstimates.graph_private_bare_matching hN X t fam

/-- Active-five bare-vertex bound bridge. -/
theorem graph_active_five_bridge {N : ℕ} {G : SimpleGraph (Fin N)} {x : Fin N}
    {raw : ℤ}
    (hfloor : 186 ≤ Erdos151.GeneralContactEstimates.graphContactFloorSum G x)
    (hin : 0 ≤ Erdos151.GeneralContactEstimates.graphIncoming G x)
    (hbasic : Erdos151.GeneralContactEstimates.graphContactFloorSum G x +
      Erdos151.GeneralContactEstimates.graphIncoming G x ≤ raw)
    (hraw : raw ≤ 112 +
      8 * (Erdos151.GeneralContactEstimates.graphBareDegree G x : ℤ) +
      16 * (Erdos151.GeneralContactEstimates.graphHighBare G x : ℤ))
    (hb : Erdos151.GeneralContactEstimates.graphBareDegree G x = 5) :
    3 ≤ Erdos151.GeneralContactEstimates.graphHighBare G x :=
  Erdos151.GeneralContactEstimates.graphActiveFiveBound hfloor hin hbasic hraw hb

/-- Pure-root raw contact bound bridge. -/
theorem graph_historic_raw_bridge {N : ℕ} {G : SimpleGraph (Fin N)} {v : Fin N}
    (pure : Erdos151.GeneralContactEstimates.graphPureRoot G v) :
    (∑ x ∈ Erdos151.GeneralContactEstimates.graphCoverOutsiders G v,
      (Erdos151.GeneralContactEstimates.graphContactLambda2 G v x : ℤ)) ≤
      2 * Erdos151.GeneralContactEstimates.graphRawBare G v :=
  Erdos151.GeneralContactEstimates.graphHistoric_raw pure

/-- Pure-root clipped contact bound bridge at a root above the
safe-cap-derived high-degree threshold. -/
theorem graph_historic_clip_bridge {N : ℕ} {G : SimpleGraph (Fin N)} {v : Fin N}
    (pure : Erdos151.GeneralContactEstimates.graphPureRoot G v)
    (high : Erdos151.GeneralContactEstimates.highDegreeThreshold N ≤
      Erdos151.GeneralContactEstimates.graphBareDegree G v) :
    (∑ x ∈ Erdos151.GeneralContactEstimates.graphCoverOutsiders G v,
      (Erdos151.GeneralContactEstimates.graphContactLambda2 G v x : ℤ)) +
      Erdos151.GeneralContactEstimates.graphClipSlack G v ≤
      Erdos151.GeneralContactEstimates.graphPrivateContact G v :=
  Erdos151.GeneralContactEstimates.graphHistoric_clip_slack pure high

/-- Construction bridge from ambient graph contact data to `ContactFloorFuelIncidence`. -/
theorem graph_contact_construction_bridge {N : ℕ} (G : SimpleGraph (Fin N))
    (hn : 67 ≤ N) (h4 : G.CliqueFree 4)
    (data : Erdos151.GeneralContactEstimates.GraphContactConstruction G) :
    (Erdos151.GeneralContactEstimates.contactCoeffX N : ℤ) *
        (∑ v : Fin N,
          Erdos151.GeneralContactEstimates.graphPureExcess G data.active v) +
      (Erdos151.GeneralContactEstimates.contactCoeffD N : ℤ) *
        (∑ v : Fin N,
          Erdos151.GeneralContactEstimates.graphContactDebtAt G data.active v) ≤
      (Erdos151.GeneralContactEstimates.contactRhs N : ℤ) :=
  Erdos151.GeneralContactEstimates.contact_inequality_of_construction G hn h4 data

/-- Exact order-67 construction bridge when `H 67 = 14`. -/
theorem graph_contact_construction_bridge_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4)
    (data : Erdos151.GeneralContactEstimates.GraphContactConstruction G) :
    26 * (∑ v : Fin 67,
        Erdos151.GeneralContactEstimates.graphPureExcess G data.active v) +
      17 * (∑ v : Fin 67,
        Erdos151.GeneralContactEstimates.graphContactDebtAt G data.active v) ≤ 2856 :=
  Erdos151.GeneralContactEstimates.contact_inequality_of_construction_at_67 hH G h4 data

/-- Safe-set cap residual bridge: a safe-set cap bounds every graph degree. -/
theorem graph_safe_cap_degree_bridge {N : ℕ} (G : SimpleGraph (Fin N))
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.GraphSafeSetCapResidual G)
    (v : Fin N) :
    Erdos151.GeneralContactEstimates.graphDegree G v ≤
      Erdos151.GeneralContactEstimates.degreeCap N :=
  cap.degree_le h4 v

/-- Tight-root output residual bridge: saturated roots have full repair
columns and clean supports. -/
theorem graph_tight_root_bridge {N : ℕ} (G : SimpleGraph (Fin N))
    (data : Erdos151.GeneralContactEstimates.GraphTightRootResidual G)
    {v : Fin N}
    (hdeg : Erdos151.GeneralContactEstimates.graphDegree G v =
      Erdos151.GeneralContactEstimates.degreeCap N) :
    Erdos151.GeneralContactEstimates.graphFullColumns G v ∧
      Erdos151.GeneralContactEstimates.graphCleanSupports G v :=
  data.tightRoots (v := v) hdeg

/-- Local price-row residual bridge. -/
theorem graph_local_price_residual_bridge {N : ℕ} (G : SimpleGraph (Fin N))
    {active : Fin N → Prop} {charge : Fin N → Fin N → ℤ}
    (data : Erdos151.GeneralContactEstimates.GraphLocalPriceResidual G active charge)
    (x : Fin N) :
    (Erdos151.GeneralContactEstimates.contactCoeffX N : ℤ) *
        Erdos151.GeneralContactEstimates.graphPureExcess G active x +
      (Erdos151.GeneralContactEstimates.contactCoeffD N : ℤ) *
        Erdos151.GeneralContactEstimates.graphContactDebtAt G active x ≤
      (Erdos151.GeneralContactEstimates.graphContactFloorSum G x +
        Erdos151.GeneralContactEstimates.graphContactFuelSum G x) +
      ∑ y : Fin N,
        if Erdos151.GeneralContactEstimates.graphBare G x y then charge x y else 0 :=
  data.local_price x

/-- Pair-charge antisymmetry residual bridge. -/
theorem graph_charge_antisym_bridge {N : ℕ} (G : SimpleGraph (Fin N))
    {charge : Fin N → Fin N → ℤ}
    (data : Erdos151.GeneralContactEstimates.GraphChargeAntisymResidual G charge) :
    (∑ x : Fin N, ∑ y : Fin N,
      if Erdos151.GeneralContactEstimates.graphBare G x y then charge x y else 0) ≤ 0 :=
  data.bare_sum_nonpos

/-- Aggregate price-budget residual bridge. -/
theorem graph_aggregate_budget_bridge {N : ℕ} (G : SimpleGraph (Fin N))
    (data : Erdos151.GeneralContactEstimates.GraphAggregateBudgetResidual G) :
    (∑ x : Fin N,
      (Erdos151.GeneralContactEstimates.graphContactFloorSum G x +
        Erdos151.GeneralContactEstimates.graphContactFuelSum G x)) ≤
      (Erdos151.GeneralContactEstimates.contactRhs N : ℤ) :=
  data.total_budget

/-- Construction bridge from the separated residual package. -/
theorem graph_contact_residuals_bridge {N : ℕ} (G : SimpleGraph (Fin N))
    (hn : 67 ≤ N) (h4 : G.CliqueFree 4)
    (data : Erdos151.GeneralContactEstimates.GraphContactResiduals G) :
    (Erdos151.GeneralContactEstimates.contactCoeffX N : ℤ) *
        (∑ v : Fin N,
          Erdos151.GeneralContactEstimates.graphPureExcess G data.active v) +
      (Erdos151.GeneralContactEstimates.contactCoeffD N : ℤ) *
        (∑ v : Fin N,
          Erdos151.GeneralContactEstimates.graphContactDebtAt G data.active v) ≤
      (Erdos151.GeneralContactEstimates.contactRhs N : ℤ) :=
  Erdos151.GeneralContactEstimates.contact_inequality_of_residuals G hn h4 data

/-- Exact order-67 construction bridge from the separated residual package when
`H 67 = 14`. -/
theorem graph_contact_residuals_bridge_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4)
    (data : Erdos151.GeneralContactEstimates.GraphContactResiduals G) :
    26 * (∑ v : Fin 67,
        Erdos151.GeneralContactEstimates.graphPureExcess G data.active v) +
      17 * (∑ v : Fin 67,
        Erdos151.GeneralContactEstimates.graphContactDebtAt G data.active v) ≤ 2856 :=
  Erdos151.GeneralContactEstimates.contact_inequality_of_residuals_at_67 hH G h4 data

/-- Construction bridge from a safe-set cap and actual graph floor/fuel
incidence data. -/
theorem graph_contact_cap_incidence_bridge {N : ℕ} (G : SimpleGraph (Fin N))
    (hn : 67 ≤ N) (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.GraphSafeSetCapResidual G)
    (data : Erdos151.GeneralContactEstimates.ContactFloorFuelIncidence G) :
    (Erdos151.GeneralContactEstimates.contactCoeffX N : ℤ) *
        (∑ v : Fin N,
          Erdos151.GeneralContactEstimates.graphPureExcess G data.active v) +
      (Erdos151.GeneralContactEstimates.contactCoeffD N : ℤ) *
        (∑ v : Fin N,
          Erdos151.GeneralContactEstimates.graphContactDebtAt G data.active v) ≤
      (Erdos151.GeneralContactEstimates.contactRhs N : ℤ) :=
  Erdos151.GeneralContactEstimates.contact_inequality_of_cap_incidence G hn h4 cap data

/-- Exact order-67 construction bridge from a safe-set cap and actual graph
floor/fuel incidence data when `H 67 = 14`. -/
theorem graph_contact_cap_incidence_bridge_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.GraphSafeSetCapResidual G)
    (data : Erdos151.GeneralContactEstimates.ContactFloorFuelIncidence G) :
    26 * (∑ v : Fin 67,
        Erdos151.GeneralContactEstimates.graphPureExcess G data.active v) +
      17 * (∑ v : Fin 67,
        Erdos151.GeneralContactEstimates.graphContactDebtAt G data.active v) ≤ 2856 :=
  Erdos151.GeneralContactEstimates.contact_inequality_of_cap_incidence_at_67 hH G h4 cap data

end Erdos151.GeneralIntegration