import GeneralN
import GeneralRecurrence
import GeneralAllowance
import GeneralContactEstimates
import GeneralIntegration
import Order67Reduction
import Mathlib

/-! # Specialization of the general theorem to n = 67

This module records how the n-parametric general layer specializes to the
order-67 proof.  It does not discharge the open obligations `Local`,
`Lower`, or `Local28`; it only exhibits the instantiation and the
reduction of the general constants to their order-67 values. -/

namespace Erdos151.GeneralSpecialization67

open SimpleGraph

/-- The refined safe-cap-derived high-count threshold specializes to `33`
when `H 67 = 14`, the lower end of the excluded high range `33, …, 39`. -/
theorem h_at_67 (hH : Erdos151.H 67 = 14) : Erdos151.General.h 67 = 33 := by
  unfold Erdos151.General.h Erdos151.GeneralContactEstimates.highCountThreshold
    Erdos151.GeneralContactEstimates.safeSetCap
  omega

/-- The safe-set cap and high-degree threshold specialize to `13` and `6`
when `H 67 = 14`, matching the order-67 proof. -/
theorem high_degree_threshold_at_67 (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralContactEstimates.safeSetCap 67 = 13 ∧
      Erdos151.GeneralContactEstimates.highDegreeThreshold 67 = 6 := by
  unfold Erdos151.GeneralContactEstimates.safeSetCap
    Erdos151.GeneralContactEstimates.highDegreeThreshold
  omega

/-- The recurrence base order specializes to the order-67 small base `13`
when `H 67 = 14`. -/
theorem recurrence_baseOrder_at_67 (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralRecurrence.baseOrder 67 = 13 := by
  unfold Erdos151.GeneralRecurrence.baseOrder
    Erdos151.GeneralContactEstimates.safeSetCap
  omega

/-- The recurrence high-count threshold specializes to `33` when
`H 67 = 14`. -/
theorem recurrence_highCountThreshold_at_67 (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralRecurrence.highCountThreshold 67 = 33 := by
  unfold Erdos151.GeneralRecurrence.highCountThreshold
    Erdos151.GeneralContactEstimates.highCountThreshold
    Erdos151.GeneralContactEstimates.safeSetCap
  omega

/-- The allowance constants specialize to the order-67 values when
`H 67 = 14`. -/
theorem allowance_constants_at_67 (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralAllowance.activeBase 67 = 27 ∧
      Erdos151.GeneralAllowance.denominatorOffset 67 = 28 ∧
      Erdos151.GeneralAllowance.slackIncrement 67 = 13 ∧
      Erdos151.GeneralAllowance.baseAllowance 67 = 5 ∧
      Erdos151.GeneralAllowance.maxDeletionDepth 67 = 10 ∧
      Erdos151.GeneralAllowance.maxDebt 67 = 215 ∧
      Erdos151.GeneralAllowance.massConstant 67 = 1336 ∧
      Erdos151.GeneralAllowance.payPerDeletion 67 = 36 ∧
      Erdos151.GeneralAllowance.widthScale 67 = 16 ∧
      Erdos151.GeneralAllowance.cutoffHigh 67 = 107 ∧
      Erdos151.GeneralAllowance.cutoffLow 67 = 57 ∧
      Erdos151.GeneralAllowance.deletionDepthBase 67 = 18 := by
  exact Erdos151.GeneralAllowance.allowance_constants_at_67 hH

/-- The active order is `27`. -/
theorem active_order_at_67 (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralAllowance.activeBase 67 = 27 :=
  (Erdos151.GeneralAllowance.allowance_constants_at_67 hH).1

/-- The slack increment is `13`. -/
theorem slack_increment_at_67 (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralAllowance.slackIncrement 67 = 13 :=
  (Erdos151.GeneralAllowance.allowance_constants_at_67 hH).2.2.1

/-- The base active order is `27`. -/
theorem base_active_order_at_67 (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralAllowance.activeBase 67 = 27 :=
  (Erdos151.GeneralAllowance.allowance_constants_at_67 hH).1

/-- The high debt cutoff is `107`. -/
theorem cutoff_high_at_67 (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralAllowance.cutoffHigh 67 = 107 :=
  (Erdos151.GeneralAllowance.allowance_constants_at_67 hH).2.2.2.2.2.2.2.2.2.1

/-- The low debt cutoff is `57`. -/
theorem cutoff_low_at_67 (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralAllowance.cutoffLow 67 = 57 :=
  (Erdos151.GeneralAllowance.allowance_constants_at_67 hH).2.2.2.2.2.2.2.2.2.2.1

/-- The contact coefficients are `26`, `17`, and `2856` when `H 67 = 14`. -/
theorem contact_coefficients_at_67 (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralContactEstimates.contactCoeffX 67 = 26 ∧
      Erdos151.GeneralContactEstimates.contactCoeffD 67 = 17 ∧
      Erdos151.GeneralContactEstimates.contactRhs 67 = 2856 := by
  have h := Erdos151.GeneralContactEstimates.constants_at_67 hH
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- The width base is `1206` when `H 67 = 14`. -/
theorem width_base_at_67 (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralContactEstimates.widthBase 67 = 1206 :=
  (Erdos151.GeneralContactEstimates.constants_at_67 hH).1

/-- Exact order-67 values of the reduced endpoint and dispatch bounds. -/
theorem core_bounds_at_67 (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralContactEstimates.highCountThreshold 67 - 8 = 25 ∧
      Erdos151.GeneralContactEstimates.highCountThreshold 67 + 6 = 39 ∧
      (Erdos151.GeneralLower.defaultParams 67).orderFloor + 1 = 28 ∧
      Erdos151.GeneralContactEstimates.individualWitnessFloor 67 = 28 ∧
      Erdos151.GeneralLocal28.lateFloorOrder 67 = 28 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Erdos151.GeneralContactEstimates.highCountThreshold
      Erdos151.GeneralContactEstimates.safeSetCap
    omega
  · unfold Erdos151.GeneralContactEstimates.highCountThreshold
      Erdos151.GeneralContactEstimates.safeSetCap
    omega
  · rfl
  · exact Erdos151.GeneralContactEstimates.individualWitnessFloor_at_67 hH
  · exact Erdos151.GeneralLocal28.lateFloorOrder_at_67 hH

/-- Instantiation of the conditional general theorem at `n = 67`. -/
theorem general67
    (inputs : Erdos151.General.Inputs 67)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 := by
  exact Erdos151.General.general 67 inputs G h4

/-- The derived order-67 obstruction exclusion from the structured inputs. -/
theorem noObstruction67 (inputs : Erdos151.General.Inputs 67) :
    Erdos151.General.NoObstruction 67 :=
  Erdos151.General.Inputs.noObstruction inputs

/-- The general `of_upper` proof path at `n = 67` has the same conclusion as
`Master.master67`. -/
theorem general_of_upper_67
    (inputs : Erdos151.General.Inputs 67)
    (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 := by
  exact Erdos151.GeneralIntegration.general_of_upper 67 inputs
    (le_refl (Erdos151.H 67)) G h4

end Erdos151.GeneralSpecialization67
