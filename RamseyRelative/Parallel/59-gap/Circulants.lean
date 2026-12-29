import CapCheck

/-! Two finite lower bounds for use in the merge. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)

def steps13 (x : Fin 13) : Bool := [1, 5, 8, 12].contains x.val

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem test13 : checkZero steps13 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem thirteen_good : Good (indices 13) 4 (circulant steps13) := by
  obtain ⟨h,t⟩ := circulant_shape (D := steps13)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨h, t, checked_cap test13⟩

theorem thirteen_exact :
    Independent (circulant steps13) (circulant steps13 0) ∧
      (indices 13).card (circulant steps13 0) = 4 := by
  obtain ⟨ind, eq⟩ := exact_row (D := steps13) ⟨thirteen_good.1, thirteen_good.2.1⟩
  exact ⟨ind, eq.trans (by decide +kernel)⟩

theorem thirteen_lower : 13 ≤ M 4 :=
  realized_iff.mp ⟨_, _, _, thirteen_good, card_indices 13⟩

def steps35 (x : Fin 35) : Bool := [8, 12, 14, 17, 18, 21, 23, 27].contains x.val

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem test35 : checkZero steps35 7 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem thirtyFive_good : Good (indices 35) 8 (circulant steps35) := by
  obtain ⟨h,t⟩ := circulant_shape (D := steps35)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨h, t, checked_cap test35⟩

theorem thirtyFive_exact :
    Independent (circulant steps35) (circulant steps35 0) ∧
      (indices 35).card (circulant steps35 0) = 8 := by
  obtain ⟨ind, eq⟩ := exact_row (D := steps35) ⟨thirtyFive_good.1, thirtyFive_good.2.1⟩
  exact ⟨ind, eq.trans (by decide +kernel)⟩

theorem thirtyFive_lower : 35 ≤ M 8 :=
  realized_iff.mp ⟨_, _, _, thirtyFive_good, card_indices 35⟩

end Erdos151.RamseyRelative.Gap
