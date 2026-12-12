import Order67ThirteenHighTwelveTwoCoreTraceData
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem verified_0_1_0 : ∀ c : Fin 12, twoCodeCheck 0 1 0 c.val = true := by
  decide +kernel

private theorem verified_0_1_1 : ∀ c : Fin 12, twoCodeCheck 0 1 1 c.val = true := by
  decide +kernel

private theorem verified_0_1_2 : ∀ c : Fin 12, twoCodeCheck 0 1 2 c.val = true := by
  decide +kernel

private theorem verified_0_1_3 : ∀ c : Fin 12, twoCodeCheck 0 1 3 c.val = true := by
  decide +kernel

private theorem verified_0_1_4 : ∀ c : Fin 12, twoCodeCheck 0 1 4 c.val = true := by
  decide +kernel

private theorem verified_0_1_5 : ∀ c : Fin 12, twoCodeCheck 0 1 5 c.val = true := by
  decide +kernel

private theorem verified_0_1_6 : ∀ c : Fin 12, twoCodeCheck 0 1 6 c.val = true := by
  decide +kernel

private theorem verified_0_1_7 : ∀ c : Fin 12, twoCodeCheck 0 1 7 c.val = true := by
  decide +kernel

private theorem verified_0_1_8 : ∀ c : Fin 12, twoCodeCheck 0 1 8 c.val = true := by
  decide +kernel

private theorem verified_0_1_9 : ∀ c : Fin 12, twoCodeCheck 0 1 9 c.val = true := by
  decide +kernel

private theorem verified_0_1_10 : ∀ c : Fin 12, twoCodeCheck 0 1 10 c.val = true := by
  decide +kernel

private theorem verified_0_1_11 : ∀ c : Fin 12, twoCodeCheck 0 1 11 c.val = true := by
  decide +kernel

theorem two_core_slice_0_1 (b c : Fin 12) : twoCodeCheck 0 1 b.val c.val = true := by
  obtain ⟨b,hb⟩ := b
  change twoCodeCheck 0 1 b c.val = true
  interval_cases b
  · exact verified_0_1_0 c
  · exact verified_0_1_1 c
  · exact verified_0_1_2 c
  · exact verified_0_1_3 c
  · exact verified_0_1_4 c
  · exact verified_0_1_5 c
  · exact verified_0_1_6 c
  · exact verified_0_1_7 c
  · exact verified_0_1_8 c
  · exact verified_0_1_9 c
  · exact verified_0_1_10 c
  · exact verified_0_1_11 c

#print axioms two_core_slice_0_1
end Erdos151.Order67.RankTwelveSupport
