import Order67ThirteenHighTwelveTwoCoreTraceData
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem verified_0_2_0 : ∀ c : Fin 12, twoCodeCheck 0 2 0 c.val = true := by
  decide +kernel

private theorem verified_0_2_1 : ∀ c : Fin 12, twoCodeCheck 0 2 1 c.val = true := by
  decide +kernel

private theorem verified_0_2_2 : ∀ c : Fin 12, twoCodeCheck 0 2 2 c.val = true := by
  decide +kernel

private theorem verified_0_2_3 : ∀ c : Fin 12, twoCodeCheck 0 2 3 c.val = true := by
  decide +kernel

private theorem verified_0_2_4 : ∀ c : Fin 12, twoCodeCheck 0 2 4 c.val = true := by
  decide +kernel

private theorem verified_0_2_5 : ∀ c : Fin 12, twoCodeCheck 0 2 5 c.val = true := by
  decide +kernel

private theorem verified_0_2_6 : ∀ c : Fin 12, twoCodeCheck 0 2 6 c.val = true := by
  decide +kernel

private theorem verified_0_2_7 : ∀ c : Fin 12, twoCodeCheck 0 2 7 c.val = true := by
  decide +kernel

private theorem verified_0_2_8 : ∀ c : Fin 12, twoCodeCheck 0 2 8 c.val = true := by
  decide +kernel

private theorem verified_0_2_9 : ∀ c : Fin 12, twoCodeCheck 0 2 9 c.val = true := by
  decide +kernel

private theorem verified_0_2_10 : ∀ c : Fin 12, twoCodeCheck 0 2 10 c.val = true := by
  decide +kernel

private theorem verified_0_2_11 : ∀ c : Fin 12, twoCodeCheck 0 2 11 c.val = true := by
  decide +kernel

theorem two_core_slice_0_2 (b c : Fin 12) : twoCodeCheck 0 2 b.val c.val = true := by
  obtain ⟨b,hb⟩ := b
  change twoCodeCheck 0 2 b c.val = true
  interval_cases b
  · exact verified_0_2_0 c
  · exact verified_0_2_1 c
  · exact verified_0_2_2 c
  · exact verified_0_2_3 c
  · exact verified_0_2_4 c
  · exact verified_0_2_5 c
  · exact verified_0_2_6 c
  · exact verified_0_2_7 c
  · exact verified_0_2_8 c
  · exact verified_0_2_9 c
  · exact verified_0_2_10 c
  · exact verified_0_2_11 c

#print axioms two_core_slice_0_2
end Erdos151.Order67.RankTwelveSupport
