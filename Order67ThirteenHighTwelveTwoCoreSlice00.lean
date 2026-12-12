import Order67ThirteenHighTwelveTwoCoreTraceData
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem verified_0_0_0 : ∀ c : Fin 12, twoCodeCheck 0 0 0 c.val = true := by
  decide +kernel

private theorem verified_0_0_1 : ∀ c : Fin 12, twoCodeCheck 0 0 1 c.val = true := by
  decide +kernel

private theorem verified_0_0_2 : ∀ c : Fin 12, twoCodeCheck 0 0 2 c.val = true := by
  decide +kernel

private theorem verified_0_0_3 : ∀ c : Fin 12, twoCodeCheck 0 0 3 c.val = true := by
  decide +kernel

private theorem verified_0_0_4 : ∀ c : Fin 12, twoCodeCheck 0 0 4 c.val = true := by
  decide +kernel

private theorem verified_0_0_5 : ∀ c : Fin 12, twoCodeCheck 0 0 5 c.val = true := by
  decide +kernel

private theorem verified_0_0_6 : ∀ c : Fin 12, twoCodeCheck 0 0 6 c.val = true := by
  decide +kernel

private theorem verified_0_0_7 : ∀ c : Fin 12, twoCodeCheck 0 0 7 c.val = true := by
  decide +kernel

private theorem verified_0_0_8 : ∀ c : Fin 12, twoCodeCheck 0 0 8 c.val = true := by
  decide +kernel

private theorem verified_0_0_9 : ∀ c : Fin 12, twoCodeCheck 0 0 9 c.val = true := by
  decide +kernel

private theorem verified_0_0_10 : ∀ c : Fin 12, twoCodeCheck 0 0 10 c.val = true := by
  decide +kernel

private theorem verified_0_0_11 : ∀ c : Fin 12, twoCodeCheck 0 0 11 c.val = true := by
  decide +kernel

theorem two_core_slice_0_0 (b c : Fin 12) : twoCodeCheck 0 0 b.val c.val = true := by
  obtain ⟨b,hb⟩ := b
  change twoCodeCheck 0 0 b c.val = true
  interval_cases b
  · exact verified_0_0_0 c
  · exact verified_0_0_1 c
  · exact verified_0_0_2 c
  · exact verified_0_0_3 c
  · exact verified_0_0_4 c
  · exact verified_0_0_5 c
  · exact verified_0_0_6 c
  · exact verified_0_0_7 c
  · exact verified_0_0_8 c
  · exact verified_0_0_9 c
  · exact verified_0_0_10 c
  · exact verified_0_0_11 c

#print axioms two_core_slice_0_0
end Erdos151.Order67.RankTwelveSupport
