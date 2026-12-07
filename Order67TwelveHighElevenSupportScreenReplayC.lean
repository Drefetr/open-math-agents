import Order67TwelveHighElevenSupportScreenReplayDirect
import Mathlib.Tactic.FinCases

/-! Kernel replay of selected completion shapes of the marked support obstruction. -/
namespace Erdos151.Order67.TwelveHighEleven.SupportScreen

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedCompletionShape0 : ∀ j, checkCompletionChunk 0 j = true := by
  intro j
  rw [← checkCompletionChunkDirect_eq]
  fin_cases j <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedCompletionShape3 : ∀ j, checkCompletionChunk 3 j = true := by
  intro j
  rw [← checkCompletionChunkDirect_eq]
  fin_cases j <;> decide +kernel

end Erdos151.Order67.TwelveHighEleven.SupportScreen
