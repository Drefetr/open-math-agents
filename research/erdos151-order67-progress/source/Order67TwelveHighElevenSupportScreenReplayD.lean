import Order67TwelveHighElevenSupportScreenReplayDirect
import Mathlib.Tactic.FinCases

/-! Kernel replay of selected completion shapes of the marked support obstruction. -/
namespace Erdos151.Order67.TwelveHighEleven.SupportScreen

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedCompletionShape2 : ∀ j, checkCompletionChunk 2 j = true := by
  intro j
  rw [← checkCompletionChunkDirect_eq]
  fin_cases j <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedCompletionShape6 : ∀ j, checkCompletionChunk 6 j = true := by
  intro j
  rw [← checkCompletionChunkDirect_eq]
  fin_cases j <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedCompletionShape7 : ∀ j, checkCompletionChunk 7 j = true := by
  intro j
  rw [← checkCompletionChunkDirect_eq]
  fin_cases j <;> decide +kernel

end Erdos151.Order67.TwelveHighEleven.SupportScreen
