import Order67TwelveHighElevenSupportScreenReplayDirect
import Mathlib.Tactic.FinCases

/-! Kernel replay of selected completion shapes of the marked support obstruction. -/
namespace Erdos151.Order67.TwelveHighEleven.SupportScreen

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedCompletionShape4 : ∀ j, checkCompletionChunk 4 j = true := by
  intro j
  rw [← checkCompletionChunkDirect_eq]
  fin_cases j <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedCompletionShape8 : ∀ j, checkCompletionChunk 8 j = true := by
  intro j
  rw [← checkCompletionChunkDirect_eq]
  fin_cases j <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedCompletionShape9 : ∀ j, checkCompletionChunk 9 j = true := by
  intro j
  rw [← checkCompletionChunkDirect_eq]
  fin_cases j <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedCompletionShape10 : ∀ j, checkCompletionChunk 10 j = true := by
  intro j
  rw [← checkCompletionChunkDirect_eq]
  fin_cases j <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkedCompletionShape11 : ∀ j, checkCompletionChunk 11 j = true := by
  intro j
  rw [← checkCompletionChunkDirect_eq]
  fin_cases j <;> decide +kernel

end Erdos151.Order67.TwelveHighEleven.SupportScreen
