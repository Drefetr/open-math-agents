import Order67TwelveHighElevenSupportScreenReplayA
import Order67TwelveHighElevenSupportScreenReplayB
import Order67TwelveHighElevenSupportScreenReplayC
import Order67TwelveHighElevenSupportScreenReplayD
import Order67TwelveHighElevenSupportScreenReplayE

/-! Kernel replay of the marked support obstruction for all graph completions. -/
namespace Erdos151.Order67.TwelveHighEleven.SupportScreen

theorem checkedCompletionChunks : ∀ r j, checkCompletionChunk r j = true := by
  intro r j
  fin_cases r
  · exact checkedCompletionShape0 j
  · exact checkedCompletionShape1 j
  · exact checkedCompletionShape2 j
  · exact checkedCompletionShape3 j
  · exact checkedCompletionShape4 j
  · exact checkedCompletionShape5 j
  · exact checkedCompletionShape6 j
  · exact checkedCompletionShape7 j
  · exact checkedCompletionShape8 j
  · exact checkedCompletionShape9 j
  · exact checkedCompletionShape10 j
  · exact checkedCompletionShape11 j

theorem all_completions_rejected {shape : Nat} (hShape : shape < canonicalRows.length)
    {edges : List TailEdge} (hEdges : edges.Sublist (tailOptions shape)) :
    rejects (packedRows shape edges) = true :=
  all_completions_rejected_of_checks checkedCompletionChunks hShape hEdges

#print axioms all_completions_rejected

end Erdos151.Order67.TwelveHighEleven.SupportScreen
