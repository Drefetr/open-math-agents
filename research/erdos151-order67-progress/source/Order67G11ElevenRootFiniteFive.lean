import Order67G11ElevenRootFiniteFiveSound
import Order67G11ElevenRootFiniteFiveData

/-! All five-vertex links, including the case with no mandatory edge
tickets, contradict the private contact and incidence inequalities. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven

theorem tested5 (c : Nat) (hc : c ∈ SmallAtlas.catalog 5) : Test5 c := by
  rw [← Five.covered,List.mem_append,List.mem_singleton] at hc
  rcases hc with h|rfl
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact Five.cert_sound p (List.all_eq_true.mp Five.verified _ hp)
  refine Five.free_sound _ Five.cycle_free (by decide +kernel) ?_
  intro i
  change Five.inspectCycle i = true
  fin_cases i
  · exact Five.cycle0
  · exact Five.cycle1
  · exact Five.cycle2
  · exact Five.cycle3
  · exact Five.cycle4

#print axioms tested5
end Erdos151.Order67.G11.PureAnchor.Eleven
