import Order67G11ElevenRootFiniteSound
import Order67G11ElevenRootFinite6

/-! At budget eight, every covered six-vertex case has an unmatched odd
set and a full private group spending less than seven contacts. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven

theorem eleven_cases {c : Nat} (hc : c ∈ ZeroAtlas.catalog 6) : Test c := by
  rw [← Size6.covered] at hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
  exact entry_sound p (List.all_eq_true.mp Size6.verified _ hp)

#print axioms eleven_cases
end Erdos151.Order67.G11.PureAnchor.Eleven
