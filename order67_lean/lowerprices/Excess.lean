import order67_lean.lowerprices.Application
import order67_lean.lowerprices.P26_excess

namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41 Lower33

variable {G : Host} {k : V → Nat}

theorem excess26_scaled (h4 : K4Free G) (cap : Cap G) (H : highCount G = 26)
    (L : Links G k) (h : Inputs L) : scale * (full G - 103) ≤ -983938586 := by
  rw [← P26_excess.result]
  exact full_bound h4 cap H L h P26_excess.columns P26_excess.privOK
    ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The full price has no cut or deletion assumption. -/
theorem excess26 (h4 : K4Free G) (cap : Cap G) (H : highCount G = 26)
    (L : Links G k) (h : Inputs L) :
    full G ≤ 93 ∧ exc (J G) ≤ 92 ∧ full G < 103 := by
  have cert := excess26_scaled h4 cap H L h
  unfold scale at cert
  have := crossing_identity h4
  have := internal_even G
  have := crossing_nonneg G
  omega

theorem original26 (h4 : K4Free G) (cap : Cap G) (H : highCount G = 26)
    (contacts : ∀ k (L : Links G k), (∀ x, Retains G x (k x)) →
      (∀ x, ∃ I, count I = k x ∧ Saturated (L.F x) ((marked G).adj x) I) → Contacts L) :
    full G ≤ 93 ∧ exc (J G) ≤ 92 ∧ full G < 103 := by
  obtain ⟨k,L,ret,sat⟩ := completedLinks h4
  exact excess26 h4 cap H L ((contacts k L ret sat).inputs h4 cap ret)

end Erdos151.Order67.LowerPrices
