import Order67G11CoreEightData
import Order67G11CoreEightTotal
import Order67G11CoreDiamond

/-! Every critical core has degree excess at least eight and at least
88 edges. For maximum degree at most 40 the same argument also gives
48 times the degree sum at least 398 times the active order. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Excess Eight
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)}

theorem Eight.cover8 : Coverage 8 := ⟨plan8,codes8,checked8,total8,rows8⟩

theorem Eight.cover9 : Coverage 9 := ⟨plan9,codes9,checked9,total9,rows9⟩

theorem Critical.excess_density (core : Critical G Q)
    (mx : ∀ v ∈ active Q, Q.degree v ≤ 40) :
    398 * (active Q).card ≤ 48 * (2 * Q.edgeFinset.card) := by
  have clean : Six.NoDiamond Q := fun {_ _ _ _} => core.no_all_light_diamond
  have := rank_bound cover8 cover9 core clean mx
  omega

end Erdos151.Order67.G11Core
