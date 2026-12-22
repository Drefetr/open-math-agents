import Order67G11FrontierPhysical
import Order67G11FrontierRegion1
import Order67G11FrontierRegion2
import Order67G11FrontierRegion3
import Order67G11FrontierRegion4
import Order67G11FrontierRegion5
import Order67G11FrontierRegion6
import Order67G11FrontierRegion7

/-! Exclude a counterexample with exactly twenty-six highs and at most
one vertex of bare degree at least eleven. Both counts are tested on
the original graph. -/
namespace Erdos151.Order67.G11.Frontier
open SimpleGraph Generalisation12.Luna
open scoped Classical

theorem coverage {x : Nat} (hx : x ≤ 1) :
    ∀ r ∈ requirements, Covered ⟨26,26,false⟩ x r := by
  intro r hr
  simp only [requirements,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,Region1.valid,Region1.negative x hx⟩
  · exact ⟨_,Region2.valid,Region2.negative x hx⟩
  · exact ⟨_,Region3.valid,Region3.negative x hx⟩
  · exact ⟨_,Region4.valid,Region4.negative x hx⟩
  · exact ⟨_,Region5.valid,Region5.negative x hx⟩
  · exact ⟨_,Region6.valid,Region6.negative x hx⟩

theorem colour_coverage {x : Nat} (hx : x ≤ 1) :
    ColourCovered ⟨26,26,false⟩ x :=
  ⟨_,Region7.valid,rfl,Region7.negative x hx⟩

theorem exclude26 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (he : (Band.heavySet G).card ≤ 1) : False := by
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  exact exclude_of_coverage G X h4 cap ⟨26,26,false⟩ hc (contact_one G h4 cap he _)
    (TwentyFive.ordinary_width G h4 cap) (colour_coverage he) (by decide)
    (by change 26 + _ ≤ 53; omega) (coverage he)

#print axioms coverage
#print axioms colour_coverage
#print axioms exclude26
end Erdos151.Order67.G11.Frontier
