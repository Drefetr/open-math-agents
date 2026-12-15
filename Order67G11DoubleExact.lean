import Order67G11DoubleActual
import Order67G11DoubleAssembly
import Order67G11DoubleRegion1
import Order67G11DoubleRegion2
import Order67G11DoubleRegion3
import Order67G11DoubleRegion4
import Order67G11DoubleRegion5
import Order67G11DoubleRegion6

/-! Use the actual high and heavy counts in both parts of the calculation. -/
namespace Erdos151.Order67.G11.Double
open SimpleGraph Generalisation12.Luna
open scoped Classical

theorem coverage {x : Nat} (hx : x ≤ 2) :
    ∀ r ∈ requirements, Covered 26 x r := by
  intro r hr
  simp only [requirements,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,Region1.valid,Region1.negative x hx⟩
  · exact ⟨_,Region2.valid,Region2.negative x hx⟩
  · exact ⟨_,Region3.valid,Region3.negative x hx⟩
  · exact ⟨_,Region4.valid,Region4.negative x hx⟩
  · exact ⟨_,Region5.valid,Region5.negative x hx⟩

theorem colour_coverage {x : Nat} (hx : x ≤ 2) : ColourCovered 26 x :=
  ⟨_,Region6.valid,rfl,Region6.negative x hx⟩

theorem exclude26 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (he : (Band.heavySet G).card ≤ 2) : False := by
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  exact exclude_of_coverage G X h4 cap hc (conditions G X h4 cap 26) (by decide)
    (by omega) (colour_coverage he) (coverage he)

#print axioms coverage
#print axioms colour_coverage
#print axioms exclude26
end Erdos151.Order67.G11.Double
