import Order67G11TwentyFiveColourPhysical
import Order67G11TwentyFiveColourCoverage

/-! Exclude a good colouring at twenty-five highs by choosing a verified
certificate at the size of the smaller comparison and the actual number
of vertices with at least eleven bare neighbours. -/
namespace Erdos151.Order67.G11.TwentyFive
open Finset SimpleGraph RootedColoring G12 Generalisation12.Luna
open scoped Classical

theorem marked_noncolourable (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13) (spare : Spare G)
    (hc : Erdos151.Order67.highCount G = 25) :
    ¬ ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c := by
  intro good
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  obtain ⟨E,fit⟩ := Colour.comparison G X h4 cap good
  have small : (Band.heavySet G).card ≤ 25 := by
    refine le_trans (b := (highSet G).card) (card_le_card ?_) hc.le
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,le_trans (by decide : 6 ≤ 11) (mem_filter.mp hv).2⟩
  obtain ⟨T,ok,bad⟩ := Colour.coverage (s := Pair.limit 67 E .square) small fit.lower
    (by rintro rfl; decide +kernel) (by rintro rfl; decide +kernel)
  have lo := Colour.lower (K:=standard) G X T h4 cap hc (contact_lower G h4 cap spare hc) ok good fit
  have hi := Colour.upper (K:=standard) G X T h4 cap hc (contact_lower G h4 cap spare hc) ok
    (ordinary_width G h4 cap)
  unfold Colour.population at bad
  omega

#print axioms marked_noncolourable
end Erdos151.Order67.G11.TwentyFive
