import Order67ThirteenHighTwelveTwoMarkOutsideNineSeven

namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

/-- If the only selected highs outside x and Y lie among one mark and two
other vertices, width six supplies three selected highs in x union Y. -/
theorem two_mark_outside_three_selected_count
    (f : LocalEndpoint.Endpoint G H I) {x : Fin 67} {Y Z : Finset (Fin 67)}
    (hfWidth : f.width = 6) (hfMark : f.markCount = 1) (hZ : Z.card = 2)
    (hCover : f.J ∩ H ⊆ ({x} ∪ Y) ∪ f.marks ∪ Z) :
    3 ≤ (f.J ∩ ({x} ∪ Y)).card := by
  have hSub : f.J ∩ H ⊆ (f.J ∩ ({x} ∪ Y)) ∪ (f.J ∩ f.marks) ∪ Z := by
    intro z hz
    have hzF := (mem_inter.mp hz).1
    rcases mem_union.mp (hCover hz) with hz | hz
    · rcases mem_union.mp hz with hz | hz
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hzF,hz⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hzF,hz⟩))
    · exact mem_union_right _ hz
  have hCard := card_le_card hSub
  change f.width ≤ _ at hCard
  have hUnion1 := card_union_le (f.J ∩ ({x} ∪ Y)) (f.J ∩ f.marks)
  have hUnion2 := card_union_le ((f.J ∩ ({x} ∪ Y)) ∪ (f.J ∩ f.marks)) Z
  change (f.J ∩ f.marks).card = 1 at hfMark
  omega

#print axioms two_mark_outside_three_selected_count
end Erdos151.Order67.AfterIsolation
