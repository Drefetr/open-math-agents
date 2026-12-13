import Order67ThirteenHighTenRank23TwoSevenCardTerra

/-! An exterior high with one exceptional neighbour cannot have degree three. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem grade_nine_three_outside_sevens_impossible {G : SimpleGraph (Fin 67)}
    {H A : Finset (Fin 67)} {z w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (hz : z∈H) (gz : bareDegree G z=9)
    (dz : bareContacts G H z=3) (hA : A⊆H)
    (gA : ∀ a∈A,bareDegree G a=7) (dA : ∀ a∈A,2≤bareContacts G H a)
    (hOut : ∀ v∈H, Bare G z v → v=w ∨ v∈A) : False := by
  have incl : H.filter (Bare G z) ⊆ insert w (A.filter (Bare G z)) := by
    intro v hv
    obtain ⟨vh,hb⟩ := mem_filter.mp hv
    rcases hOut v vh hb with rfl|hA
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hA,hb⟩)
  have h := card_le_card incl
  have hIns := card_insert_le w (A.filter (Bare G z))
  have hOne := grade_nine_two_sevens_contact_le_one ctx hH ha cut hz gz dz hA gA dA
  change (H.filter (Bare G z)).card=3 at dz
  change (A.filter (Bare G z)).card≤1 at hOne
  omega

#print axioms grade_nine_three_outside_sevens_impossible
end Erdos151.Order67.RankTenJoint
