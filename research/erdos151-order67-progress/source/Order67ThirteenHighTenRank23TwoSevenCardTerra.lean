import Order67ThirteenHighTenNineTwoSevens

/-! A grade-nine high has at most one thin grade-seven neighbour. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem grade_nine_two_sevens_contact_le_one {G : SimpleGraph (Fin 67)} {H A : Finset (Fin 67)}
    {z : Fin 67} (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (hz : z∈H) (gz : bareDegree G z=9)
    (dz : bareContacts G H z=3) (hA : A⊆H)
    (gA : ∀ a∈A,bareDegree G a=7) (dA : ∀ a∈A,2≤bareContacts G H a) :
    bareContacts G A z≤1 := by
  by_contra! h
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (show 2≤(A.filter (Bare G z)).card by exact h)
  obtain ⟨a,b,hab,hset⟩ := card_eq_two.mp hc
  have haT : a∈T := by rw [hset]; simp
  have hbT : b∈T := by rw [hset]; simp
  have haF := mem_filter.mp (hT haT)
  have hbF := mem_filter.mp (hT hbT)
  exact TenSlack.nine_two_sevens ctx hH ha cut hz gz dz (hA haF.1) (hA hbF.1)
    (gA a haF.1) (gA b hbF.1) haF.2 hbF.2 hab (dA a haF.1)

#print axioms grade_nine_two_sevens_contact_le_one
end Erdos151.Order67.RankTenJoint
