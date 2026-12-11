import Order67ThirteenHighTwelveNoEightSixAMatchingOne

/-! Two A edges sharing a vertex force every A edge to meet that vertex. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_six_a_two_edges_common_center
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b d x y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6)
    (ha : a ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hb : b ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hd : d ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hx : x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hy : y ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hab : G.Adj a b) (hbd : G.Adj b d) (had : a ≠ d) (hxy : G.Adj x y) : x = b ∨ y = b := by
  by_contra hn
  have hxb : x ≠ b := fun he => hn (Or.inl he)
  have hyb : y ≠ b := fun he => hn (Or.inr he)
  have hMeetA : x = a ∨ y = a := by
    by_contra hm
    have hxa : x ≠ a := fun he => hm (Or.inl he)
    have hya : y ≠ a := fun he => hm (Or.inr he)
    have hDisj : Disjoint ({a,b} : Finset (Fin 67)) {x,y} := by
      apply Finset.disjoint_left.mpr
      intro z hz1 hz2
      simp only [mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with he | he <;> subst z <;> contradiction
    exact rank_twelve_no_eight_six_a_matching_le_one ctx hH hAlpha hSpokes hA6 ha hb hx hy hab hxy hDisj
  have hMeetD : x = d ∨ y = d := by
    by_contra hm
    have hxd : x ≠ d := fun he => hm (Or.inl he)
    have hyd : y ≠ d := fun he => hm (Or.inr he)
    have hDisj : Disjoint ({b,d} : Finset (Fin 67)) {x,y} := by
      apply Finset.disjoint_left.mpr
      intro z hz1 hz2
      simp only [mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with he | he <;> subst z <;> contradiction
    exact rank_twelve_no_eight_six_a_matching_le_one ctx hH hAlpha hSpokes hA6 hb hd hx hy hbd hxy hDisj
  rcases hMeetA with hxa | hya
  . rcases hMeetD with hxd | hyd
    . exact had (hxa.symm.trans hxd)
    . subst x; subst y
      exact rank_twelve_no_eight_six_a_no_triangle ctx hH hAlpha hSpokes hA6 ha hb hd hab hxy hbd
  . rcases hMeetD with hxd | hyd
    . subst x; subst y
      exact rank_twelve_no_eight_six_a_no_triangle ctx hH hAlpha hSpokes hA6 ha hb hd hab hxy.symm hbd
    . exact had (hya.symm.trans hyd)

#print axioms rank_twelve_no_eight_six_a_two_edges_common_center
end Erdos151.Order67
