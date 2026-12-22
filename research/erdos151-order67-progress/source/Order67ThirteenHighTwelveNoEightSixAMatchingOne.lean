import Order67ThirteenHighTwelveNoEightSixANoTriangle

/-! The six-A high graph has matching number at most one. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_six_a_matching_le_one
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b c d : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)).card = 6)
    (ha : a ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7))
    (hb : b ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7))
    (hc : c ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7))
    (hd : d ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7))
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hDisj : Disjoint ({a,b} : Finset (Fin 67)) {c,d}) : False := by
  let A := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)
  let B : Finset (Fin 67) := {a,b} ∪ {c,d}
  have hB4 : B.card = 4 := by
    change (({a,b} : Finset (Fin 67)) ∪ {c,d}).card = 4
    rw [card_union_of_disjoint hDisj]
    simp [hab.ne, hcd.ne]
  have hBsub : B ⊆ A := by
    intro x hx
    simp only [B, mem_union, mem_insert, mem_singleton] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl) <;> assumption
  have hDiff : (A \ B).card = 2 := by
    rw [card_sdiff_of_subset hBsub, hB4]
    change A.card = 6 at hA6
    omega
  obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (A \ B).card)
  have hzA := (mem_sdiff.mp hz).1
  have hzNot := (mem_sdiff.mp hz).2
  have hzFirst : z ∉ ({a,b} : Finset (Fin 67)) := fun hz => hzNot (mem_union_left _ hz)
  have hzSecond : z ∉ ({c,d} : Finset (Fin 67)) := fun hz => hzNot (mem_union_right _ hz)
  exact rank_twelve_no_eight_six_a_no_two_disjoint_edges ctx hH hAlpha hSpokes hA6
    ha hb hc hd hzA hab hcd hDisj hzFirst hzSecond

#print axioms rank_twelve_no_eight_six_a_matching_le_one
end Erdos151.Order67
