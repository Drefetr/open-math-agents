import Order67ThirteenHighTwelveNoEightSixAIsolatesCap

/-! The six-A high graph cannot consist of a single edge. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_six_a_single_edge_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6)
    (ha : a ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hb : b ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hab : G.Adj a b)
    (hOnly : ∀ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7),
      ∀ y ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), G.Adj x y →
        (x = a ∧ y = b) ∨ (x = b ∧ y = a)) : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hPairSub : ({a,b} : Finset (Fin 67)) ⊆ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hPair2 : ({a,b} : Finset (Fin 67)).card = 2 := by simp [hab.ne]
  have hFour : (A \ {a,b}).card = 4 := by
    rw [card_sdiff_of_subset hPairSub, hPair2]
    change A.card = 6 at hA6
    omega
  have hSub : A \ {a,b} ⊆ sixAIsolates G H := by
    intro x hx
    have hxA := (mem_sdiff.mp hx).1
    have hxNot := (mem_sdiff.mp hx).2
    apply mem_filter.mpr
    refine ⟨hxA, ?_⟩
    intro y hy hxy
    rcases hOnly x hxA y hy hxy with h | h
    . exact hxNot (by simp [h.1])
    . exact hxNot (by simp [h.1])
  have hc := card_le_card hSub
  have hCap := rank_twelve_no_eight_six_a_edge_isolates_le_three c hH hAlpha hSpokes hA6 ha hb hab
  omega

#print axioms rank_twelve_no_eight_six_a_single_edge_impossible
end Erdos151.Order67
