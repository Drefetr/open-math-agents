import Order67ThirteenHighTwelveNoEightNineALeafAdjacentNineSixNeighborsIndependent

/-! An adjacent (9,6) pair cannot have an exterior-leaf neighbor at distance two. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_nine_a_leaf_adjacent_nine_six_no_two_step
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p x q r t : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hxH : x ∈ H) (hx7 : spokes G H x = 7)
    (hxA : ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hqH : q ∈ H) (hq9 : bareDegree G q = 9) (hq6 : spokes G H q = 6)
    (hrH : r ∈ H) (hr9 : bareDegree G r = 9) (hr6 : spokes G H r = 6)
    (hqr : Bare G q r) (htH : t ∈ H) (htr : t ≠ r)
    (hqt : Bare G q t) (hxt : G.Adj x t) : False := by
  have hInd := (rank_twelve_no_eight_nine_a_leaf_adjacent_nine_six_neighbors_independent c hH hAlpha hSpokes hA9
    hpH hp10 hxH hx7 hxA hqH hq9 hq6 hrH hr9 hr6 hqr).2
  let Q := (bareRow G q ∩ H).erase r
  let R := (bareRow G r ∩ H).erase q
  have htQ : t ∈ Q := mem_erase.mpr ⟨htr,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hqt⟩,htH⟩⟩
  have hxSet : x ∈ insert p (insert x (Q ∪ R)) := by simp
  have htSet : t ∈ insert p (insert x (Q ∪ R)) := by simp [htQ]
  have hxSet' : x ∈ (insert p (insert x (Q ∪ R)) : Set (Fin 67)) := by simpa using hxSet
  have htSet' : t ∈ (insert p (insert x (Q ∪ R)) : Set (Fin 67)) := by simpa using htSet
  change G.IsIndepSet (insert p (insert x (Q ∪ R))) at hInd
  exact (hInd hxSet' htSet' hxt.ne) hxt

#print axioms rank_twelve_no_eight_nine_a_leaf_adjacent_nine_six_no_two_step
end Erdos151.Order67
