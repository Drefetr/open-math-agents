import Order67ThirteenHighTwelveNoEightPAAdjacentNineSixFourNeighborsIndependent
import Order67ThirteenHighTwelveNoEightNineASevenExteriorLeafMate

/-! The exterior leaf joins the independent neighbor set of an adjacent (9,6) pair. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_nine_a_leaf_adjacent_nine_six_neighbors_independent
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p x q r : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hxH : x ∈ H) (hx7 : spokes G H x = 7)
    (hxA : ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hqH : q ∈ H) (hq9 : bareDegree G q = 9) (hq6 : spokes G H q = 6)
    (hrH : r ∈ H) (hr9 : bareDegree G r = 9) (hr6 : spokes G H r = 6)
    (hqr : Bare G q r) :
    let Q := (bareRow G q ∩ H).erase r
    let R := (bareRow G r ∩ H).erase q
    (Q ∪ R).card = 4 ∧ G.IsIndepSet (insert p (insert x (Q ∪ R))) := by
  dsimp only
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let N := A.filter (Bare G p)
  let Q := (bareRow G q ∩ H).erase r
  let R := (bareRow G r ∩ H).erase q
  have hA9' : A.card = 9 := hA9
  obtain ⟨v,hvA⟩ := card_pos.mp (by omega : 0 < A.card)
  have hvH := (mem_filter.mp hvA).1
  have hvType := (mem_filter.mp hvA).2
  have hNbr := rank_twelve_no_eight_nine_a_grade_ten_two_a_neighbors c hH hAlpha hSpokes hA9
    hpH hp10 hvH hvType.1 hvType.2
  change 2 ≤ N.card at hNbr
  obtain ⟨a,haN⟩ := card_pos.mp (by omega : 0 < N.card)
  have haA := (mem_filter.mp haN).1
  have haH := (mem_filter.mp haA).1
  have haType := (mem_filter.mp haA).2
  have hpa := (mem_filter.mp haN).2
  have hap : Bare G a p := ⟨hpa.1.symm, fun ⟨t,hat,hpt⟩ => hpa.2 ⟨t,hpt,hat⟩⟩
  have hLeaf := rank_twelve_no_eight_nine_a_seven_exterior_leaf_mate c hH hAlpha hSpokes hA9
    hpH hp10 hxH hx7 hxA
  have hxOne : bareContacts G H x ≤ 1 := by omega
  have hxa : x ≠ a := by intro he; subst x; omega
  have hFour := (rank_twelve_no_eight_p_a_adjacent_nine_six_four_neighbors_independent c hH hAlpha hSpokes
    hpH hp10 haH haType.1 haType.2 hap hqH hq9 hq6 hrH hr9 hr6 hqr).1
  change (Q ∪ R).card = 4 at hFour
  obtain ⟨J,hJ,hLocal,hJ11,hWidth,hKeep,hRet,hTotal,hpJ,hqJ,hrJ,hQJ,hRJ⟩ :=
    rank_twelve_no_eight_p_a_adjacent_nine_six_common_terminal c hH hAlpha hSpokes
      hpH hp10 haH haType.1 haType.2 hap hqH hq9 hq6 hrH hr9 hr6 hqr
  have hxJ := rank_twelve_no_eight_p_a_terminal_selects_low_high_degree c hH hAlpha hSpokes
    hpH hp10 haH haType.1 haType.2 hap hJ hLocal hJ11 hWidth hKeep hRet hxH hxa hxOne
  have hSub : insert p (insert x (Q ∪ R)) ⊆ J := by
    apply insert_subset hpJ
    apply insert_subset hxJ
    exact union_subset hQJ hRJ
  refine ⟨hFour, ?_⟩
  intro u hu w hw huw
  have huF : u ∈ insert p (insert x (Q ∪ R)) := by simpa [Q,R, and_comm, and_left_comm, and_assoc] using hu
  have hwF : w ∈ insert p (insert x (Q ∪ R)) := by simpa [Q,R, and_comm, and_left_comm, and_assoc] using hw
  exact hJ (hSub huF) (hSub hwF) huw

#print axioms rank_twelve_no_eight_nine_a_leaf_adjacent_nine_six_neighbors_independent
end Erdos151.Order67
