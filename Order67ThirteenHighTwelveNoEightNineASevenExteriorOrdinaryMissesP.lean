import Order67ThirteenHighTwelveNoEightNineAExteriorLeafPATerminal

/-! The grade-ten high and the seven-spoke exterior leaf ordinarily miss. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_nine_a_seven_exterior_ordinary_misses_p
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hxH : x ∈ H) (hx7 : spokes G H x = 7)
    (hxA : ¬ (bareDegree G x = 9 ∧ spokes G H x = 7)) : ¬ G.Adj p x := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let N := A.filter (Bare G p)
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
  obtain ⟨J,hJ,hLocal,hJ11,hWidth,hKeep,hRet,hTotal,hpJ,hxJ,hExact⟩ :=
    rank_twelve_no_eight_nine_a_exterior_leaf_p_a_terminal c hH hAlpha hSpokes hA9
      hpH hp10 haH haType.1 haType.2 hap hxH hx7 hxA
  have hpCap := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hpH hp10
  have hpx : p ≠ x := by intro he; subst x; omega
  exact hJ hpJ hxJ hpx

#print axioms rank_twelve_no_eight_nine_a_seven_exterior_ordinary_misses_p
end Erdos151.Order67
