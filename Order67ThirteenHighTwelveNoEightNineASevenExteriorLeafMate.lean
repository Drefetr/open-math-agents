import Order67ThirteenHighTwelveNoEightNineALowHighDegreeLeaf

/-! The unique seven-spoke exterior is an (8,7) leaf away from P. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_seven_exterior_leaf_mate
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hxH : x ∈ H) (hx7 : spokes G H x = 7)
    (hxA : ¬ (bareDegree G x = 9 ∧ spokes G H x = 7)) :
    bareDegree G x = 8 ∧ bareContacts G H x = 1 ∧ ¬ Bare G p x ∧
      ∃ m ∈ H, m ≠ p ∧ Bare G x m ∧ 2 ≤ bareContacts G H m := by
  have hxCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hxH
  have hxNot10 : bareDegree G x ≠ 10 := by
    intro hx10
    have he := rank_twelve_no_eight_nine_a_unique_grade_ten c hH hAlpha hSpokes hA9 hpH hp10 hxH hx10
    subst x
    have hp5 := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hpH hp10
    omega
  have hx8 : bareDegree G x ≤ 8 := by omega
  have hxCut := (bare_row_cut (G := G) (H := H) x).1
  have hxContacts : bareContacts G H x = (bareRow G x ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext w; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
  have hxOne : bareContacts G H x ≤ 1 := by omega
  have hLeaf := rank_twelve_no_eight_nine_a_low_high_degree_is_leaf c hH hAlpha hSpokes hA9 hpH hp10 hxH hxOne
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let N := A.filter (Bare G p)
  have hA9' : A.card = 9 := hA9
  obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < A.card)
  have hvH := (mem_filter.mp hvA).1
  have hvType := (mem_filter.mp hvA).2
  have hNbr := rank_twelve_no_eight_nine_a_grade_ten_two_a_neighbors c hH hAlpha hSpokes hA9
    hpH hp10 hvH hvType.1 hvType.2
  change 2 ≤ N.card at hNbr
  obtain ⟨a, haN⟩ := card_pos.mp (by omega : 0 < N.card)
  have haA := (mem_filter.mp haN).1
  have haH := (mem_filter.mp haA).1
  have haType := (mem_filter.mp haA).2
  have hpa := (mem_filter.mp haN).2
  have hap : Bare G a p := ⟨hpa.1.symm, fun ⟨t, hat, hpt⟩ => hpa.2 ⟨t, hpt, hat⟩⟩
  have hxa : x ≠ a := by intro he; subst x; omega
  have hpx := rank_twelve_no_eight_low_high_degree_misses_p_with_a_neighbor c hH hAlpha hSpokes
    hpH hp10 haH haType.1 haType.2 hap hxH hxa hxOne
  have hPos : 0 < (H.filter (Bare G x)).card := by change 0 < bareContacts G H x; omega
  obtain ⟨m, hmF⟩ := card_pos.mp hPos
  have hmH := (mem_filter.mp hmF).1
  have hxm := (mem_filter.mp hmF).2
  have hmp : m ≠ p := by intro he; subst m; exact hpx ⟨hxm.1.symm, fun ⟨t, hpt, hxt⟩ => hxm.2 ⟨t, hxt, hpt⟩⟩
  have hmx : m ≠ x := hxm.1.ne.symm
  have hmTwo : 2 ≤ bareContacts G H m := by
    by_contra hn
    have hmOne : bareContacts G H m ≤ 1 := by omega
    exact rank_twelve_no_eight_nine_a_no_two_low_high_degree c hH hAlpha hSpokes hA9 hpH hp10
      hxH hxOne hmH hmOne hmx
  exact ⟨hLeaf.1,hLeaf.2.2,hpx,m,hmH,hmp,hxm,hmTwo⟩

#print axioms rank_twelve_no_eight_nine_a_seven_exterior_leaf_mate
end Erdos151.Order67
