import Order67ThirteenHighTwelveNoEightNineAAllDeficientPExternal

/-! The low high-degree exterior at nine A is exactly an (8,7) leaf. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_low_high_degree_is_leaf
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hxH : x ∈ H) (hxOne : bareContacts G H x ≤ 1) :
    bareDegree G x = 8 ∧ spokes G H x = 7 ∧ bareContacts G H x = 1 := by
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
  have hxCap := hSpokes x hxH
  have hxCut := (bare_row_cut (G := G) (H := H) x).1
  have hxContacts : bareContacts G H x = (bareRow G x ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext w; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
  have hx8 : bareDegree G x ≤ 8 := by omega
  have hxp : x ≠ p := by intro h; subst x; omega
  have hxa : x ≠ a := by intro h; subst x; omega
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH haType.1 haType.2
  have hpJ : p ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hap⟩,hpH⟩)
  have hxJ := rank_twelve_no_eight_p_a_terminal_selects_low_high_degree c hH hAlpha hSpokes
    hpH hp10 haH haType.1 haType.2 hap hJ hLocal hJ11 hWidth hKeep hRet hxH hxa hxOne
  have hOther : ∀ z ∈ (J ∩ H).erase p, bareDegree G z ≤ 9 := by
    intro z hz
    have hzH := (mem_inter.mp (mem_of_mem_erase hz)).2
    have hzp := (mem_erase.mp hz).1
    have hCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hzH
    by_contra hn
    have hz10 : bareDegree G z = 10 := by omega
    have he := rank_twelve_no_eight_nine_a_unique_grade_ten c hH hAlpha hSpokes hA9 hpH hp10 hzH hz10
    exact hzp he.symm
  have hxAtLeast8 : 8 ≤ bareDegree G x := by
    by_contra hn
    have hx7 : bareDegree G x ≤ 7 := by omega
    exact rank_twelve_no_eight_a_terminal_ten_and_seven_impossible c hJ hLocal hJ11 hWidth hRet hTotal
      hpH hpJ hp10 hxH hxJ hx7 hxp hOther
  omega

#print axioms rank_twelve_no_eight_nine_a_low_high_degree_is_leaf
end Erdos151.Order67
