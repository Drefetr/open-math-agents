import Order67ThirteenHighTwelveNoEightNineAUniqueGradeTen

/-! At nine A, a grade-ten high excludes two low high-degree highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_no_two_low_high_degree
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p x y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hxH : x ∈ H) (hxOne : bareContacts G H x ≤ 1)
    (hyH : y ∈ H) (hyOne : bareContacts G H y ≤ 1) (hyx : y ≠ x) : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hA9' : A.card = 9 := hA9
  obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < A.card)
  have hvH := (mem_filter.mp hvA).1
  have hvType := (mem_filter.mp hvA).2
  have hNbr := rank_twelve_no_eight_nine_a_grade_ten_two_a_neighbors c hH hAlpha hSpokes hA9
    hpH hp10 hvH hvType.1 hvType.2
  change 2 ≤ (A.filter (Bare G p)).card at hNbr
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (A.filter (Bare G p)).card)
  have haA := (mem_filter.mp ha).1
  have haH := (mem_filter.mp haA).1
  have haType := (mem_filter.mp haA).2
  have hpa := (mem_filter.mp ha).2
  have hap : Bare G a p := ⟨hpa.1.symm, fun ⟨t, hat, hpt⟩ => hpa.2 ⟨t, hpt, hat⟩⟩
  have hGrade (z : Fin 67) (hzH : z ∈ H) (hzOne : bareContacts G H z ≤ 1) : bareDegree G z ≤ 8 := by
    have hc := (bare_row_cut (G := G) (H := H) z).1
    have he : bareContacts G H z = (bareRow G z ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext w; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    have hs := hSpokes z hzH
    omega
  have hx8 := hGrade x hxH hxOne
  have hy8 := hGrade y hyH hyOne
  have hxp : x ≠ p := by intro h; subst x; omega
  have hyp : y ≠ p := by intro h; subst y; omega
  have hxa : x ≠ a := by intro h; subst x; omega
  have hya : y ≠ a := by intro h; subst y; omega
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH haType.1 haType.2
  have hpJ : p ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hap⟩,hpH⟩)
  have hxJ := rank_twelve_no_eight_p_a_terminal_selects_low_high_degree c hH hAlpha hSpokes
    hpH hp10 haH haType.1 haType.2 hap hJ hLocal hJ11 hWidth hKeep hRet hxH hxa hxOne
  have hyJ := rank_twelve_no_eight_p_a_terminal_selects_low_high_degree c hH hAlpha hSpokes
    hpH hp10 haH haType.1 haType.2 hap hJ hLocal hJ11 hWidth hKeep hRet hyH hya hyOne
  have hOther : ∀ z ∈ (J ∩ H).erase p, bareDegree G z ≤ 9 := by
    intro z hz
    have hzH := (mem_inter.mp (mem_of_mem_erase hz)).2
    have hzp := (mem_erase.mp hz).1
    have hCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hzH
    by_contra hn
    have hz10 : bareDegree G z = 10 := by omega
    have he := rank_twelve_no_eight_nine_a_unique_grade_ten c hH hAlpha hSpokes hA9 hpH hp10 hzH hz10
    exact hzp he.symm
  exact rank_twelve_no_eight_a_terminal_ten_and_two_eights_impossible c hJ hLocal hJ11 hWidth hRet hTotal
    hpH hpJ hp10 hxH hxJ hx8 hxp hyH hyJ hy8 hyp hyx hOther

#print axioms rank_twelve_no_eight_nine_a_no_two_low_high_degree
end Erdos151.Order67
