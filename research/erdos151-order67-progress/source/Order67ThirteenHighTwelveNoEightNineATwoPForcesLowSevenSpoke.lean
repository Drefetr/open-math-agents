import Order67ThirteenHighTwelveNoEightNineATwoPNoTwoDeficient

/-! Two P at nine A force an exterior seven-spoke high of grade at most eight. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_p_forces_low_seven_spoke
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hqp : q ≠ p) (hqr : q ≠ r)
    (hqA : q ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hsH : s ∈ H) (hsp : s ≠ p) (hsr : s ≠ r) (hsq : s ≠ q)
    (hsA : s ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) :
    ∃ x ∈ ({q,s} : Finset (Fin 67)),
      spokes G H x = 7 ∧ bareDegree G x ≤ 8 ∧ bareContacts G H x ≤ 1 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hA9' : A.card = 9 := hA9
  obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < A.card)
  have hvH := (mem_filter.mp hvA).1
  have hvType := (mem_filter.mp hvA).2
  have hqCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hqH
  have hsCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hsH
  have hq9 : bareDegree G q ≤ 9 := by
    by_contra hn
    have hq10 : bareDegree G q = 10 := by omega
    exact rank_twelve_no_eight_nine_a_no_three_grade_tens c hH hAlpha hSpokes hA9
      hpH hp10 hrH hr10 hqH hq10 hpr hqp.symm hqr.symm hvH hvType.1 hvType.2
  have hs9 : bareDegree G s ≤ 9 := by
    by_contra hn
    have hs10 : bareDegree G s = 10 := by omega
    exact rank_twelve_no_eight_nine_a_no_three_grade_tens c hH hAlpha hSpokes hA9
      hpH hp10 hrH hr10 hsH hs10 hpr hsp.symm hsr.symm hvH hvType.1 hvType.2
  have hOne : spokes G H q = 7 ∨ spokes G H s = 7 := by
    by_contra hn
    have hq6 : spokes G H q ≤ 6 := by have := hSpokes q hqH; omega
    have hs6 : spokes G H s ≤ 6 := by have := hSpokes s hsH; omega
    exact rank_twelve_no_eight_nine_a_two_p_no_two_deficient c hH hAlpha hSpokes hA9
      hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hsq.symm
  have hProfile (x : Fin 67) (hxH : x ∈ H) (hx9 : bareDegree G x ≤ 9)
      (hxA : x ∉ A) (hx7 : spokes G H x = 7) :
      bareDegree G x ≤ 8 ∧ bareContacts G H x ≤ 1 := by
    have hxNot9 : bareDegree G x ≠ 9 := by
      intro he; exact hxA (mem_filter.mpr ⟨hxH,he,hx7⟩)
    have hc := (bare_row_cut (G := G) (H := H) x).1
    have he : bareContacts G H x = (bareRow G x ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext y; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    omega
  rcases hOne with hq7 | hs7
  . obtain ⟨h8, h1⟩ := hProfile q hqH hq9 hqA hq7
    exact ⟨q, by simp, hq7, h8, h1⟩
  . obtain ⟨h8, h1⟩ := hProfile s hsH hs9 hsA hs7
    exact ⟨s, by simp, hs7, h8, h1⟩

#print axioms rank_twelve_no_eight_nine_a_two_p_forces_low_seven_spoke
end Erdos151.Order67
