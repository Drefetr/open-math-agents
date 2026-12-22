import Order67ThirteenHighTwelveNoEightElevenASelectedLowGradeForcesP

/-! An A terminal selecting P selects only V among other non-A highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_no_eight_eleven_a_p_terminal_selected_external_v
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p q v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA11 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 11)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hpJ : p ∈ J)
    (hqH : q ∈ H) (hqp : q ≠ p) (hqJ : q ∈ J)
    (hqNotA : q ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hRet : 5 ≤ bareContacts G (J \ H) v)
    (hTotal : 7 ≤ bareContacts G J v) : bareDegree G q = 8 ∧ spokes G H q = 7 := by
  let T := J ∩ H
  have hpT : p ∈ T := mem_inter.mpr ⟨hpJ, hpH⟩
  have hqT : q ∈ T := mem_inter.mpr ⟨hqJ, hqH⟩
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hJ hJ11 hRet
  have hPair := sum_le_sum_of_subset_of_nonneg (s := ({p,q} : Finset (Fin 67))) (t := T)
    (f := fun z => 7 - spokes G H z)
    (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    (by intros; omega)
  simp [Ne.symm hqp, hp5] at hPair
  have hq7 : spokes G H q = 7 := by
    have hc := hSpokes q hqH
    change (∑ z ∈ T, (7 - spokes G H z)) ≤ 2 at hDelta
    omega
  have hqNot10 : bareDegree G q ≠ 10 := by
    intro he
    have heq := rank_twelve_no_eight_eleven_a_unique_grade_ten c hH hAlpha hSpokes hA11 hpH hp10 hqH he hvH hv9 hv7
    exact hqp heq.symm
  have hqCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hqH
  have hOther : ∀ x ∈ (T.erase p).erase q, bareDegree G x ≤ 9 := by
    intro x hx
    have hxT := mem_of_mem_erase (mem_of_mem_erase hx)
    have hxH := (mem_inter.mp hxT).2
    have hxp := (mem_erase.mp (mem_of_mem_erase hx)).1
    have hc := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hxH
    by_contra hn
    have hx10 : bareDegree G x = 10 := by omega
    have he := rank_twelve_no_eight_eleven_a_unique_grade_ten c hH hAlpha hSpokes hA11 hpH hp10 hxH hx10 hvH hv9 hv7
    exact hxp he.symm
  have hqErase : q ∈ T.erase p := mem_erase.mpr ⟨hqp, hqT⟩
  have hRest4 : ((T.erase p).erase q).card = 4 := by
    rw [card_erase_of_mem hqErase, card_erase_of_mem hpT]
    change T.card = 6 at hWidth
    omega
  have hOtherSum := sum_le_sum hOther
  rw [sum_const, smul_eq_mul, hRest4] at hOtherSum
  have hSplitP := sum_erase_add T (fun x => bareDegree G x) hpT
  have hSplitQ := sum_erase_add (T.erase p) (fun x => bareDegree G x) hqErase
  have hLow := sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  change T.card = 6 at hWidth
  have hqLower : 8 ≤ bareDegree G q := by omega
  have hqNot9 : bareDegree G q ≠ 9 := fun he => hqNotA (mem_filter.mpr ⟨hqH, he, hq7⟩)
  exact ⟨by omega, hq7⟩

#print axioms rank_twelve_no_eight_eleven_a_p_terminal_selected_external_v
end Erdos151.Order67
