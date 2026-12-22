import Order67ThirteenHighTwelveNoEightNoPATwoLeaves

/-! In an A terminal, a selected grade-eight high forces the unique P to be selected. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_no_eight_no_p_a_edges_a_terminal_selected_eight_forces_p
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hNo : ∀ t ∈ H, bareDegree G t = 10 →
      ∀ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ Bare G t x)
    (hzH : z ∈ H) (hz8 : bareDegree G z = 8) (hzJ : z ∈ J)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hRet : 5 ≤ bareContacts G (J \ H) v)
    (hTotal : 7 ≤ bareContacts G J v) : p ∈ J := by
  by_contra hpJ
  let T := J ∩ H
  have hzT : z ∈ T := mem_inter.mpr ⟨hzJ, hzH⟩
  have hOther : ∀ x ∈ T.erase z, bareDegree G x ≤ 9 := by
    intro x hx
    have hxT := mem_of_mem_erase hx
    have hxH := (mem_inter.mp hxT).2
    have hxp : x ≠ p := fun he => hpJ (he ▸ (mem_inter.mp hxT).1)
    have hc := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hxH
    by_contra hn
    have hx10 : bareDegree G x = 10 := by omega
    have he := rank_twelve_no_eight_no_p_a_edges_unique_grade_ten c hH hAlpha hSpokes hpH hp10 hxH hx10 hvH hv9 hv7 hNo
    exact hxp he.symm
  have hHigh := sum_le_sum hOther
  rw [sum_const, smul_eq_mul] at hHigh
  have hErase : (T.erase z).card = 5 := by rw [card_erase_of_mem hzT, hWidth]
  have hSplit := sum_erase_add T (fun x => bareDegree G x) hzT
  have hHighCap : (∑ x ∈ T, bareDegree G x) ≤ 53 := by omega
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
  omega

#print axioms rank_twelve_no_eight_no_p_a_edges_a_terminal_selected_eight_forces_p
end Erdos151.Order67
