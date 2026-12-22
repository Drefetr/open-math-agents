import Order67ThirteenHighElevenFourNoNineSeven

/-! Every grade-ten high has at most four spokes in the isolated four-hub case. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)

open Classical in
theorem rank_eleven_four_eights_grade_ten_spokes_le_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 4) (huH : u ∈ H) (hu10 : bareDegree G u = 10) :
    spokes G H u ≤ 4 := by
  by_contra! h5
  have hc5 := rank_eleven_four_eights_grade_ten_spokes_le_five c hH hAlpha hMany huH hu10
  have hu5 : spokes G H u = 5 := by omega
  let U := isolates G H
  let A := ManyHigh.bareRow G u
  let C := (lows H).filter (Bare G u)
  have huU : u ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hIso := rank_eleven_four_eights_high_isolation c hH hAlpha hMany
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have hAU : A ∩ U = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
    hIso x (mem_inter.mp hx).2 u huH (mem_filter.mp (mem_inter.mp hx).1).2.1.symm)
  have hCA : C ⊆ A := fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  have hC5 : C.card = 5 := hu5
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hA
  obtain ⟨hn,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hMax := hJ.card_le_indepNum.trans_eq hAlpha
  have hk : (J ∩ U).card ≤ 2 * m := by
    have hSub : J ∩ U ⊆ J \ A := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      refine mem_sdiff.mpr ⟨hxJ,?_⟩
      intro hxA
      have hh : x ∈ A ∩ U := mem_inter.mpr ⟨hxA,hxU⟩
      rw [hAU] at hh
      exact notMem_empty _ hh
    exact (card_le_card hSub).trans hGain
  have hRet : 5 ≤ bareContacts G (J \ H) u + m := by
    have hLostC := (card_le_card (sdiff_subset_sdiff_left J hCA)).trans hLost
    have hPart := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨⟨hxL,hxu⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_filter.mp
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxL).2⟩,hxu⟩
    have hh := card_le_card hSub
    change (C ∩ J).card ≤ bareContacts G (J \ H) u at hh
    omega
  have hTot : 10 ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hh := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J u at hh
    omega
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨huH,huJ⟩)
  change effective G J + bareContacts G (J \ H) u + sevenDeficit G H J + 2 * U.card ≤
    5 * J.card + 26 + 3 * (J ∩ U).card + (if u ∈ U then 2 else 0) at hMark
  rw [show U.card = 4 from hMany,if_neg huU] at hMark
  have hF (hn' : J.card = 10 ∨ J.card = 11) : 63 ≤ effective G J := by
    rcases hn' with h | h
    · exact effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h
    · exact (by decide : 63 ≤ 74).trans (effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h)
  have hSize : J.card = 10 ∨ J.card = 11 := by omega
  have hδ : sevenDeficit G H J ≤ 1 := by
    rcases hSize with h10 | h11
    · have h := hF (Or.inl h10)
      omega
    · have h : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
      omega
  have hGrade (x : Fin 67) (hx : x ∈ J ∩ H) : bareDegree G x ≤ 8 + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    have hd := single_le_sum (s := J ∩ H) (f := fun y => 7 - spokes G H y)
      (fun _ _ => Nat.zero_le _) hx
    change 7 - spokes G H x ≤ sevenDeficit G H J at hd
    have hb := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hn11 := rank_eleven_four_eights_no_bare_degree_eleven c hH hAlpha hMany hxH
    have hn10 : bareDegree G x ≠ 10 := fun he => by
      have := rank_eleven_four_eights_grade_ten_spokes_le_five c hH hAlpha hMany hxH he
      omega
    by_cases hx8 : spokes G H x = 8
    · have := rank_eleven_four_eights_grade_eight c hH hAlpha hMany (mem_filter.mpr ⟨hxH,hx8⟩)
      omega
    · by_cases hx7 : spokes G H x = 7
      · have := rank_eleven_four_eights_seven_spoke_grade_le_eight c hH hAlpha hMany hxH hx7
        omega
      · have := c.spokesCap x hxH
        omega
  have hUpper := sum_le_sum hGrade
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hUpper
  change (∑ x ∈ J ∩ H, bareDegree G x) ≤ (J ∩ H).card * 8 + sevenDeficit G H J at hUpper
  have hLow := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLow
  have hSplit := card_sdiff_add_card_inter J H
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  have hCards : bareContacts G (J \ H) u ≤ (J \ H).card := card_le_card (filter_subset _ _)
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  rcases hSize with h10 | h11
  · have h := hF (Or.inl h10)
    omega
  · have h : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
    omega

#print axioms rank_eleven_four_eights_grade_ten_spokes_le_four
end Erdos151.Order67
