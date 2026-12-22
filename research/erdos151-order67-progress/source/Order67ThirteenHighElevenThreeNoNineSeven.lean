import Order67ThirteenHighElevenThreeTenSix

/-! A seven-spoke high has bare degree at most eight in the four-isolate case. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)

open Classical in
theorem rank_eleven_three_eights_seven_spoke_grade_le_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 3) (huH : u ∈ H) (hu7 : spokes G H u = 7) :
    bareDegree G u ≤ 8 := by
  by_contra! h8
  have h11 := (bare_degree_le_independence_number G u).trans_eq hAlpha
  have hn11 := rank_eleven_three_eights_no_bare_degree_eleven c hH hAlpha hMany huH
  have hn10 : bareDegree G u ≠ 10 := fun h => by
    have := rank_eleven_three_eights_grade_ten_spokes_le_five c hH hAlpha hMany huH h
    omega
  have hu9 : bareDegree G u = 9 := by omega
  let U := isolates G H
  let A := ManyHigh.bareRow G u
  let C := (lows H).filter (Bare G u)
  have huU : u ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hIso := rank_eleven_three_eights_high_isolation c hH hAlpha hMany
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hAU : A ∩ U = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
    hIso x (mem_inter.mp hx).2 u huH (mem_filter.mp (mem_inter.mp hx).1).2.1.symm)
  have hAH : (A ∩ H).card = 2 := by
    have h := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hCA : C ⊆ A := fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  have hC7 : C.card = 7 := hu7
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hA
  obtain ⟨hn,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hMax := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hAH] at hWidth
  have hK : (J ∩ U).card ≤ 2 * m := by
    have hSub : J ∩ U ⊆ J \ A := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      refine mem_sdiff.mpr ⟨hxJ,?_⟩
      intro hxA
      have hh : x ∈ A ∩ U := mem_inter.mpr ⟨hxA,hxU⟩
      rw [hAU] at hh
      exact notMem_empty _ hh
    exact (card_le_card hSub).trans hGain
  have hRet : 7 ≤ bareContacts G (J \ H) u + m := by
    have hLostC := (card_le_card (sdiff_subset_sdiff_left J hCA)).trans hLost
    have hh := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨⟨hxL,hxu⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_filter.mp
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxL).2⟩,hxu⟩
    have h := card_le_card hSub
    change (C ∩ J).card ≤ bareContacts G (J \ H) u at h
    omega
  have hTot : 9 ≤ bareContacts G J u + m := by
    have hh := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have h := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J u at h
    omega
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨huH,huJ⟩)
  rw [show U.card = 3 from hMany,if_neg huU] at hMark
  have hTen (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 := by
    have hUp := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hNot := rank_eleven_three_eights_no_bare_degree_eleven c hH hAlpha hMany hx
    omega
  obtain ⟨hRaw,hD,hPV⟩ := rank_eleven_isolated_raw_ten_discount (J := J) c hIso hTen
    (fun x hx hb => rank_eleven_three_eights_grade_ten_spokes_le_five c hH hAlpha hMany hx hb)
  have hK3 := card_le_card (inter_subset_right : J ∩ U ⊆ U)
  rw [show U.card = 3 from hMany] at hK3
  let p := ((J ∩ H).filter (fun x => bareDegree G x = 10)).card
  let k := (J ∩ U).card
  change (∑ x ∈ J, bareDegree G x) + k ≤ 5 * J.card + 4 * (J ∩ H).card + p at hRaw
  change 2 * p ≤ sevenDeficit G H J at hD
  change p + k ≤ (J ∩ H).card at hPV
  change k ≤ 3 at hK3
  change k ≤ 2 * m at hK
  change effective G J + bareContacts G (J \ H) u + sevenDeficit G H J + 6 ≤
    5 * J.card + 26 + 3 * k at hMark
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hB := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hB
  have hCases : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 := by omega
  rcases hCases with h9 | h10 | h11'
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11'
    have hK' : k = 2 ∨ k = 3 := by omega
    rcases hK' with h | h <;> omega

#print axioms rank_eleven_three_eights_seven_spoke_grade_le_eight
end Erdos151.Order67
