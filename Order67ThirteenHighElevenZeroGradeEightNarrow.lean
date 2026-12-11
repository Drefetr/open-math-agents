import Order67ThirteenHighElevenZeroGradeEleven

/-! Narrow rank-eleven enlargements fail when all high bare degrees are at most eight. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (effective)

open Classical in
theorem rank_eleven_grade_eight_narrow_terminal_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    (hJ : G.IsIndepSet J) (hLoc : OrdinaryLocal G J)
    (hSize : 9 ≤ J.card) (hWidth : (J ∩ H).card + 15 ≤ 2 * J.card)
    (hRet : 16 ≤ bareContacts G J u + J.card) : False := by
  have hUp := hJ.card_le_indepNum.trans_eq hAlpha
  have huJ : u ∉ J := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < bareContacts G J u by omega)
    have hux := (mem_filter.mp hx).2.1
    exact fun h => hJ h (mem_filter.mp hx).1 hux.ne hux
  have hHi := sum_le_sum (s := J ∩ H) (g := fun _ => 8) (fun x hx => hGrade x (mem_inter.mp hx).2)
  have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLo hHi
  have hCard := card_sdiff_add_card_inter J H
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  rcases (show J.card = 9 ∨ J.card = 10 ∨ J.card = 11 by omega) with h9 | h10 | h11
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
    omega

open Classical in
theorem rank_eleven_grade_eight_narrow_start_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    (hI : G.IsIndepSet I) (hSize : 9 ≤ I.card)
    (hWidth : (I ∩ H).card + 15 ≤ 2 * I.card)
    (hRet : 16 ≤ bareContacts G I u + I.card) : False := by
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hSizeJ,hLost,_⟩ := enlargement_chain_bounds hChain
  have hWidthJ := enlargement_chain_high_count (H := H) hChain
  let R := I.filter (Bare G u)
  have hR : R ⊆ I := filter_subset _ _
  have hLoss := (card_le_card (sdiff_subset_sdiff_left J hR)).trans hLost
  have hSub : R ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hKeep := card_le_card hSub
  change (R ∩ J).card ≤ bareContacts G J u at hKeep
  change 16 ≤ R.card + I.card at hRet
  have hParts := card_sdiff_add_card_inter R J
  exact rank_eleven_grade_eight_narrow_terminal_impossible (u := u) c hAlpha hGrade hJ hLoc
    (by omega) (by omega) (by omega)

#print axioms rank_eleven_grade_eight_narrow_start_impossible
end Erdos151.Order67

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (effective)

open Classical in
theorem rank_eleven_grade_eight_no_nine_with_two_highs
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hI2 : (I ∩ H).card ≤ 2) : False := by
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hI
  have hSize := (enlargement_chain_bounds hChain).1
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hUp := hJ.card_le_indepNum.trans_eq hAlpha
  have hHi := sum_le_sum (s := J ∩ H) (g := fun _ => 8) (fun x hx => hGrade x (mem_inter.mp hx).2)
  have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLo hHi
  have hCard := card_sdiff_add_card_inter J H
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  rcases (show J.card = 9 ∨ J.card = 10 ∨ J.card = 11 by omega) with h9 | h10 | h11
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
    omega

#print axioms rank_eleven_grade_eight_no_nine_with_two_highs
end Erdos151.Order67
