import Order67ThirteenHighTenMAtMostTwoNoSelected

/-! The all-grade-nine no-selected row pays two shortage units per omitted mark. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (markedShortage spokeDeficit)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_mle2_no_selected_all_nine_implies_m_le_one
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hNoSelected : ∀ x ∈ K ∩ H, spokes G H x ≠ 7)
    (hAllNine : ∀ x ∈ K ∩ H, bareDegree G x = 9) :
    (H.filter (fun x => spokes G H x = 7)).card ≤ 1 := by
  let T := K ∩ H
  let M := H.filter (fun x => spokes G H x = 7)
  have hMsubset : M ⊆ (H \ K).erase v := by
    intro z hz
    have hzH := (mem_filter.mp hz).1
    have hz7 := (mem_filter.mp hz).2
    have hzK : z ∉ K := by
      intro hzK
      exact hNoSelected z (mem_inter.mpr ⟨hzK, hzH⟩) hz7
    have hzv : z ≠ v := by
      intro heq
      subst z
      omega
    exact mem_erase.mpr ⟨hzv, mem_sdiff.mpr ⟨hzH, hzK⟩⟩
  have hZero : ∀ z ∈ M, bareContacts G T z = 0 := by
    intro z hz
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have hpos' : 0 < (T.filter (Bare G z)).card := by simpa [bareContacts, T] using hpos
    obtain ⟨x, hx⟩ := card_pos.mp hpos'
    have hxT : x ∈ T := (mem_filter.mp hx).1
    have hzx : Bare G z x := (mem_filter.mp hx).2
    have hzH := (mem_filter.mp hz).1
    have hz7 := (mem_filter.mp hz).2
    have hxH := (mem_inter.mp hxT).2
    have hzb := thirteen_ten_seven_spoke_grade_le_eight hG hNo14 hAlpha hLow hB hzH hz7
    have hx9 := hAllNine x hxT
    have hsplit := bare_grade_spoke_split (G := G) (H := H) z
    by_cases hz8 : bareDegree G z = 8
    · exact thirteen_ten_grade_eight_mate_impossible
        hG hNo14 hAlpha hLow hB hH hzH hxH hz7 hz8 hzx hx9
    · have hz7b : bareDegree G z = 7 := by omega
      have hzContacts : bareContacts G H z = 0 := by
        have hs := bare_grade_spoke_split (G := G) (H := H) z
        omega
      have hTsub : T.filter (Bare G z) ⊆ H.filter (Bare G z) := by
        intro y hy
        exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hy).1).2, (mem_filter.mp hy).2⟩
      have hcard : (T.filter (Bare G z)).card ≤ (H.filter (Bare G z)).card := card_le_card hTsub
      have hHzero : (H.filter (Bare G z)).card = 0 := by
        simpa [bareContacts] using hzContacts
      have hzero : (T.filter (Bare G z)).card = 0 := by omega
      exact (Nat.ne_of_gt hpos') hzero
  have hEach : ∀ z ∈ M, 2 ≤ 2 - bareContacts G T z := by
    intro z hz
    rw [hZero z hz]
  have hSumLower : 2 * M.card ≤ ∑ z ∈ M, (2 - bareContacts G T z) := by
    have hs := Finset.sum_le_sum (s := M) hEach
    simpa [Finset.sum_const, smul_eq_mul, Nat.mul_comm] using hs
  have hSumLe : (∑ z ∈ M, (2 - bareContacts G T z)) ≤ markedShortage G H K v := by
    unfold markedShortage
    exact Finset.sum_le_sum_of_subset_of_nonneg hMsubset (fun _ _ _ => Nat.zero_le _)
  have hShort : 2 * M.card ≤ markedShortage G H K v := le_trans hSumLower hSumLe
  have hCap := thirteen_ten_six_spoke_deficit_cap hG hNo14 hAlpha hLow hH hK hK10 hv hWidth hKeep
  have hSpokeEq := thirteen_ten_spokeDeficit_eq_delta7 hSpokes (K := K)
  rw [hSpokeEq, hWidth] at hCap
  have hDelta := thirteen_ten_no_seven_spoke_delta7_ge_five hH hK hK10 hWidth hNoSelected hSpokes
  have hBudget : (∑ x ∈ K ∩ H, (7 - spokes G H x)) + markedShortage G H K v ≤ 8 := by omega
  have hMle : 2 * M.card ≤ 3 := by omega
  have hMcard : M.card ≤ 1 := by omega
  simpa [M] using hMcard

#print axioms thirteen_ten_mle2_no_selected_all_nine_implies_m_le_one

end

end Erdos151.Order67.ElevenHighThirteen
