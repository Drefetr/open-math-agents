import Order67ThirteenHighTenMAtMostTwoStart

/-! Exact selected-high profile in the small seven-spoke-count branch. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (spokeDeficit markedShortage)
open Erdos151.Order67.ManyHigh (spokeDeficit markedShortage)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_mle2_successor_selected_seven_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card ≤ 2)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hvb : bareDegree G v = 9)
    (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hSelected : ∃ x ∈ K ∩ H, spokes G H x = 7) :
    ∃ w ∈ K ∩ H, spokes G H w = 7 ∧ bareDegree G w = 8 ∧
      (∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9) ∧
      (∀ x ∈ K ∩ H, spokes G H x = 7 → x = w) ∧
      4 ≤ ∑ x ∈ (K ∩ H).erase w, (7 - spokes G H x) ∧
      ((H.filter (fun x => spokes G H x = 7)) \ K).card ≤ 1 ∧
      2 * ((H.filter (fun x => spokes G H x = 7)).card - 1) ≤ markedShortage G H K v ∧
      (∑ x ∈ (K ∩ H), (7 - spokes G H x)) +
        2 * ((H.filter (fun x => spokes G H x = 7)).card - 1) ≤ 8 := by
  have hSevenB : ∀ x ∈ K ∩ H, spokes G H x = 7 → bareDegree G x ≤ 8 := by
    intro x hx hx7
    exact thirteen_ten_seven_spoke_grade_le_eight hG hNo14 hAlpha hLow hB
      (mem_inter.mp hx).2 hx7
  obtain ⟨w, hw, hw7, hwb, hOther, hOnly⟩ :=
    thirteen_ten_six_spoke_sum44_selected_profile hWidth hB hSevenB hSum hSelected
  have hOtherSpokes : ∀ x ∈ (K ∩ H).erase w, spokes G H x ≤ 6 := by
    intro x hx
    have hxKH := mem_of_mem_erase hx
    have hxne := ne_of_mem_erase hx
    have hxb := hOther x hxKH hxne
    have hxNot7 : spokes G H x ≠ 7 := by
      intro hx7
      exact hxne (hOnly x hxKH hx7)
    have hxH := (mem_inter.mp hxKH).2
    have hxCap := hSpokes x hxH
    omega
  have hEach : ∀ x ∈ (K ∩ H).erase w, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxb := hOther x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
    have hxSp := hOtherSpokes x hx
    omega
  have hRest : 4 ≤ ∑ x ∈ (K ∩ H).erase w, (7 - spokes G H x) := by
    have hs := Finset.sum_le_sum (s := (K ∩ H).erase w) hEach
    have hcard : ((K ∩ H).erase w).card = 4 := by
      simp [card_erase_of_mem hw, hWidth]
    simpa [Finset.sum_const, smul_eq_mul, hcard] using hs
  let M := H.filter (fun x => spokes G H x = 7)
  have hM : M.card ≤ 2 := by simpa [M] using hm
  have hSelEq : K ∩ M = {w} := by
    ext x
    constructor
    · intro hx
      have hxK := (mem_inter.mp hx).1
      have hxM := (mem_inter.mp hx).2
      have hxH := (mem_filter.mp hxM).1
      have hx7 := (mem_filter.mp hxM).2
      have hEq := hOnly x (mem_inter.mpr ⟨hxK, hxH⟩) hx7
      simpa [hEq]
    · intro hx
      rcases mem_singleton.mp hx with rfl
      have hwKH := mem_inter.mp hw
      exact mem_inter.mpr ⟨hwKH.1, mem_filter.mpr ⟨hwKH.2, hw7⟩⟩

  have hOmitted : (M \ K).card ≤ 1 := by
    have hSplit := card_sdiff_add_card_inter M K
    rw [inter_comm M K] at hSplit
    change (M \ K).card + (K ∩ M).card = M.card at hSplit
    rw [hSelEq] at hSplit
    simp at hSplit
    omega
  have hShort := thirteen_ten_six_spoke_unique_selected_shortage
    hG hNo14 hAlpha hLow hB hH hK hK10 hv hv6 hWidth hKeep hw hw7 hwb hOther
  have hCap := thirteen_ten_six_spoke_deficit_cap hG hNo14 hAlpha hLow hH
    hK hK10 hv hWidth hKeep
  have hSpokeEq := thirteen_ten_spokeDeficit_eq_delta7 hSpokes (K := K)
  have hSpokeLower : (∑ x ∈ (K ∩ H), (7 - spokes G H x)) + 5 ≤ spokeDeficit G H K := by
    rw [hSpokeEq, hWidth]
  have hBudget : (∑ x ∈ (K ∩ H), (7 - spokes G H x)) +
      markedShortage G H K v ≤ 8 := by omega
  have hShortM : 2 * (M.card - 1) ≤ markedShortage G H K v := by simpa [M] using hShort
  have hCombined : (∑ x ∈ (K ∩ H), (7 - spokes G H x)) +
      2 * (M.card - 1) ≤ 8 := by omega
  exact ⟨w, hw, hw7, hwb, hOther, hOnly, hRest,
    (by simpa [M] using hOmitted), (by simpa [M] using hShort),
    (by simpa [M] using hCombined)⟩

#print axioms thirteen_ten_mle2_successor_selected_seven_profile

end

end Erdos151.Order67.ElevenHighThirteen
