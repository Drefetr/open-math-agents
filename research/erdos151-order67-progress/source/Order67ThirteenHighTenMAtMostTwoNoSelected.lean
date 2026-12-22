import Order67ThirteenHighTenMAtMostTwoProfile

/-! Complementary retained-deficit budget when a `(9,6)` successor selects no
seven-spoke high. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (spokeDeficit markedShortage)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_mle2_successor_no_selected_seven_budget
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card ≤ 2)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hNoSelected : ∀ x ∈ K ∩ H, spokes G H x ≠ 7) :
    5 ≤ ∑ x ∈ K ∩ H, (7 - spokes G H x) ∧
      (∑ x ∈ K ∩ H, (7 - spokes G H x)) +
        (H.filter (fun x => spokes G H x = 7)).card ≤ 8 := by
  let T := K ∩ H
  let M := H.filter (fun x => spokes G H x = 7)
  have hSelectedLow : ∀ x ∈ T, 7 - spokes G H x ≥ 1 := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hxCap := hSpokes x hxH
    have hxNo := hNoSelected x hx
    omega
  have hDelta : 5 ≤ ∑ x ∈ T, (7 - spokes G H x) := by
    have hs := Finset.sum_le_sum (s := T) hSelectedLow
    have hcard : T.card = 5 := by simpa [T] using hWidth
    calc
      5 = T.card := hcard.symm
      _ ≤ ∑ x ∈ T, (7 - spokes G H x) := by simpa using hs
  have hMcard : M.card ≤ 2 := by simpa [M] using hm
  have hMsubset : M ⊆ (H \ K).erase v := by
    intro z hz
    have hzH := (mem_filter.mp hz).1
    have hz7 := (mem_filter.mp hz).2
    have hzK : z ∉ K := by
      intro hzKin
      exact hNoSelected z (mem_inter.mpr ⟨hzKin, hzH⟩) hz7
    have hzv : z ≠ v := by
      intro heq
      subst z
      have := (mem_filter.mp hz).2
      omega
    exact mem_erase.mpr ⟨hzv, mem_sdiff.mpr ⟨hzH, hzK⟩⟩
  have hEach : ∀ z ∈ M, 1 ≤ 2 - bareContacts G T z := by
    intro z hz
    exact thirteen_ten_omitted_seven_spoke_shortage hG hNo14 hAlpha hLow hB
      (mem_filter.mp hz).1 (mem_filter.mp hz).2
  have hSumLower : M.card ≤ ∑ z ∈ M, (2 - bareContacts G T z) := by
    have hs := Finset.sum_le_sum (s := M) hEach
    simpa using hs
  have hSumLe : (∑ z ∈ M, (2 - bareContacts G T z)) ≤ markedShortage G H K v := by
    unfold markedShortage
    exact Finset.sum_le_sum_of_subset_of_nonneg hMsubset (fun _ _ _ => Nat.zero_le _)
  have hShort : M.card ≤ markedShortage G H K v := le_trans hSumLower hSumLe
  have hCap := thirteen_ten_six_spoke_deficit_cap hG hNo14 hAlpha hLow hH
    hK hK10 hv hWidth hKeep
  have hSpokeEq := thirteen_ten_spokeDeficit_eq_delta7 hSpokes (K := K)
  have hSpokeLower : (∑ x ∈ (K ∩ H), (7 - spokes G H x)) + 5 ≤ spokeDeficit G H K := by
    rw [hSpokeEq, hWidth]
  have hMarkedBudget : (∑ x ∈ (K ∩ H), (7 - spokes G H x)) +
      markedShortage G H K v ≤ 8 := by
    omega
  constructor
  · simpa [T] using hDelta
  · have hAdd := Nat.add_le_add_left hShort
      (∑ x ∈ K ∩ H, (7 - spokes G H x))
    have hFinal : (∑ x ∈ (K ∩ H), (7 - spokes G H x)) + M.card ≤ 8 := by omega
    simpa [M] using hFinal

#print axioms thirteen_ten_mle2_successor_no_selected_seven_budget

end

end Erdos151.Order67.ElevenHighThirteen
