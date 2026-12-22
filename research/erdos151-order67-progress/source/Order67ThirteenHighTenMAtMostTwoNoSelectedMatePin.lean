import Order67ThirteenHighTenMAtMostTwoNoSelectedRows
import Order67ThirteenHighTenSevenSpokeCount
import Order67ThirteenHighTenSevenGradeEightMateDegree

/-! In the no-selected two-mark branch, shortage forces a grade-eight mark's
unique bare high mate into the selected five-high terminal. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (spokeDeficit markedShortage)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_mle2_no_selected_mark_mate_pinned
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card = 2) :
    ∃ z ∈ H.filter (fun x => spokes G H x = 7),
      ∃ w ∈ K ∩ H, bareDegree G z = 8 ∧ Bare G z w ∧ bareDegree G w = 8 := by
  let M := H.filter (fun x => spokes G H x = 7)
  let T := K ∩ H
  obtain ⟨w0, hw0, hw0b, hOther, hSpokeFiveSix, hWContact, hOtherContact,
      hMarkContacts, hTotalLo, hTotalHi, hResidual⟩ :=
    thirteen_ten_mle2_no_selected_two_mark_row_totals
      hG hNo14 hAlpha hLow hB hH hSpokes hK hK10 hv hv6 hWidth hKeep hSum hNoSel hm
  have hMcard : M.card = 2 := by simpa [M] using hm
  have hDelta : 5 ≤ ∑ x ∈ T, (7 - spokes G H x) :=
    thirteen_ten_no_seven_spoke_delta7_ge_five hH hK hK10 hWidth hNoSel hSpokes
  have hSpokeEq : spokeDeficit G H K =
      (∑ x ∈ T, (7 - spokes G H x)) + 5 := by
    have hEq := thirteen_ten_spokeDeficit_eq_delta7 hSpokes (K := K)
    rw [hWidth] at hEq
    simpa [T, Nat.add_comm] using hEq
  have hCap := thirteen_ten_six_spoke_deficit_cap
    hG hNo14 hAlpha hLow hH hK hK10 hv hWidth hKeep
  rw [hSpokeEq] at hCap
  have hNoZero : ¬ ∀ z ∈ M, bareContacts G T z = 0 := by
    intro hZero
    have hMsub : M ⊆ (H \ K).erase v := by
      intro z hz
      have hzH := (mem_filter.mp hz).1
      have hz7 := (mem_filter.mp hz).2
      have hzK : z ∉ K := by
        intro hzKin
        exact hNoSel z (mem_inter.mpr ⟨hzKin, hzH⟩) hz7
      have hzv : z ≠ v := by
        intro heq
        subst z
        omega
      exact mem_erase.mpr ⟨hzv, mem_sdiff.mpr ⟨hzH, hzK⟩⟩
    have hShort : M.card * 2 ≤ markedShortage G H K v := by
      unfold markedShortage
      calc
        M.card * 2 = ∑ z ∈ M, (2 : ℕ) := by simp [Nat.mul_comm]
        _ = ∑ z ∈ M, (2 - bareContacts G T z) := by
          apply sum_congr rfl
          intro z hz
          rw [hZero z hz]
        _ ≤ ∑ z ∈ (H \ K).erase v, (2 - bareContacts G T z) :=
          sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ => Nat.zero_le _)
    have hFour : 4 ≤ M.card * 2 := by simp [hMcard]
    have hCap' := hCap
    unfold markedShortage at hCap'
    omega
  have hExists : ∃ z ∈ M, 0 < bareContacts G T z := by
    by_contra h
    push Not at h
    apply hNoZero
    intro z hz
    have hzle : bareContacts G T z ≤ 0 := h z hz
    omega
  obtain ⟨z, hzM, hzContact⟩ := hExists
  have hzH := (mem_filter.mp hzM).1
  have hz7 := (mem_filter.mp hzM).2
  have hzGradeLe := thirteen_ten_seven_spoke_grade_le_eight
    hG hNo14 hAlpha hLow hB hzH hz7
  have hzGradeGe : 7 ≤ bareDegree G z := by
    have hsplit := bare_grade_spoke_split (G := G) (H := H) z
    omega
  have hz8 : bareDegree G z = 8 := by
    have hContactH := ThirteenHighThirteen.bareContacts_H_eq_degree_sub_spokes
      (G := G) (H := H) z
    have hContactLe : bareContacts G T z ≤ bareContacts G H z := by
      have hsub : T.filter (Bare G z) ⊆ H.filter (Bare G z) := by
        intro x hx
        exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2,
          (mem_filter.mp hx).2⟩
      simpa [bareContacts] using card_le_card hsub
    have : 0 < bareContacts G H z := lt_of_lt_of_le hzContact hContactLe
    omega
  have hContactOne : bareContacts G T z = 1 := by
    have hMark : bareContacts G T z ≤ 1 := by
      simpa [T] using hMarkContacts z hzM
    omega
  have hOne : (T.filter (Bare G z)).card = 1 := by
    simpa [bareContacts] using hContactOne
  obtain ⟨u, hu⟩ := card_eq_one.mp hOne
  have huMem : u ∈ T.filter (Bare G z) := by rw [hu]; simp
  have huT : u ∈ T := (mem_filter.mp huMem).1
  have hzu : Bare G z u := (mem_filter.mp huMem).2
  have huH := (mem_inter.mp huT).2
  have huNotNine : bareDegree G u ≠ 9 := by
    intro hu9
    exact thirteen_ten_grade_eight_mate_impossible
      hG hNo14 hAlpha hLow hB hH hzH huH hz7 hz8 hzu hu9
  have huGrade : bareDegree G u = 8 := by
    by_cases huEq : u = w0
    · subst u
      exact hw0b
    · have hEq := hOther u huT (by simpa [ne_comm] using huEq)
      omega
  exact ⟨z, hzM, u, huT, hz8, hzu, huGrade⟩

#print axioms thirteen_ten_mle2_no_selected_mark_mate_pinned

end

end Erdos151.Order67.ElevenHighThirteen
