import Order67ThirteenHighTenMAtMostTwoNoSelectedSecondTerminal
import Order67ThirteenHighTenSevenSpokeCount

/-! The residual where both omitted seven-spoke marks have bare grade seven
uses four units of marked shortage and is incompatible with the selected-row
deficit floor. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (spokeDeficit markedShortage bareRow)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_mle2_no_selected_two_mark_second_terminal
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
      ∃ J : Finset (Fin 67), ∃ m : ℕ,
        G.IsIndepSet J ∧ OrdinaryLocal G J ∧
        EnlargementChain (bareRow G z) J m ∧
        ((m = 1 ∨ m = 2) ∧ 8 - m ≤ bareContacts G J z ∧
          7 - m ≤ bareContacts G (J \ H) z ∧ (J ∩ H).card ≤ 1 + 2 * m ∧
          bareContacts G (K ∩ H) z ≤ 1) := by
  let M := H.filter (fun x => spokes G H x = 7)
  let T := K ∩ H
  have hFork := thirteen_ten_mle2_no_selected_two_mark_second_terminal_or_bare_seven_marks
    hG hNo14 hAlpha hLow hB hH hSpokes hK hK10 hv hv6 hWidth hKeep hSum hNoSel hm
  rcases hFork with hAll | hTerminal
  · have hMcard : M.card = 2 := by simpa [M] using hm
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
    have hContactH (z : Fin 67) (hz : z ∈ M) : bareContacts G H z = 0 := by
      have hzgrade := hAll z (by simpa [M] using hz)
      have hzspoke := (mem_filter.mp hz).2
      have hEq := ThirteenHighThirteen.bareContacts_H_eq_degree_sub_spokes
        (G := G) (H := H) z
      rw [hzgrade, hzspoke] at hEq
      omega
    have hContactT (z : Fin 67) (hz : z ∈ M) : bareContacts G T z = 0 := by
      have hsub : T.filter (Bare G z) ⊆ H.filter (Bare G z) := by
        intro x hx
        exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2,
          (mem_filter.mp hx).2⟩
      have hcard := card_le_card hsub
      have hle : bareContacts G T z ≤ bareContacts G H z := by
        simpa [bareContacts] using hcard
      rw [hContactH z hz] at hle
      omega
    have hShortOnMarks : M.card * 2 ≤
        ∑ z ∈ M, (2 - bareContacts G T z) := by
      calc
        M.card * 2 = ∑ _z ∈ M, (2 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ ∑ z ∈ M, (2 - bareContacts G T z) := by
          apply sum_le_sum
          intro z hz
          rw [hContactT z hz]
    have hMarked : M.card * 2 ≤ markedShortage G H K v := by
      unfold markedShortage
      exact hShortOnMarks.trans (sum_le_sum_of_subset_of_nonneg hMsub
        (fun _ _ _ => Nat.zero_le _))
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
    have : 13 < spokeDeficit G H K + markedShortage G H K v := by
      rw [hSpokeEq]
      have hMarkFour : 4 ≤ M.card * 2 := by simp [hMcard]
      omega
    omega
  · exact hTerminal

#print axioms thirteen_ten_mle2_no_selected_two_mark_second_terminal

end

end Erdos151.Order67.ElevenHighThirteen
