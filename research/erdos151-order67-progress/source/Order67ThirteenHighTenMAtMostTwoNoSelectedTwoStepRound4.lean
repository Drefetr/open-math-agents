import Order67ThirteenHighTenMAtMostTwoNoSelectedOneStepRound4

/-! The pinned second terminal survives for two enlargements only. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_mle2_no_selected_pinned_two_step_round4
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
      ∃ w ∈ K ∩ H, ∃ J : Finset (Fin 67),
        bareDegree G z = 8 ∧ Bare G z w ∧ bareDegree G w = 8 ∧
        G.IsIndepSet J ∧ OrdinaryLocal G J ∧
        EnlargementChain (bareRow G z) J 2 ∧ w ∈ J ∧
        (J ∩ H).card = 5 ∧ 6 ≤ bareContacts G J z ∧
        5 ≤ bareContacts G (J \ H) z ∧
        (spokes G H w = 5 ∨ spokes G H w = 6) ∧
        42 ≤ ∑ x ∈ J ∩ H, bareDegree G x := by
  obtain ⟨z, hzM, w, hwT, J, m, hz8, hzw, hw8, hJ, hLocal, hChain,
      hmCase, hARetain, hCRetain, hWidthJ, hwSpokes, hWKeep, hNoWKeep⟩ :=
    thirteen_ten_mle2_no_selected_pinned_second_terminal
      hG hNo14 hAlpha hLow hB hH hSpokes hK hK10 hv hv6 hWidth hKeep hSum hNoSel hm
  have hzH := (mem_filter.mp hzM).1
  have hz7 := (mem_filter.mp hzM).2
  have hwH := (mem_inter.mp hwT).2
  rcases hmCase with hOne | hTwo
  · subst m
    exact (thirteen_ten_no_selected_one_step_impossible_round4 hG hNo14 hAlpha hLow hB
      hzH hwH hz7 hz8 hzw hw8 hJ hLocal hChain (by omega) hWidthJ).elim
  · subst m
    have hA8 : (bareRow G z).card = 8 := (TwelveHighUpper.bare_row_card z).trans hz8
    have hJ10 : J.card = 10 := by rw [(enlargement_chain_bounds hChain).1, hA8]
    have hzJ : z ∉ J := by
      intro hzJ
      have hp : 0 < (J.filter (Bare G z)).card := by change 0 < bareContacts G J z; omega
      obtain ⟨a, ha⟩ := card_pos.mp hp
      have hza := (mem_filter.mp ha).2
      exact hJ hzJ (mem_filter.mp ha).1 hza.1.ne hza.1
    have hAHigh : (bareRow G z ∩ H).card = 1 := by
      have hCut := bare_grade_spoke_split (G := G) (H := H) z
      have hEq : (bareRow G z ∩ H).card = bareContacts G H z := by
        have hs : bareRow G z ∩ H = H.filter (Bare G z) := by ext a; simp [bareRow, and_comm]
        rw [hs]; rfl
      rw [hz8, hz7, ← hEq] at hCut
      omega
    have hW0 := enlargement_chain_high_count (H := H) hChain
    have hWle : (J ∩ H).card ≤ 5 := by rw [hAHigh] at hW0; omega
    have hWge : 5 ≤ (J ∩ H).card := by
      by_contra hn
      exact thirteen_ten_ten_impossible hG hNo14 hAlpha hLow hB hJ hJ10 hzJ (by omega) (by omega)
    have hW : (J ∩ H).card = 5 := by omega
    have hwJ : w ∈ J := by rcases hWidthJ with h | h; exact h; omega
    have hcard : (J \ H).card = 5 := by
      have hp := card_sdiff_add_card_inter J H
      omega
    have hLowSum : (∑ a ∈ J \ H, bareDegree G a) ≤ 25 := by
      have hh : (∑ a ∈ J \ H, bareDegree G a) ≤ 5 * (J \ H).card := by
        simpa [Nat.mul_comm] using sum_le_sum (s := J \ H) (fun a ha => hLow a (mem_sdiff.mp ha).2)
      omega
    have hCut := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    rw [sdiff_inter_self_left] at hCut
    have hFloor := effective_floor_at_local_ten hG hNo14 hJ hLocal hJ10
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    have hCharge := single_le_sum (s := univ \ J) (f := fun a => bareContacts G J a - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hzJ⟩)
    have hHighSum : 42 ≤ ∑ x ∈ J ∩ H, bareDegree G x := by omega
    exact ⟨z, hzM, w, hwT, J, hz8, hzw, hw8, hJ, hLocal, hChain,
      hwJ, hW, by omega, by omega, hwSpokes, hHighSum⟩
#print axioms thirteen_ten_mle2_no_selected_pinned_two_step_round4
end
end Erdos151.Order67.ElevenHighThirteen
