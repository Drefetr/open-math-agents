import Order67ThirteenHighTenMAtMostTwoNoSelectedOneStepTerminal

namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_no_selected_one_step_impossible_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    {z w : Fin 67} (hzH : z ∈ H) (hwH : w ∈ H)
    (hz7 : spokes G H z = 7) (hz8 : bareDegree G z = 8)
    (hzw : Bare G z w) (hw8 : bareDegree G w = 8)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hChain : EnlargementChain (bareRow G z) J 1)
    (hKeep : 7 ≤ bareContacts G J z)
    (hWidth : w ∈ J ∨ (J ∩ H).card ≤ 2) : False := by
  obtain ⟨hwJ, x, hx, y₁, hy₁, y₂, hy₂, hne, hgain, hy₁H, hy₂H, _, _⟩ :=
    thirteen_ten_no_selected_one_step_terminal_fiber hG hNo14 hAlpha hLow hB
      hzH hwH hz7 hz8 hzw hJ hChain hKeep hWidth
  have hA8 : (bareRow G z).card = 8 := (TwelveHighUpper.bare_row_card z).trans hz8
  have hJ9 : J.card = 9 := by rw [(enlargement_chain_bounds hChain).1, hA8]
  have hzJ : z ∉ J := by
    intro hzJ
    have hp : 0 < (J.filter (Bare G z)).card := by change 0 < bareContacts G J z; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hp
    have haJ := (mem_filter.mp ha).1
    have hza := (mem_filter.mp ha).2
    exact hJ hzJ haJ hza.1.ne hza.1
  have hAHigh : (bareRow G z ∩ H).card = 1 := by
    have hCut := bare_grade_spoke_split (G := G) (H := H) z
    have hEq : (bareRow G z ∩ H).card = bareContacts G H z := by
      have hs : bareRow G z ∩ H = H.filter (Bare G z) := by ext a; simp [bareRow, and_comm]
      rw [hs]; rfl
    rw [hz8, hz7, ← hEq] at hCut
    omega
  have hW0 := enlargement_chain_high_count (H := H) hChain
  have hW : (J ∩ H).card ≤ 3 := by rw [hAHigh] at hW0; omega
  have hwT : w ∈ J ∩ H := mem_inter.mpr ⟨hwJ, hwH⟩
  have hHigh : (∑ a ∈ J ∩ H, bareDegree G a) + 1 ≤ 9 * (J ∩ H).card := by
    have he : (∑ a ∈ (J ∩ H).erase w, bareDegree G a) ≤ 9 * ((J ∩ H).erase w).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := (J ∩ H).erase w) (fun a ha => hB a (mem_inter.mp (mem_of_mem_erase ha)).2)
    have hs := sum_erase_add (s := J ∩ H) (f := bareDegree G) hwT
    rw [hw8] at hs
    rw [card_erase_of_mem hwT] at he
    have hpos : 0 < (J ∩ H).card := card_pos.mpr ⟨w, hwT⟩
    omega
  have hLowSum : (∑ a ∈ J \ H, bareDegree G a) ≤ 5 * (J \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := J \ H) (fun a ha => hLow a (mem_sdiff.mp ha).2)
  have hCut := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hCut
  have hcard : (J \ H).card + (J ∩ H).card = 9 := by rw [card_sdiff_add_card_inter, hJ9]
  have hFloor := effective_floor_at_local_nine hG hNo14 hJ hLocal hJ9
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  have hCharge := single_le_sum (s := univ \ J) (f := fun a => bareContacts G J a - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hzJ⟩)
  omega

#print axioms thirteen_ten_no_selected_one_step_impossible_round4
end
end Erdos151.Order67.ElevenHighThirteen
