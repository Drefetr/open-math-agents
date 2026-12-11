import Order67ThirteenHighTenMAtMostTwoNoSelectedExchangeRound4
/-! The genuine grade-nine successor spends its whole omitted excess at its root. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_grade_nine_successor_zero_other_excess_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    {v w : Fin 67} {K : Finset (Fin 67)}
    (hK : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hK10 : K.card = 10)
    (hvK : v ∉ K) (hKeep : 8 ≤ bareContacts G K v)
    (hwK : w ∈ K) (hwH : w ∈ H) (hw8 : bareDegree G w = 8)
    (hWidth : (K ∩ H).card = 5) :
    effective G K = 63 ∧ bareContacts G K v = 8 ∧
    (∀ x ∉ K, x ≠ v → bareContacts G K x ≤ 2) ∧
    (∑ x ∈ K ∩ H, bareDegree G x) = 44 ∧
    (∑ x ∈ K \ H, bareDegree G x) = 25 := by
  have hwT : w ∈ K ∩ H := mem_inter.mpr ⟨hwK, hwH⟩
  have hHigh : (∑ a ∈ K ∩ H, bareDegree G a) ≤ 44 := by
    have he : (∑ a ∈ (K ∩ H).erase w, bareDegree G a) ≤ 9 * ((K ∩ H).erase w).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := (K ∩ H).erase w) (fun a ha => hB a (mem_inter.mp (mem_of_mem_erase ha)).2)
    have hs := sum_erase_add (s := K ∩ H) (f := bareDegree G) hwT
    rw [hw8] at hs
    rw [card_erase_of_mem hwT, hWidth] at he
    omega
  have hLowCard : (K \ H).card = 5 := by have h := card_sdiff_add_card_inter K H; omega
  have hLowSum : (∑ a ∈ K \ H, bareDegree G a) ≤ 25 := by
    have h : (∑ a ∈ K \ H, bareDegree G a) ≤ 5 * (K \ H).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := K \ H) (fun a ha => hLow a (mem_sdiff.mp ha).2)
    omega
  have hCut := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left] at hCut
  have hFloor : 63 ≤ effective G K := effective_floor_at_local_ten hG hNo14 hK hLocal hK10
  have hRaw := bareDegree_sum_eq_effective_add_excess hK
  change (∑ a ∈ K, bareDegree G a) = effective G K +
    ∑ a ∈ univ \ K, (bareContacts G K a - 2) at hRaw
  have hvMem : v ∈ univ \ K := mem_sdiff.mpr ⟨mem_univ _, hvK⟩
  have hExcess := sum_erase_add (s := univ \ K) (f := fun a => bareContacts G K a - 2) hvMem
  have hZero : (∑ a ∈ (univ \ K).erase v, (bareContacts G K a - 2)) = 0 := by omega
  have hOthers : ∀ x ∉ K, x ≠ v → bareContacts G K x ≤ 2 := by
    intro x hx hxv
    have hxMem : x ∈ (univ \ K).erase v := mem_erase.mpr ⟨hxv, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩
    have hxle := single_le_sum (s := (univ \ K).erase v) (f := fun a => bareContacts G K a - 2)
      (fun _ _ => Nat.zero_le _) hxMem
    omega
  exact ⟨by omega, by omega, hOthers, by omega, by omega⟩
#print axioms thirteen_ten_grade_nine_successor_zero_other_excess_round4
end
end Erdos151.Order67.ElevenHighThirteen
