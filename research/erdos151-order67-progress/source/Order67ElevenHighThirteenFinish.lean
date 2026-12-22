import Order67ElevenHighThirteenNine

/-! Final assembly for the isolated eight-spoke case at independence thirteen. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Every maximum thirteen-set chooses at least eight of the eleven
eight-spoke highs. -/
theorem Context.thirteen_selected_eight_spokes_ge_eight (c : Context G H)
    (_hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    8 ≤ ((I ∩ H).filter fun v => spokes G H v = 8).card := by
  let S := I ∩ H
  let K := S.filter fun v => spokes G H v = 8
  let D := S \ K
  have hKD : K.card + D.card = S.card := by
    have h := card_sdiff_add_card_inter S K
    have hSK : S ∩ K = K := by
      ext v
      simp only [mem_inter]
      exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨(mem_filter.mp hv).1, hv⟩⟩
    rw [hSK] at h
    dsimp [D]
    omega
  have hKsum : (∑ v ∈ K, spokes G H v) = 8 * K.card := by
    calc
      (∑ v ∈ K, spokes G H v) = ∑ _v ∈ K, (8 : Nat) := by
        apply sum_congr rfl
        intro v hv
        exact (mem_filter.mp hv).2
      _ = 8 * K.card := by simp [Nat.mul_comm]
  have hDsum : (∑ v ∈ D, spokes G H v) ≤ 7 * D.card := by
    have hEach (v : Fin 67) (hv : v ∈ D) : spokes G H v ≤ 7 := by
      have hvS : v ∈ S := (mem_sdiff.mp hv).1
      have hvH : v ∈ H := (mem_inter.mp hvS).2
      have hNot : spokes G H v ≠ 8 := by
        intro h8
        exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvS, h8⟩)
      have hCap := hSpokes v hvH
      omega
    calc
      (∑ v ∈ D, spokes G H v) ≤ ∑ _v ∈ D, (7 : Nat) :=
        sum_le_sum fun v hv => hEach v hv
      _ = 7 * D.card := by simp [Nat.mul_comm]
  have hSplit := sum_sdiff (f := fun v => spokes G H v)
    (show K ⊆ S from filter_subset _ _)
  have hSpokeSum : (∑ v ∈ S, spokes G H v) ≤ 8 * K.card + 7 * D.card := by
    have hSD : S \ K = D := rfl
    rw [hSD, hKsum] at hSplit
    omega
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMarked
  have hFloor := effective_floor_at_independent_thirteen c.no14 hI hI13
  change 95 ≤ effective G I at hFloor
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hCount : 8 ≤ K.card := by
    have hSum := hSpokeSum
    have hSmall : effective G I ≤ 87 + K.card := by
      have hLow : (I \ H).card + S.card = 13 := by
        change (I \ H).card + (I ∩ H).card = 13
        rw [← hI13]
        exact card_sdiff_add_card_inter I H
      have hOmitted : (H \ I).card + S.card = 11 := hHigh
      omega
    omega
  have hFinal : K = (I ∩ H).filter fun v => spokes G H v = 8 := rfl
  simpa [hFinal] using hCount

#print axioms Context.thirteen_selected_eight_spokes_ge_eight

end
end Erdos151.Order67.ElevenHighThirteen
