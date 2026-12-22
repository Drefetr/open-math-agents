import Order67AtMostFiveHighCommon
import Order67ElevenHighThirteenInitial

/-! A saturated maximum ten-set is incompatible with the six-spoke fiber geometry. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.ten_six_spoke_final_row_impossible (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hSix : ∀ v ∈ H, spokes G H v = 6 → bareDegree G v = 6)
    (hLowEight : ∀ v ∈ H, bareDegree G v = 8 → ordinaryContacts G (lows H) v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6)
    {W : Finset (Fin 67)} (hW : W ⊆ H.erase u) (hW8 : 8 ≤ W.card)
    (hPair : ∀ v ∈ W, ∀ w ∈ W, v ≠ w → ¬ G.Adj v w →
      16 ≤ ordinaryContacts G (lows H) v + ordinaryContacts G (lows H) w) : False := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hSize := hI.card_eq.trans hAlpha
  have hInd := hI.isIndepSet
  have hLocal := ordinary_local_of_maximum_independent hInd hI.card_eq
  have hFloor := c.local_rank_floor hInd hLocal (by omega) (by omega)
  simp [rankFloor, hSize] at hFloor
  let S := I ∩ H
  let D := ∑ v ∈ S, (6 - spokes G H v)
  have hD : D + (∑ v ∈ S, spokes G H v) = 6 * S.card := by
    change (∑ v ∈ S, (6 - spokes G H v)) + (∑ v ∈ S, spokes G H v) = 6 * S.card
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ S, (6 : Nat) := sum_congr rfl fun v hv => by
        have := hSpokes v (mem_inter.mp hv).2
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hMark := effective_sum_add_low_contacts_to_highs_le (H := H) hInd
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
  have hRaw := bareDegree_sum_eq_effective_add_excess hInd
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hRawSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hRawSplit
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hLowPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHighPart : (H \ I).card + S.card = 11 := c.high_partition I
  have hRawGrade := sum_le_sum (s := S) fun v hv => hGrade v (mem_inter.mp hv).2
  rw [sum_const, smul_eq_mul] at hRawGrade
  have hEach (v : Fin 67) (hv : v ∈ S) : bareDegree G v ≤ 6 + 2 * (6 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hc := hSpokes v hvH
    have hb := hGrade v hvH
    by_cases hv6 : spokes G H v = 6
    · have := hSix v hvH hv6
      omega
    · omega
  have hSelected := sum_le_sum (s := S) hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hSelected
  change _ ≤ S.card * 6 + 2 * D at hSelected
  have hS5 : S.card = 5 := by omega
  have hD4 : D = 4 := by omega
  have hTight : ∀ v ∈ S, bareDegree G v = 6 + 2 * (6 - spokes G H v) := by
    apply (sum_eq_sum_iff_of_le hEach).mp
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
    change _ = S.card * 6 + 2 * D
    omega
  let Q := S.filter fun v => bareDegree G v = 8
  have hRawQ : (∑ v ∈ S, bareDegree G v) = 6 * S.card + 2 * Q.card := by
    calc
      _ = ∑ v ∈ S, (6 + if bareDegree G v = 8 then 2 else 0) := by
        apply sum_congr rfl
        intro v hv
        have ht := hTight v hv
        have hg := hGrade v (mem_inter.mp hv).2
        split <;> omega
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [Q, Nat.mul_comm]
  have hQ4 : 4 ≤ Q.card := by omega
  have hOne : (Q ∩ W).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    obtain ⟨hxQ, hxW⟩ := mem_inter.mp hx
    obtain ⟨hyQ, hyW⟩ := mem_inter.mp hy
    obtain ⟨hxS, hx8⟩ := mem_filter.mp hxQ
    obtain ⟨hyS, hy8⟩ := mem_filter.mp hyQ
    have hLowX := hLowEight x (mem_inter.mp hxS).2 hx8
    have hLowY := hLowEight y (mem_inter.mp hyS).2 hy8
    have := hPair x hxW y hyW hxy
      (hInd (mem_inter.mp hxS).1 (mem_inter.mp hyS).1 hxy)
    omega
  have hQSub : Q \ W ⊆ H.erase u \ W := by
    intro x hx
    obtain ⟨hxQ, hxW⟩ := mem_sdiff.mp hx
    obtain ⟨hxS, hx8⟩ := mem_filter.mp hxQ
    have hxu : x ≠ u := by
      intro e
      subst x
      have := hSix u hu hu6
      omega
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxu, (mem_inter.mp hxS).2⟩, hxW⟩
  have hOut := card_le_card hQSub
  rw [card_sdiff_of_subset hW, card_erase_of_mem hu, c.eleven] at hOut
  have hPart := card_sdiff_add_card_inter Q W
  omega

#print axioms Context.ten_six_spoke_final_row_impossible

end Erdos151.Order67.ElevenHighThirteen
