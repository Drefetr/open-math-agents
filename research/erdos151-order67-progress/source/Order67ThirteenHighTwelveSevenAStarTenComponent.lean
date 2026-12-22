import Order67ThirteenHighTwelveRegularMarkedComponentCounts
import Order67ThirteenHighTwelveNoEightAllNineTwinTenBudget

/-! The two new high anchors at a marked twin's local ten occupy the two other four-cycles. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

open Classical in
theorem seven_a_star_ten_other_components
    {G : SimpleGraph (Fin 67)} {P S M I X C : Finset (Fin 67)} {F : Finset (Finset (Fin 67))} {w d e : Fin 67}
    (hP : P.card = 12) (hReg : ∀ v ∈ P, bareContacts G P v = 2)
    (hSP : S ⊆ P) (hSI : G.IsIndepSet S) (hS6 : S.card = 6)
    (hF3 : F.card = 3) (hCover : F.biUnion id = P) (hSep : (F : Set (Finset (Fin 67))).PairwiseDisjoint id)
    (hShape : ∀ C ∈ F, C.card = 4 ∧ ∀ v ∈ C, ∀ u ∈ P, Bare G v u → u ∈ C)
    (hMarks : ∀ C ∈ F, 1 ≤ (C ∩ M).card) (hwP : w ∉ P) (hwI : w ∈ I)
    (hMW : ∀ v ∈ M, Bare G v w) (hI : G.IsIndepSet I) (hX : X ⊆ I) (hXP : X ⊆ P) (hX4 : X.card = 4)
    (hC : C ∈ F) (hdC : d ∈ C) (heC : e ∈ C)
    (hCap : ∀ q ∉ I, q ≠ d → q ≠ e → bareContacts G I q ≤ 2) :
    ∀ B ∈ F, B ≠ C → (B ∩ X).card = 1 := by
  have hCP (B : Finset (Fin 67)) (hB : B ∈ F) : B ⊆ P := fun v hv =>
    hCover ▸ mem_biUnion.mpr ⟨B, hB, hv⟩
  have hXI (v : Fin 67) (hv : v ∈ X) (u : Fin 67) (hu : u ∈ X) : ¬ Bare G v u :=
    fun h => hI (hX hv) (hX hu) h.1.ne h.1
  have hOther (B : Finset (Fin 67)) (hB : B ∈ F) (hne : B ≠ C) : (B ∩ X).card ≤ 1 := by
    by_contra! h
    obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (B ∩ M).card from (hMarks B hB).trans_lt' (by decide : 0 < 1))
    obtain ⟨hqB, hqM⟩ := mem_inter.mp hq
    have hqw := hMW q hqM
    have hqI : q ∉ I := fun h => hI h hwI hqw.1.ne hqw.1
    have hDis := hSep hB hC hne
    have hqd : q ≠ d := fun e => disjoint_left.mp hDis hqB (e.symm ▸ hdC)
    have hqe : q ≠ e := fun e => disjoint_left.mp hDis hqB (e.symm ▸ heC)
    have hqCap := hCap q hqI hqd hqe
    obtain ⟨hB4, hClosed⟩ := hShape B hB
    have hRow := regular_four_component_full_independent_side hP hReg hSP hSI hS6 (hCP B hB) hClosed hB4
      (inter_subset_left : B ∩ X ⊆ B) (show 2 ≤ (B ∩ X).card by omega)
      (fun v hv u hu => hXI v (mem_inter.mp hv).2 u (mem_inter.mp hu).2)
      hqB (fun h => hqI (hX (mem_inter.mp h).2))
    have hs : insert w (B ∩ X) ⊆ I.filter (Bare G q) := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_filter.mpr ⟨hwI, hqw⟩
      · exact mem_filter.mpr ⟨hX (mem_inter.mp hv).2, hRow v hv⟩
    have hc := card_le_card hs
    rw [card_insert_of_notMem (show w ∉ B ∩ X from fun h => hwP (hXP (mem_inter.mp h).2))] at hc
    change (B ∩ X).card + 1 ≤ bareContacts G I q at hc
    omega
  have hC2 : (C ∩ X).card ≤ 2 := by
    obtain ⟨hC4, hClosed⟩ := hShape C hC
    have hc := regular_closed_bare_independent_cap hReg (hCP C hC) hClosed hXI
    omega
  have hSplit := sum_erase_add F (fun B => (B ∩ X).card) hC
  rw [partition_inter_card_sum hCover hSep hXP, hX4] at hSplit
  have hUpper (B : Finset (Fin 67)) (hB : B ∈ F.erase C) : (B ∩ X).card ≤ 1 :=
    hOther B (mem_of_mem_erase hB) (mem_erase.mp hB).1
  have he : (∑ B ∈ F.erase C, (B ∩ X).card) = ∑ _B ∈ F.erase C, (1 : ℕ) := by
    have h := sum_le_sum hUpper
    rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hC, hF3] at h ⊢
    omega
  intro B hB hne
  exact (sum_eq_sum_iff_of_le hUpper).mp he B (mem_erase.mpr ⟨hne, hB⟩)

#print axioms seven_a_star_ten_other_components
end Erdos151.Order67.RankTwelveCrossing
