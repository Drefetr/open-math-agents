import Order67ThirteenHighTwelvePhysicalMaskRules

/-! Tight coverage by selected low-pure highs forces a discarded physical low to meet two marks and a third high. -/
namespace Erdos151.Order67.RankTwelveMask
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open RankElevenLowIncidence (highMask retained)
open RankTwelveCrossing (flipBare)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem physical_markdrop {G : SimpleGraph (Fin 67)} {H I P : Finset (Fin 67)}
    (h : AfterIsolation.Conclusion G H) (e : Endpoint G H I)
    {i u : Fin 67} (hi : i ∈ H) (hi8 : spokes G H i = 8) (hout : i ∉ e.J)
    (hP : P ⊆ e.J ∩ H) (hu : u ∈ P) (hu8 : spokes G H u = 8)
    (hPure : ∀ y ∈ P, ∀ z ∉ H, G.Adj y z → Bare G y z) (hZero : e.lowExcess = 0)
    {r : ℕ} (hr : r ≤ (retained G H e.J i).card) (hSize : P.card = 2*(8-r)) :
    let M := H.filter (fun y => spokes G H y = 8)
    ∃ z ∈ lows H, i ∈ highMask G H z ∧ 2 ≤ (highMask G H z ∩ M).card ∧
      3 ≤ (highMask G H z).card := by
  intro M
  let A := (lows H).filter (Bare G i)
  let D := A \ e.J
  have hA : A.card = 8 := hi8
  have hR : A ∩ e.J = retained G H e.J i := by
    ext z
    simp [A,lows,retained,and_comm,and_left_comm,and_assoc]
  have hCount := card_sdiff_add_card_inter A e.J
  rw [hR] at hCount
  change D.card + (retained G H e.J i).card = A.card at hCount
  have hDL (z : Fin 67) (hz : z ∈ D) : z ∈ lows H := (mem_filter.mp (mem_sdiff.mp hz).1).1
  have hFind (y : Fin 67) (hy : y ∈ P) : ∃ z ∈ D, Bare G y z := by
    obtain ⟨z,hz,hib,hye⟩ := (h.1 i hi hi8).2 y (mem_inter.mp (hP hy)).2
    exact ⟨z,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hz,hib⟩,fun hzJ =>
      e.independent (mem_inter.mp (hP hy)).1 hzJ hye.ne hye⟩,hPure y hy z (mem_sdiff.mp hz).2 hye⟩
  have hUse (y : Fin 67) (hy : y ∈ P) : 1 ≤ bareContacts G D y := by
    obtain ⟨z,hz,hb⟩ := hFind y hy
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hb⟩⟩
  have hDemand := sum_le_sum hUse
  rw [sum_const,smul_eq_mul,mul_one,sum_bareContacts_comm] at hDemand
  have hBound (z : Fin 67) (hz : z ∈ D) : bareContacts G P z ≤ 2 := by
    have hEx := common_support_low_excess e hP
    have hTerm := single_le_sum (f := fun l => (highMask G H l ∩ P).card - 2)
      (fun _ _ => Nat.zero_le _) (hDL z hz)
    rw [support_mask_card (hP.trans inter_subset_right)] at hTerm
    omega
  obtain ⟨z,hz,hub⟩ := hFind u hu
  have hTight : 2 ≤ bareContacts G P z := by
    have hOther := sum_le_sum (s := D.erase z) (fun y hy => hBound y (mem_of_mem_erase hy))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hz] at hOther
    have hSum := sum_erase_add D (fun y => bareContacts G P y) hz
    have hPos := card_pos.mpr ⟨z,hz⟩
    omega
  let T := highMask G H z
  have him : i ∈ T := mem_filter.mpr ⟨hi,flipBare (mem_filter.mp (mem_sdiff.mp hz).1).2⟩
  have hum : u ∈ T := mem_filter.mpr ⟨(mem_inter.mp (hP hu)).2,flipBare hub⟩
  have hU : u ≠ i := by rintro rfl; exact hout (mem_inter.mp (hP hu)).1
  have hPair : ({u,i} : Finset (Fin 67)) ⊆ T ∩ M := by
    refine insert_subset (mem_inter.mpr ⟨hum,mem_filter.mpr ⟨(mem_inter.mp (hP hu)).2,hu8⟩⟩) ?_
    exact singleton_subset_iff.mpr (mem_inter.mpr ⟨him,mem_filter.mpr ⟨hi,hi8⟩⟩)
  have hMask : 2 ≤ (T ∩ P).card := (support_mask_card (G := G) (hP.trans inter_subset_right) z) ▸ hTight
  have hine : i ∉ T ∩ P := fun hh => hout (mem_inter.mp (hP (mem_inter.mp hh).2)).1
  have hCard := card_le_card (insert_subset him (inter_subset_left : T ∩ P ⊆ T))
  rw [card_insert_of_notMem hine] at hCard
  have hThree : 3 ≤ T.card := by omega
  exact ⟨z,hDL z hz,him,by simpa [hU] using card_le_card hPair,hThree⟩

#print axioms physical_markdrop
end Erdos151.Order67.RankTwelveMask
