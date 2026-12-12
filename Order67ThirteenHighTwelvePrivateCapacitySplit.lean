import Order67ThirteenHighTwelvePhysicalMaskRules

/-! Charge singleton low masks inside and outside the selected high support. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (lows spokes)
open RankElevenLowIncidence (highMask)
open RankTwelveMask (physical_singleton_fibre support_mask_card common_support_low_excess)
open scoped Classical

theorem selected_spokes_private_capacity {G : SimpleGraph (Fin 67)} {H I N O : Finset (Fin 67)}
    (e : Endpoint G H I) (hN : N ⊆ e.J ∩ H) (hO : O ⊆ H \ e.J) :
    (∑ z ∈ e.J ∩ H, spokes G H z) + (∑ z ∈ N, (highBarePrivateFiber G H z).card) +
      2*(∑ z ∈ O, (highBarePrivateFiber G H z).card) ≤ 2*(lows H).card + e.lowExcess := by
  let S := e.J ∩ H
  let P := highBarePrivateFiber G H
  let A := N.biUnion P
  let B := O.biUnion P
  have hNH : N ⊆ H := hN.trans inter_subset_right
  have hOH : O ⊆ H := hO.trans sdiff_subset
  have hPriv (z : Fin 67) (hz : z ∈ H) {l : Fin 67} (hl : l ∈ P z) : highMask G H l = {z} := by
    change l ∈ highBarePrivateFiber G H z at hl
    rw [← physical_singleton_fibre hz] at hl
    exact (mem_filter.mp hl).2
  have hdis (W : Finset (Fin 67)) (hw : W ⊆ H) : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (P i) (P j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro l hli hlj
    have hh := (hPriv i (hw hi) hli).symm.trans (hPriv j (hw hj) hlj)
    exact hij (Finset.singleton_inj.mp hh)
  have inL (W : Finset (Fin 67)) : W.biUnion P ⊆ lows H := by
    intro l hl
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp hi).1
  have eqA : (lows H).filter (fun l => l ∈ A) = A := by
    ext l
    exact ⟨fun hl => (mem_filter.mp hl).2,fun hl => mem_filter.mpr ⟨inL N hl,hl⟩⟩
  have eqB : (lows H).filter (fun l => l ∈ B) = B := by
    ext l
    exact ⟨fun hl => (mem_filter.mp hl).2,fun hl => mem_filter.mpr ⟨inL O hl,hl⟩⟩
  have hPoint (l : Fin 67) (_ : l ∈ lows H) : bareContacts G S l + (if l ∈ A then 1 else 0) +
      (if l ∈ B then 2 else 0) ≤ 2+((highMask G H l ∩ S).card-2) := by
    rw [← support_mask_card (show S ⊆ H from inter_subset_right) l]
    by_cases hb : l ∈ B
    · obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hb
      have hjS : j ∉ S := fun hz => (mem_sdiff.mp (hO hj)).2 (mem_inter.mp hz).1
      have hnA : l ∉ A := by
        intro hA
        obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hA
        have hEq := Finset.singleton_inj.mp ((hPriv i (hNH hi) hpi).symm.trans (hPriv j (hOH hj) hp))
        exact hjS (hEq ▸ hN hi)
      simp [hb,hnA,hPriv j (hOH hj) hp,hjS]
    · by_cases hA : l ∈ A
      · obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hA
        have hCard : (highMask G H l ∩ S).card = 1 := by
          rw [hPriv i (hNH hi) hpi]
          simp [S,hN hi]
        simp [hA,hb,hCard]
      · simp only [hb,hA,if_false,add_zero]
        omega
  have hSum := sum_le_sum hPoint
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,eqA,eqB] at hSum
  simp only [sum_const,smul_eq_mul,mul_one] at hSum
  have hEx := common_support_low_excess e (Subset.rfl : S ⊆ e.J ∩ H)
  have hsp : (∑ l ∈ lows H, bareContacts G S l) = ∑ z ∈ S, spokes G H z := sum_bareContacts_comm _ _
  have hAc : A.card = ∑ z ∈ N, (P z).card := card_biUnion (hdis N hNH)
  have hBc : B.card = ∑ z ∈ O, (P z).card := card_biUnion (hdis O hOH)
  change (∑ z ∈ S, spokes G H z) + (∑ z ∈ N, (P z).card) + 2*(∑ z ∈ O, (P z).card) ≤ _
  omega

#print axioms selected_spokes_private_capacity
end Erdos151.Order67.AfterIsolation
