import Order67PEmptyEightBareSinglesTriples

/-! A terminal omitting at most one double leaf cannot satisfy the low cap. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

open Classical in
theorem double_leaf_triples_exclude_single_omission
    {G : SimpleGraph (Fin 67)} {H U J D : Finset (Fin 67)} {u : Fin 67}
    (hD : D ⊆ U) (hDne : D.Nonempty) (hu : u ∈ U \ J) (huD : u ∉ D)
    (hOmit : (U \ J).card = 2)
    (hMate : ∀ w ∈ D, ∃ r ∈ D, r ≠ w ∧
      ∃ x ∉ H, Bare G x r ∧ ∃ v ∈ D, v ≠ r ∧ v ≠ w ∧ Bare G x v ∧
        ∃ z ∈ D, z ≠ r ∧ z ≠ w ∧ z ≠ v ∧ Bare G x z)
    (hCap : ∀ x ∉ H, bareContacts G J x ≤ 2) : False := by
  obtain ⟨w,hwD,hRet⟩ : ∃ w ∈ D, ∀ r ∈ D, r ≠ w → r ∈ J := by
    by_cases h : D ⊆ J
    · obtain ⟨w,hw⟩ := hDne
      exact ⟨w,hw,fun r hr _ => h hr⟩
    · change ¬ ∀ ⦃r⦄, r ∈ D → r ∈ J at h
      push Not at h
      obtain ⟨w,hw,hwJ⟩ := h
      have hwu : w ≠ u := fun he => huD (he ▸ hw)
      have hPair : ({w,u} : Finset (Fin 67)) ⊆ U \ J :=
        insert_subset (mem_sdiff.mpr ⟨hD hw,hwJ⟩) (singleton_subset_iff.mpr hu)
      have hEq := eq_of_subset_of_card_le hPair (by rw [hOmit,card_pair hwu])
      refine ⟨w,hw,?_⟩
      intro r hr hrw
      by_contra hrJ
      have hm : r ∈ ({w,u} : Finset (Fin 67)) := hEq.symm ▸ mem_sdiff.mpr ⟨hD hr,hrJ⟩
      rcases (mem_insert.mp hm) with he | he
      · exact hrw he
      · exact huD ((mem_singleton.mp he) ▸ hr)
  obtain ⟨r,hr,hrw,x,hx,hxr,v,hv,hvr,hvw,hxv,z,hz,hzr,hzw,hzv,hxz⟩ := hMate w hwD
  have hSub : ({r,v,z} : Finset (Fin 67)) ⊆ J.filter (Bare G x) :=
    insert_subset (mem_filter.mpr ⟨hRet r hr hrw,hxr⟩)
      (insert_subset (mem_filter.mpr ⟨hRet v hv hvw,hxv⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hRet z hz hzw,hxz⟩)))
  have h := card_le_card hSub
  rw [card_insert_of_notMem (by simp [hvr.symm,hzr.symm]),card_pair hzv.symm] at h
  change 2 + 1 ≤ bareContacts G J x at h
  have := hCap x hx
  omega

#print axioms double_leaf_triples_exclude_single_omission
end Erdos151.Order67.ThirteenHighThirteen
