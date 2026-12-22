import Order67ThirteenHighTwelveSevenAMixedExteriorCheck

/-! Label the six-spoke exterior vertices before its five-spoke vertices. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem seven_a_mixed_exterior_labels
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {t r : ℕ}
    (ht : t + r = 6) :
    let A := H.filter (fun v => spokes G H v = 7)
    let D := H \ A
    let T := H.filter (fun v => spokes G H v = 6)
    let R := H.filter (fun v => spokes G H v = 5)
    D = T ∪ R → Disjoint T R → T.card = t → R.card = r →
      ∃ e : Fin 6 ≃ D, ∀ i : Fin 6, sevenAMixedWeight t i = 7 - spokes G H (e i).val := by
  intro A D T R hD hTR hT hR
  have hTD : T ⊆ D := fun v hv => hD.symm ▸ mem_union_left _ hv
  have hRD : R ⊆ D := fun v hv => hD.symm ▸ mem_union_right _ hv
  let p (v : D) := v.val ∈ T
  let eT : {v : D // p v} ≃ T :=
    { toFun := fun v => ⟨v.val.val, v.property⟩
      invFun := fun v => ⟨⟨v.val, hTD v.property⟩, v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eR : {v : D // ¬ p v} ≃ R :=
    { toFun := fun v => ⟨v.val.val, (mem_union.mp (hD ▸ v.val.property)).resolve_left v.property⟩
      invFun := fun v => ⟨⟨v.val, hRD v.property⟩, fun h => disjoint_left.mp hTR h v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e0 : (Fin t ⊕ Fin r) ≃ Fin 6 := finSumFinEquiv.trans (finCongr ht)
  let e1 : (Fin t ⊕ Fin r) ≃ D :=
    (Equiv.sumCongr (eT.trans (Finset.equivFinOfCardEq hT)).symm
      (eR.trans (Finset.equivFinOfCardEq hR)).symm).trans (Equiv.sumCompl p)
  refine ⟨e0.symm.trans e1, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := e0.surjective i
  change sevenAMixedWeight t (e0 j) = 7 - spokes G H (e1 (e0.symm (e0 j))).val
  rw [e0.symm_apply_apply]
  cases j with
  | inl k =>
      have hk : (e0 (Sum.inl k)).val = k.val := by simp [e0, finSumFinEquiv_apply_left]
      have hx : (e1 (Sum.inl k)).val ∈ T := by
        change p (((eT.trans (Finset.equivFinOfCardEq hT)).symm k).val)
        exact ((eT.trans (Finset.equivFinOfCardEq hT)).symm k).property
      simp [sevenAMixedWeight, hk, k.isLt, (mem_filter.mp hx).2]
  | inr k =>
      have hk : (e0 (Sum.inr k)).val = t + k.val := by simp [e0, finSumFinEquiv_apply_right]
      have hx : (e1 (Sum.inr k)).val ∈ R := by
        exact (((Finset.equivFinOfCardEq hR).symm k) : R).property
      simp [sevenAMixedWeight, hk, (mem_filter.mp hx).2]

#print axioms seven_a_mixed_exterior_labels
end Erdos151.Order67.RankTwelveCrossing
