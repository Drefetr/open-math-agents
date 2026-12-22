import Order67DegreeFiveAtlasTopologies
import Order67DegreeFiveOutsideExclusions
import Order67DegreeFivePhysicalSetup
import Order67TriangleFreeAtlasEightComplete

/-! Assign an actual rooted order-67 outside graph to a surviving atlas index. -/
namespace Erdos151.Order67

open Finset SimpleGraph RootCoverageCircuit RootCoverageAmbient

theorem degree_five_ambient_has_atlas_candidate
    {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G e (degreeFiveRootedLabel G e))
    (hDegree : ∀ i, ((degreeFiveRootedLabel G e).neighbors i).card ≤ 5)
    (hGrade : ∀ i, (degreeFiveRootedLabel G e).grade i ≤ 10)
    (hMark : ∀ i, (degreeFiveRootedLabel G e).spokes i ≤ 7)
    (hNoTD : ∀ i, (degreeFiveRootedLabel G e).grade i = 10 → (degreeFiveRootedLabel G e).spokes i ≤ 5)
    (hRoot : (degreeFiveRootedLabel G e).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) :
    ∃ i ∈ univ \ degreeFiveFirstExcludedAtlasIndices,
      Nonempty (degreeFiveOutsideGraph G e ≃g degreeFiveAtlasOutside i) := by
  let B := degreeFiveOutsideGraph G e
  let R := degreeFiveCrossRows G e
  let s := fun i => bareContacts G (univ \ univ.map e) (e i)
  have hLabel : degreeSixLabel B R s = degreeFiveRootedLabel G e := rfl
  have bounds : Bounds B R s :=
    ⟨fun i => by rw [← degreeSixLabel_neighbors B R s, hLabel]; exact hDegree i,
      hLabel.symm ▸ hGrade, hMark, hLabel.symm ▸ hNoTD⟩
  have hTriangle : AtlasTriangleFree B := fun i j k hij hjk hki =>
    degree_five_outside_triangle_free e i j k hij hjk hki.symm
  obtain ⟨i, hIso⟩ := every_triangle_free_fin8_is_atlas_representative B hTriangle
  change Nonempty (B ≃g degreeFiveAtlasOutside i) at hIso
  refine ⟨i, degree_five_initial_atlas_candidate (degree_five_outside_degree_at_most_five h hDegree)
    ?_ ?_ ?_ ?_ ?_ ?_ hIso, hIso⟩
  · rintro ⟨f⟩
    exact RootCoverageGroup106.no_ambient_of_outside_iso f (hLabel.symm ▸ h) bounds
      (hLabel.symm ▸ hRoot) hInd hLocal hSize
  · rintro ⟨f⟩
    exact degree_five_outside250_impossible f h hDegree hGrade hMark hNoTD hRoot hInd hLocal hSize
  · rintro ⟨f⟩
    exact degree_five_outside251_impossible f h hDegree hGrade hMark hNoTD hInd hLocal hSize
  · rintro ⟨f⟩
    exact RootCoverageGroup398.no_ambient_of_outside_iso f (hLabel.symm ▸ h) bounds
      (hLabel.symm ▸ hRoot) hInd hLocal hSize
  · rintro ⟨f⟩
    exact RootCoverageGroup408.no_ambient_of_outside_iso f (hLabel.symm ▸ h) bounds
      (hLabel.symm ▸ hRoot) hInd hLocal hSize
  · rintro ⟨f⟩
    exact RootCoverageGroup409.no_ambient_of_outside_iso f (hLabel.symm ▸ h) bounds
      (hLabel.symm ▸ hRoot) hInd hLocal hSize

open Classical in
/-- The actual order-67 assumptions reduce the outside graph to the atlas
after the degree filter and the closed topology arguments. -/
theorem degree_five_order67_has_atlas_candidate {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (H : Finset (Fin 67)) (hH : H.card = 14)
    (hHighSet : ∀ v, v ∈ H ↔ 6 ≤ bareDegree G v)
    {x : Fin 67} (hTen : bareDegree G x = 10) (hAlpha : G.indepNum = 12)
    (hWidth : ∀ v ∈ H, bareContacts G H v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hMark : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hLowerFloor : ∀ J : Finset (Fin 67), G.IsIndepSet J → OrdinaryLocal G J →
      let pack := ∑ z ∈ univ \ J, min (bareContacts G J z) 2
      (J.card = 9 → 52 ≤ pack) ∧ (J.card = 10 → 63 ≤ pack) ∧ (J.card = 11 → 74 ≤ pack)) :
    ∃ (e : Fin 14 ↪ Fin 67) (i : Fin 410), univ.map e = H ∧ e 13 = x ∧
      i ∈ univ \ degreeFiveFirstExcludedAtlasIndices ∧
      Nonempty (degreeFiveOutsideGraph G e ≃g degreeFiveAtlasOutside i) := by
  obtain ⟨e, K, hMap, hCenter, h, hD, hGd, hM, hN, hR, hI, hL, hK⟩ :=
    degree_five_order67_actual_ambient hG hNo14 H hH hHighSet hTen hAlpha hWidth hGrade hMark hNoTD hLowerFloor
  obtain ⟨i, hi, hIso⟩ := degree_five_ambient_has_atlas_candidate h hD hGd hM hN hR hI hL hK
  exact ⟨e, i, hMap, hCenter, hi, hIso⟩

end Erdos151.Order67
