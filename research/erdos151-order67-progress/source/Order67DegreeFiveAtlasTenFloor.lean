import Order67DegreeFiveAtlasAmbient
import Order67TenAnchorVerifiedFloor

/-! Supply the ten-anchor floor to the actual graph atlas reduction. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- Supply the ten- and twelve-anchor floors to the ambient atlas reduction. -/
theorem degree_five_order67_atlas_of_ten_floor {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (H : Finset (Fin 67)) (hH : H.card = 14)
    (hHighSet : ∀ v, v ∈ H ↔ 6 ≤ bareDegree G v)
    {x : Fin 67} (hTen : bareDegree G x = 10) (hAlpha : G.indepNum = 12)
    (hWidth : ∀ v ∈ H, bareContacts G H v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hMark : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hOtherFloors : ∀ J : Finset (Fin 67), G.IsIndepSet J → OrdinaryLocal G J →
      let pack := ∑ z ∈ univ \ J, min (bareContacts G J z) 2
      (J.card = 9 → 52 ≤ pack) ∧ (J.card = 11 → 74 ≤ pack)) :
    ∃ (e : Fin 14 ↪ Fin 67) (i : Fin 410), univ.map e = H ∧ e 13 = x ∧
      i ∈ univ \ degreeFiveFirstExcludedAtlasIndices ∧
      Nonempty (degreeFiveOutsideGraph G e ≃g degreeFiveAtlasOutside i) := by
  apply degree_five_order67_has_atlas_candidate hG hNo14 H hH hHighSet hTen hAlpha
    hWidth hGrade hMark hNoTD
  intro J hI hLocal
  obtain ⟨hNine, hEleven⟩ := hOtherFloors J hI hLocal
  exact ⟨hNine, effective_floor_at_local_ten hG hNo14 hI hLocal, hEleven⟩

open Classical Std.Tactic.BVDecide.LRAT in
/-- The ambient atlas reduction can use the proved ten-anchor density floor
and the checked tight-residue traces directly. -/
theorem degree_five_order67_atlas_of_checked_ten_traces {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (H : Finset (Fin 67)) (hH : H.card = 14)
    (hHighSet : ∀ v, v ∈ H ↔ 6 ≤ bareDegree G v)
    {x : Fin 67} (hTen : bareDegree G x = 10) (hAlpha : G.indepNum = 12)
    (hWidth : ∀ v ∈ H, bareContacts G H v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hMark : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hOtherFloors : ∀ J : Finset (Fin 67), G.IsIndepSet J → OrdinaryLocal G J →
      let pack := ∑ z ∈ univ \ J, min (bareContacts G J z) 2
      (J.card = 9 → 52 ≤ pack) ∧ (J.card = 11 → 74 ≤ pack))
    (traces : Bool → Nat → Array IntAction)
    (hChecked : ∀ paths code, code ∈ tenResidueBaseCodes paths →
      check (traces paths code) (TenResidueFormula.fixedBaseFormula paths (residueBaseAdj code))) :
    ∃ (e : Fin 14 ↪ Fin 67) (i : Fin 410), univ.map e = H ∧ e 13 = x ∧
      i ∈ univ \ degreeFiveFirstExcludedAtlasIndices ∧
      Nonempty (degreeFiveOutsideGraph G e ≃g degreeFiveAtlasOutside i) := by
  apply degree_five_order67_has_atlas_candidate hG hNo14 H hH hHighSet hTen hAlpha
    hWidth hGrade hMark hNoTD
  intro J hI hLocal
  obtain ⟨hNine, hEleven⟩ := hOtherFloors J hI hLocal
  exact ⟨hNine, fun hSize =>
    effective_floor_at_local_ten_of_checked_traces hG hNo14 hI hLocal hSize traces hChecked, hEleven⟩

end Erdos151.Order67
