import Order67DegreeFiveAtlasTenFloor
import Order67NineAnchorVerifiedFloor

/-! Supply the checked nine-, ten-, and twelve-anchor bounds to the degree-five atlas. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- The order-67 atlas reduction takes only the eleven-anchor floor as a packing premise. -/
theorem degree_five_order67_atlas_of_eleven_floor {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (H : Finset (Fin 67)) (hH : H.card = 14)
    (hHighSet : ∀ v, v ∈ H ↔ 6 ≤ bareDegree G v)
    {x : Fin 67} (hTen : bareDegree G x = 10) (hAlpha : G.indepNum = 12)
    (hWidth : ∀ v ∈ H, bareContacts G H v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hMark : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hEleven : ∀ J : Finset (Fin 67), G.IsIndepSet J → OrdinaryLocal G J → J.card = 11 →
      74 ≤ ∑ z ∈ univ \ J, min (bareContacts G J z) 2) :
    ∃ (e : Fin 14 ↪ Fin 67) (i : Fin 410), univ.map e = H ∧ e 13 = x ∧
      i ∈ univ \ degreeFiveFirstExcludedAtlasIndices ∧
      Nonempty (degreeFiveOutsideGraph G e ≃g degreeFiveAtlasOutside i) := by
  apply degree_five_order67_atlas_of_ten_floor hG hNo14 H hH hHighSet hTen hAlpha
    hWidth hGrade hMark hNoTD
  intro J hI hLocal
  exact ⟨effective_floor_at_local_nine hG hNo14 hI hLocal, hEleven J hI hLocal⟩

end Erdos151.Order67
