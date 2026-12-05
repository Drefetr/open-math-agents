import Order67DegreeFiveAtlasElevenFloor
import Order67ElevenAnchorVerifiedFloor

/-! Apply the four verified packing floors to the degree-five atlas reduction. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem degree_five_order67_atlas_of_verified_floors {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (H : Finset (Fin 67)) (hH : H.card = 14)
    (hHighSet : ∀ v, v ∈ H ↔ 6 ≤ bareDegree G v)
    {x : Fin 67} (hTen : bareDegree G x = 10) (hAlpha : G.indepNum = 12)
    (hWidth : ∀ v ∈ H, bareContacts G H v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hMark : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5) :
    ∃ (e : Fin 14 ↪ Fin 67) (i : Fin 410), univ.map e = H ∧ e 13 = x ∧
      i ∈ univ \ degreeFiveFirstExcludedAtlasIndices ∧
      Nonempty (degreeFiveOutsideGraph G e ≃g degreeFiveAtlasOutside i) :=
  degree_five_order67_atlas_of_eleven_floor hG hNo14 H hH hHighSet hTen hAlpha hWidth hGrade hMark hNoTD
    (fun _ hI hLocal hSize => effective_floor_at_local_eleven hG hNo14 hI hLocal hSize)

#print axioms degree_five_order67_atlas_of_verified_floors

end Erdos151.Order67
