import Order67ElevenAnchorResidualAtlasPhysical
import Order67ElevenAnchorProfileEdgeLimits

/-! The arithmetic profile bounds select the small physical atlas families. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_residue_atlas_four
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hcut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hz : (residue (G := G) I).card = 4) :
    ∃ i : Fin 7, i.val ∈ elevenResidueAtlasGood4 ∧
      ∃ e : Fin 4 ≃ (residue (G := G) I : Set (Fin 67)),
        ∀ x y, G.Adj (e x).1 (e y).1 ↔
          ((atlasGraphOfRows (n := 4) (atlasLevel4Rows[i.val]?.getD #[]))ᶜ).Adj x y := by
  let R := residue (G := G) I
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  have hcat := eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hcut
  have hbound := eleven_profile_edge_limits _ _ _ _ _ _ _ hcat
  let f : Fin 4 ≃ (R : Set (Fin 67)) :=
    (Fintype.equivFinOfCardEq (by simpa [R] using hz)).symm
  exact eleven_anchor_filtered_residue_labels hG hNo14 hI hSize f (hbound.1 hz)
    atlasLevel4Rows residualAtlasGood4 elevenResidueAtlasGood4 residual_atlas_cover_4
    eleven_residue_atlas_filter4

open Classical in
theorem eleven_anchor_residue_atlas_five
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hcut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hz : (residue (G := G) I).card = 5) :
    ∃ i : Fin 14, i.val ∈ elevenResidueAtlasGood5 ∧
      ∃ e : Fin 5 ≃ (residue (G := G) I : Set (Fin 67)),
        ∀ x y, G.Adj (e x).1 (e y).1 ↔
          ((atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[]))ᶜ).Adj x y := by
  let R := residue (G := G) I
  have hcat := eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hcut
  have hbound := eleven_profile_edge_limits _ _ _ _ _ _ _ hcat
  let f : Fin 5 ≃ (R : Set (Fin 67)) :=
    (Fintype.equivFinOfCardEq (by simpa [R] using hz)).symm
  exact eleven_anchor_filtered_residue_labels hG hNo14 hI hSize f (hbound.2.1 hz)
    atlasLevel5Rows residualAtlasGood5 elevenResidueAtlasGood5 residual_atlas_cover_5
    eleven_residue_atlas_filter5

open Classical in
theorem eleven_anchor_residue_atlas_six
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hcut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hz : (residue (G := G) I).card = 6) :
    ∃ i : Fin 38, i.val ∈ elevenResidueAtlasGood6 ∧
      ∃ e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)),
        ∀ x y, G.Adj (e x).1 (e y).1 ↔
          ((atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[]))ᶜ).Adj x y := by
  let R := residue (G := G) I
  have hcat := eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hcut
  have hbound := eleven_profile_edge_limits _ _ _ _ _ _ _ hcat
  let f : Fin 6 ≃ (R : Set (Fin 67)) :=
    (Fintype.equivFinOfCardEq (by simpa [R] using hz)).symm
  exact eleven_anchor_filtered_residue_labels hG hNo14 hI hSize f (hbound.2.2 hz)
    atlasLevel6Rows residualAtlasGood6 elevenResidueAtlasGood6 residual_atlas_cover_6
    eleven_residue_atlas_filter6

end Erdos151.Order67
