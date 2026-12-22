import Order67ElevenAnchorFourThreePath
import Order67ElevenAnchorFourThreeTriangle
import Order67ElevenAnchorResidualAtlasCases

/-! Four-vertex, three-edge residues are excluded at eleven anchors. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

set_option maxHeartbeats 0 in
theorem eleven_four_three_atlas_index : ∀ i : Fin 7,
    i.val ∈ elevenResidueAtlasGood4 →
    ((atlasGraphOfRows (n := 4) (atlasLevel4Rows[i.val]?.getD #[]))ᶜ).edgeFinset.card = 3 →
    i.val = 4 ∨ i.val = 6 := by
  decide +kernel

theorem eleven_four_three_path_atlas_rows :
    elevenAtlasResidualRow (z := 4) (atlasLevel4Rows[4]?.getD #[]) = elevenFourThreePathRows := by
  funext i
  fin_cases i <;> decide +kernel

theorem eleven_four_three_triangle_atlas_rows :
    elevenAtlasResidualRow (z := 4) (atlasLevel4Rows[6]?.getD #[]) = elevenFourThreeTriangleRows := by
  funext i
  fin_cases i <;> decide +kernel

open Classical in
theorem eleven_anchor_four_three_residue_impossible
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hcut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hz : (residue (G := G) I).card = 4)
    (he : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 3) : False := by
  obtain ⟨i, hi, f, hAdj⟩ := eleven_anchor_residue_atlas_four
    hG hNo14 hI hLocal hSize hcut hz
  let B := G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))
  let A := (atlasGraphOfRows (n := 4) (atlasLevel4Rows[i.val]?.getD #[]))ᶜ
  let iso : B ≃g A := ⟨Equiv.refl _, by intro x y; exact (hAdj x y).symm⟩
  have hB : B.edgeFinset.card = 3 := by
    rw [eleven_anchor_labeled_residue_edges f]
    exact he
  have hA : A.edgeFinset.card = 3 := by
    rw [← iso.card_edgeFinset_eq]
    exact hB
  have hIndex := eleven_four_three_atlas_index i hi hA
  let g : Fin 11 ≃ (I : Set (Fin 67)) :=
    (Fintype.equivFinOfCardEq (by simpa using hSize)).symm
  obtain ⟨g', hSizes, hRecord⟩ := eleven_anchor_atlas_catalogue_record_mem
    hG hNo14 hI hLocal hSize hcut f g (atlasLevel4Rows[i.val]?.getD #[]) hAdj hB
  rcases hIndex with h4 | h6
  · have hieq : i = 4 := Fin.ext h4
    subst i
    simp only [show (↑(4 : Fin 7) : Nat) = 4 by decide] at hRecord
    rw [eleven_four_three_path_atlas_rows] at hRecord
    rw [eleven_four_three_path_catalogue_empty _ hSizes] at hRecord
    simpa using hRecord
  · have hieq : i = 6 := Fin.ext h6
    subst i
    simp only [show (↑(6 : Fin 7) : Nat) = 6 by decide] at hRecord
    rw [eleven_four_three_triangle_atlas_rows] at hRecord
    rw [eleven_four_three_triangle_catalogue_empty _ hSizes] at hRecord
    simpa using hRecord

end Erdos151.Order67
