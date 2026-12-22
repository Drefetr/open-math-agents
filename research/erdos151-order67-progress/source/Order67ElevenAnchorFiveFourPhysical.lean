import Order67ElevenAnchorFiveFourAll
import Order67ElevenAnchorResidualAtlasCases

/-! The five-vertex four-edge residue is excluded at eleven anchors. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

set_option maxHeartbeats 0 in
theorem eleven_five_four_atlas_index : ∀ i : Fin 14,
    i.val ∈ elevenResidueAtlasGood5 →
    ((atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[]))ᶜ).edgeFinset.card = 4 →
    i.val = 13 := by
  decide +kernel

theorem eleven_five_four_atlas_rows :
    elevenAtlasResidualRow (z := 5) (atlasLevel5Rows[13]?.getD #[]) = elevenFiveFourAtlasRows := by
  funext i
  fin_cases i <;> decide +kernel

open Classical in
theorem eleven_anchor_five_four_residue_impossible
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hcut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hz : (residue (G := G) I).card = 5)
    (he : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 4) : False := by
  obtain ⟨i, hi, f, hAdj⟩ := eleven_anchor_residue_atlas_five
    hG hNo14 hI hLocal hSize hcut hz
  let B := G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))
  let A := (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[]))ᶜ
  let iso : B ≃g A := ⟨Equiv.refl _, by intro x y; exact (hAdj x y).symm⟩
  have hB : B.edgeFinset.card = 4 := by
    rw [eleven_anchor_labeled_residue_edges f]
    exact he
  have hA : A.edgeFinset.card = 4 := by
    rw [← iso.card_edgeFinset_eq]
    exact hB
  have hi13 : i.val = 13 := eleven_five_four_atlas_index i hi hA
  have hieq : i = 13 := Fin.ext hi13
  subst i
  let g : Fin 11 ≃ (I : Set (Fin 67)) :=
    (Fintype.equivFinOfCardEq (by simpa using hSize)).symm
  obtain ⟨g', hSizes, hRecord⟩ := eleven_anchor_atlas_catalogue_record_mem
    hG hNo14 hI hLocal hSize hcut f g (atlasLevel5Rows[13]?.getD #[]) hAdj hB
  rw [eleven_five_four_atlas_rows] at hRecord
  rw [eleven_five_four_catalogue_empty _ hSizes] at hRecord
  simpa using hRecord

end Erdos151.Order67
