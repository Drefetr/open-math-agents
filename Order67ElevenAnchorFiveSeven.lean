import Order67ElevenAnchorCatalogueSizes
import Order67ElevenAnchorDegreePrunedRecords
import Order67ElevenAnchorResidualAtlasCases

/-! At effective sum at most 73, a five-vertex residue cannot have seven edges. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private def fiveSevenSizes : List Nat := [1, 1] ++ List.replicate 9 3

private theorem five_seven_sizes : elevenCatalogueSizeLists 5 7 = [fiveSevenSizes] := by
  decide +kernel

private theorem five_seven_atlas : ∀ i : Fin 14,
    i.val ∈ elevenResidueAtlasGood5 →
    ((atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[]))ᶜ).edgeFinset.card = 7 →
    i = 4 ∨ i = 7 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem five_seven_no_records (i : Fin 14) (hi : i = 4 ∨ i = 7) :
    elevenDegreePrunedRecords
      (elevenAtlasResidualRow (z := 5) (atlasLevel5Rows[i.val]?.getD #[])) fiveSevenSizes = [] := by
  rcases hi with rfl | rfl <;> decide +kernel

open Classical in
theorem eleven_anchor_five_seven_residue_impossible
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hcut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hz : (residue (G := G) I).card = 5)
    (he : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 7) : False := by
  obtain ⟨i, hi, f, hAdj⟩ := eleven_anchor_residue_atlas_five hG hNo14 hI hLocal hSize hcut hz
  let B := G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))
  let A := (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[]))ᶜ
  let iso : B ≃g A := ⟨Equiv.refl _, by intro x y; exact (hAdj x y).symm⟩
  have hB : B.edgeFinset.card = 7 := by rw [eleven_anchor_labeled_residue_edges f]; exact he
  have hA : A.edgeFinset.card = 7 := iso.card_edgeFinset_eq.symm.trans hB
  let g : Fin 11 ≃ (I : Set (Fin 67)) :=
    (Fintype.equivFinOfCardEq (by simpa using hSize)).symm
  obtain ⟨g', hSizes, hRecord⟩ :=
    eleven_anchor_atlas_catalogue_record_mem hG hNo14 hI hLocal hSize hcut f g
      (atlasLevel5Rows[i.val]?.getD #[]) hAdj hB
  rw [five_seven_sizes] at hSizes
  have hEq := List.mem_singleton.mp hSizes
  rw [hEq] at hRecord
  have hPruned := eleven_complete_record_mem_degree_pruned _ hRecord
  rw [five_seven_no_records i (five_seven_atlas i hi hA)] at hPruned
  exact List.not_mem_nil hPruned

end Erdos151.Order67
