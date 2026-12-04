import Order67ElevenAnchorCompleteRecords
import Order67ElevenAnchorSizeSearch

/-! The complete record witness can use a size list from the finite enumeration. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_atlas_sorted_size_record_mem
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z edges : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) (code : Array Nat)
    (hAdj : ∀ i j, G.Adj (f i).1 (f j).1 ↔
      ((atlasGraphOfRows (n := z) code)ᶜ).Adj i j)
    (hEdges : (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))).edgeFinset.card = edges) :
    ∃ g' : Fin 11 ≃ (I : Set (Fin 67)),
      let records := List.ofFn fun k : Fin 11 =>
        ((privateGroup (G := G) I (g' k).1).card, elevenAnchorLinkMask f (g' k).1)
      records.map Prod.fst ∈ elevenSortedSizeLists 11 0 ∧
      records ∈ elevenCompleteRecordCandidates (elevenAtlasResidualRow (z := z) code) edges
        (records.map Prod.fst) := by
  obtain ⟨g', hSizes, hs⟩ := eleven_anchor_exists_sorted_sizes hNo14 hI hSize f g
  refine ⟨g', ?_, ?_⟩
  · simpa only [List.map_ofFn, Function.comp_def] using hSizes
  · let records := List.ofFn fun k : Fin 11 =>
      ((privateGroup (G := G) I (g' k).1).card, elevenAnchorLinkMask f (g' k).1)
    let P := fun k : Fin 11 => privateGroup (G := G) I (g' k).1
    let e : ∀ k : Fin 11, Fin ((P k).card) ≃ (P k : Set (Fin 67)) := fun k =>
      (Fintype.equivFinOfCardEq (by simp)).symm
    have hRows := eleven_anchor_atlas_rows_eq f code hAdj
    have hRec : records ∈ elevenSortedAnchorRecords (elevenAtlasResidualRow (z := z) code) 0
        (records.map Prod.fst) := by
      apply eleven_sorted_anchor_records_complete
      · intro r hr
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
        apply eleven_anchor_actual_mask_mem_choices hG hNo14 hI hSize (g' k).property f
        intro i j
        exact (eleven_atlas_residual_row_bit code i j).trans (hAdj i j).symm
      · apply List.pairwise_ofFn.mpr
        intro i j hij
        exact hs (le_of_lt hij)
      · intro r hr
        exact Nat.zero_le _
    have hSizesAt : (fun k => (elevenRecordAt records k).1) = fun k => (P k).card := by
      funext k
      fin_cases k <;> simp [records, elevenRecordAt, P]
    have hMasksAt : (fun k => (elevenRecordAt records k).2) = fun k => elevenAnchorLinkMask f (g' k).1 := by
      funext k
      fin_cases k <;> simp [records, elevenRecordAt]
    have hGlobal := eleven_anchor_actual_global_candidate_check hG hNo14 hI hLocal hSize f g' e
    have hFeasible := eleven_anchor_actual_local_feasible_check hG hNo14 hI hSize f g' e
    have hResidual := eleven_anchor_actual_residual_replacement_check hNo14 hI hSize f g'
    apply List.mem_filter.mpr
    refine ⟨hRec, ?_⟩
    simp only [Bool.and_eq_true]
    constructor
    · constructor
      · rw [hMasksAt, ← hRows]
        exact hResidual
      · rw [hSizesAt, hMasksAt, ← hRows, ← hEdges]
        exact hGlobal
    · rw [hSizesAt, hMasksAt, ← hRows]
      exact hFeasible

end Erdos151.Order67
