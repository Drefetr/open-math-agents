import Order67ElevenAnchorGlobalFeasibleRecords
import Order67ElevenAnchorResidualCheckPhysical

/-! Include residual-only replacements in the finite candidate list. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenCompleteRecordCandidates {z : Nat} (rows : Fin z → Nat) (edges : Nat)
    (sizes : List Nat) : List (List (Nat × Nat)) :=
  (elevenSortedAnchorRecords rows 0 sizes).filter fun records =>
    elevenResidualReplacementCheck rows (fun k => (elevenRecordAt records k).2) &&
      elevenGlobalCandidateCheck rows edges (fun k => (elevenRecordAt records k).1)
        (fun k => (elevenRecordAt records k).2) &&
      elevenGlobalLocalFeasibleCheck rows (fun k => (elevenRecordAt records k).1)
        (fun k => (elevenRecordAt records k).2)

open Classical in
theorem eleven_anchor_atlas_complete_record_mem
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
      records ∈ elevenCompleteRecordCandidates (elevenAtlasResidualRow (z := z) code) edges
        (records.map Prod.fst) := by
  obtain ⟨g', hRecords⟩ := eleven_anchor_atlas_global_feasible_record_mem
    hG hNo14 hI hLocal hSize f g code hAdj hEdges
  refine ⟨g', ?_⟩
  let records := List.ofFn fun k : Fin 11 =>
    ((privateGroup (G := G) I (g' k).1).card, elevenAnchorLinkMask f (g' k).1)
  have hCheck := eleven_anchor_actual_residual_replacement_check hNo14 hI hSize f g'
  have hRows := eleven_anchor_atlas_rows_eq f code hAdj
  have hMasks : (fun k => (elevenRecordAt records k).2) = fun k => elevenAnchorLinkMask f (g' k).1 := by
    funext k
    fin_cases k <;> simp [records, elevenRecordAt]
  have hResidual : elevenResidualReplacementCheck (elevenAtlasResidualRow (z := z) code)
      (fun k => (elevenRecordAt records k).2) = true := by
    rw [hMasks, ← hRows]
    exact hCheck
  have ⟨hBase, hFeasible⟩ := List.mem_filter.mp hRecords
  have ⟨hSorted, hGlobal⟩ := List.mem_filter.mp hBase
  apply List.mem_filter.mpr
  refine ⟨hSorted, ?_⟩
  simp only [Bool.and_eq_true]
  exact ⟨⟨hResidual, hGlobal⟩, hFeasible⟩

end Erdos151.Order67
