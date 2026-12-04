import Order67ElevenAnchorGlobalRecordsPhysical
import Order67ElevenAnchorGlobalFeasible

/-! A global candidate also has a feasible private tuple at every anchor. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenGlobalFeasibleRecordCandidates {z : Nat} (rows : Fin z → Nat) (edges : Nat)
    (sizes : List Nat) : List (List (Nat × Nat)) :=
  (elevenGlobalRecordCandidates rows edges sizes).filter fun records =>
    elevenGlobalLocalFeasibleCheck rows
      (fun k => (elevenRecordAt records k).1)
      (fun k => (elevenRecordAt records k).2)

open Classical in
theorem eleven_anchor_atlas_global_feasible_record_mem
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
      records ∈ elevenGlobalFeasibleRecordCandidates (elevenAtlasResidualRow (z := z) code) edges
        (records.map Prod.fst) := by
  obtain ⟨g', hRecords⟩ := eleven_anchor_atlas_global_record_mem
    hG hNo14 hI hLocal hSize f g code hAdj hEdges
  refine ⟨g', ?_⟩
  let records := List.ofFn fun k : Fin 11 =>
    ((privateGroup (G := G) I (g' k).1).card, elevenAnchorLinkMask f (g' k).1)
  let P := fun k : Fin 11 => privateGroup (G := G) I (g' k).1
  let e : ∀ k : Fin 11, Fin ((P k).card) ≃ (P k : Set (Fin 67)) := fun k =>
    (Fintype.equivFinOfCardEq (by simp)).symm
  have hGlobal := eleven_anchor_actual_local_feasible_check hG hNo14 hI hSize f g' e
  have hRows := eleven_anchor_atlas_rows_eq f code hAdj
  have hSizes : (fun k => (elevenRecordAt records k).1) = fun k => (P k).card := by
    funext k
    fin_cases k <;> simp [records, elevenRecordAt, P]
  have hMasks : (fun k => (elevenRecordAt records k).2) = fun k => elevenAnchorLinkMask f (g' k).1 := by
    funext k
    fin_cases k <;> simp [records, elevenRecordAt]
  apply List.mem_filter.mpr
  refine ⟨hRecords, ?_⟩
  change elevenGlobalLocalFeasibleCheck (elevenAtlasResidualRow code)
    (fun k => (elevenRecordAt records k).1) (fun k => (elevenRecordAt records k).2) = true
  rw [hSizes, hMasks, ← hRows]
  exact hGlobal

end Erdos151.Order67
