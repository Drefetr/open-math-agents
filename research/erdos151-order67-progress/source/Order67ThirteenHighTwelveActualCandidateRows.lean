import Order67ThirteenHighTwelveCandidateRowTenCore

import Order67ThirteenHighTwelveMaskAllowedFromGraph

import Order67ThirteenHighTwelveSmallCutOriginal

/-! Every genuinely possible sorted cut satisfies the finite candidate predicate. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open scoped Classical

theorem actual_cut_candidate_rows {r w core : Nat} (hw : r+w=13)
    (B : SimpleGraph (Fin r)) (m : Fin w → Nat)
    (hm : Monotone m) (hb : ∀ j, m j < 2^r)
    (hCore : ∀ i j : Fin r, (packedMask core i.val).testBit j.val = true ↔ B.Adj i j)
    (hp : CutPossible hw B m) : CandidateRows r core (List.ofFn m) := by
  let F := indexedCut hw B m
  let S := selectedCut hw
  change AtlasTriangleFree F ∧ ∃ grade : Fin 13 → Nat, _ at hp
  obtain ⟨hTri,grade,hgrade,hten,hselected,htwo,hwindow⟩ := hp
  obtain ⟨hWin,hLeaf,_,_,hWitness⟩ :=
    initial_window_pruning F S grade hgrade hten hselected htwo
      (fun cap hcap => ⟨(hwindow cap hcap).1,(hwindow cap hcap).2.1⟩)
  have hcap : ∀ j, contacts F univ (insideLabel hw j) ≤ 4 := by
    intro j
    exact (hselected (insideLabel hw j) (mem_image.mpr ⟨j,mem_univ _,rfl⟩)).2
  have hBounds := candidate_rows_actual_window_bounds hw B m hb (initialSelectedCap F S) hWin hLeaf
  have hTen := actual_cut_tenCore hw B m hCore hWitness
  refine ⟨by simp; omega, hm.sortedLE_ofFn.pairwise, ?_, hBounds.1, hBounds.2, hTen⟩
  intro v hv
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  exact ⟨hb j, actual_cut_row_maskAllowed hw B m hb hTri hCore hcap j⟩

#print axioms actual_cut_candidate_rows
end Erdos151.Order67.RankTwelveSupport
