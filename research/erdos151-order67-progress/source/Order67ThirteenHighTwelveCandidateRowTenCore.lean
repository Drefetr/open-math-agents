import Order67ThirteenHighTwelveCandidateRowWindowBounds

import Order67ThirteenHighTwelveIndexedCutCoreDegree

/-! An actual omitted high with five contacts forces the finite ten-core test. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open scoped Classical

theorem packed_core_internal_degree_le {r core : Nat} (hr : r ≤ 13)
    (B : SimpleGraph (Fin r))
    (hCore : ∀ i j : Fin r, (packedMask core i.val).testBit j.val = true ↔ B.Adj i j)
    (i : Fin r) : ((univ : Finset (Fin r)).filter (B.Adj i)).card ≤ pop13 (packedMask core i.val) := by
  rw [pop13_correct,bitCount_eq_card]
  let e : Fin r ↪ Fin 13 := ⟨fun j => ⟨j.val,lt_of_lt_of_le j.isLt hr⟩,
    fun a b h => Fin.ext (congrArg (fun x : Fin 13 => x.val) h)⟩
  have hSub : (((univ : Finset (Fin r)).filter (B.Adj i)).map e) ⊆
      ((univ : Finset (Fin 13)).filter fun j => (packedMask core i.val).testBit j.val = true) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(hCore i j).mpr (mem_filter.mp hj).2⟩
  have hh := card_le_card hSub
  simpa using hh

theorem actual_cut_tenCore {r w core : Nat} (hw : r+w=13)
    (B : SimpleGraph (Fin r)) (m : Fin w → Nat)
    (hCore : ∀ i j : Fin r, (packedMask core i.val).testBit j.val = true ↔ B.Adj i j)
    (hWitness : ∃ z, z ∉ ((univ : Finset (Fin w)).image (insideLabel hw)) ∧
      5 ≤ contacts (indexedCut hw B m) univ z) :
    tenCore r core (List.ofFn m) = true := by
  let S := (univ : Finset (Fin w)).image (insideLabel hw)
  obtain ⟨z,hzS,hzDeg⟩ := hWitness
  have hzO : z ∈ (univ : Finset (Fin 13)) \ S := mem_sdiff.mpr ⟨mem_univ _,hzS⟩
  change z ∈ (univ : Finset (Fin 13)) \ ((univ : Finset (Fin w)).image (insideLabel hw)) at hzO
  rw [indexed_cut_omitted_labels] at hzO
  obtain ⟨i,_,rfl⟩ := mem_image.mp hzO
  rw [indexed_cut_core_total_contacts] at hzDeg
  have hi := packed_core_internal_degree_le (by omega : r ≤ 13) B hCore i
  have hc := cut_columnCount_eq_contacts hw B m i
  unfold tenCore
  apply anyBelow_of_mem i.isLt
  apply decide_eq_true
  omega

#print axioms packed_core_internal_degree_le
#print axioms actual_cut_tenCore
end Erdos151.Order67.RankTwelveSupport
