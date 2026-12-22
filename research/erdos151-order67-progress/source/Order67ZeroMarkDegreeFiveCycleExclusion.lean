import Order67ZeroMarkDegreeFiveCycleMask
import Order67ZeroMarkDegreeFiveSymmetry

/-! Exclude a cycle contact in the first zero-mark degree-five low mask. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

/-- A cycle high in the common-low mask at 0 and 7 forces label 12 into
that mask. The opposite zero-excess terminal then receives three hits. -/
theorem zero_mark_h5_shared_low_excludes_cycle_contact
    (h : ZeroMarkH5Ambient G e) {q : Fin 14} {K : Finset (Fin n)} {l : Fin n}
    (hCycle : q ∈ ({8, 9, 10, 11} : Finset (Fin 14)))
    (hInd : G.IsIndepSet K)
    (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e q)) K 2)
    (hGain : (K ∩ univ.map e).card =
      (bareNeighborhood G (e q) ∩ univ.map e).card + 4)
    (hEntrants : K \ bareNeighborhood G (e q) = {e 0, e 1, e 5, e 12} ∨
      K \ bareNeighborhood G (e q) = {e 6, e 7, e 12, e 13})
    (hl : l ∉ univ.map e)
    (hq : e q ∈ bareHighMask G (univ.map e) l)
    (hZero : e 0 ∈ bareHighMask G (univ.map e) l)
    (hSeven : e 7 ∈ bareHighMask G (univ.map e) l) : False := by
  classical
  let H := (univ : Finset (Fin 14)).map e
  let M := bareHighMask G H l
  have hTwelve : e 12 ∈ M :=
    zero_mark_h5_cycle_terminal_adds_twelve h hInd hChain hGain hEntrants hl hq hZero hSeven
  have hCharge {L : Finset (Fin n)} (T : Finset (Fin 14)) (hI : G.IsIndepSet L)
      (hFloor : (∑ z ∈ (univ \ H) \ L, (bareContacts G L z - 2)) = 0)
      (hCard : 3 ≤ T.card) (hSupport : T ⊆ highLabels e L)
      (hMask : ∀ j ∈ T, e j ∈ M) : False := by
    refine zero_omitted_low_excess_excludes_three_mask_contacts (T := T.map e)
      hI hFloor hl ?_ ?_ ?_
    · rw [← highLabels_map e L]
      exact map_subset_map.mpr hSupport
    · intro w hw
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hw
      exact hMask j hj
    · rw [card_map]
      exact hCard
  have hLabelHits (a : Fin 14) (ha : e a ∈ M) (i : Fin 14)
      (hi : i ∈ ({a, q, 12} : Finset (Fin 14))) : e i ∈ M := by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact ha
    · exact hq
    · exact hTwelve
  have hViaNine (hSide : q = 8 ∨ q = 10) : False := by
    obtain ⟨L, _, hI, _, _, hRows, hFloor⟩ := zero_mark_h5_source9_terminal h
    rcases hRows with ⟨_, hSupport⟩ | ⟨_, hSupport⟩
    · refine hCharge {0, q, 12} hI hFloor ?_ ?_ (hLabelHits 0 hZero)
      · rcases hSide with rfl | rfl <;> decide
      · rw [hSupport]
        rcases hSide with rfl | rfl <;> decide
    · refine hCharge {7, q, 12} hI hFloor ?_ ?_ (hLabelHits 7 hSeven)
      · rcases hSide with rfl | rfl <;> decide
      · rw [hSupport]
        rcases hSide with rfl | rfl <;> decide
  have hViaEight (hSide : q = 9 ∨ q = 11) : False := by
    obtain ⟨L, _, hI, _, _, hRows, hFloor⟩ := zero_mark_h5_source8_terminal h
    rcases hRows with ⟨_, hSupport⟩ | ⟨_, hSupport⟩
    · refine hCharge {0, q, 12} hI hFloor ?_ ?_ (hLabelHits 0 hZero)
      · rcases hSide with rfl | rfl <;> decide
      · rw [hSupport]
        rcases hSide with rfl | rfl <;> decide
    · refine hCharge {7, q, 12} hI hFloor ?_ ?_ (hLabelHits 7 hSeven)
      · rcases hSide with rfl | rfl <;> decide
      · rw [hSupport]
        rcases hSide with rfl | rfl <;> decide
  simp only [mem_insert, mem_singleton] at hCycle
  rcases hCycle with h8 | h9 | h10 | h11
  · exact hViaNine (Or.inl h8)
  · exact hViaEight (Or.inl h9)
  · exact hViaNine (Or.inr h10)
  · exact hViaEight (Or.inr h11)

end Erdos151.Order67
