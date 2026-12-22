import Order67ZeroMarkDegreeFiveCommonLow
import Order67ZeroMarkDegreeFiveCycleExclusion
import Order67ZeroMarkDegreeFiveCycleRows
import Order67ZeroMarkDegreeFiveMask0712
import Order67ZeroMarkDegreeFiveSourceZeroMask
import Order67SoleIsolateDegreeFiveFirst

/-! Ambient graph exclusion of the first symbolic zero-mark degree-five label. -/

namespace Erdos151.Order67

open Finset SimpleGraph Std.Sat

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

private theorem zero_mark_h5_mask_label_cover (i : Fin 14) :
    i ∈ ({0, 7, 12} : Finset (Fin 14)) ∨
    i ∈ ({8, 9, 10, 11} : Finset (Fin 14)) ∨
    i ∈ zeroMarkH5Label.neighbors 0 ∨ i ∈ zeroMarkH5Label.neighbors 7 ∨
    i ∈ zeroMarkH5Label.neighbors 12 := by
  fin_cases i <;> decide

/-- Any low bare to labels 0 and 7 must hit a cycle high or have the exact
mask `{0,7,12}`. Both possibilities violate checked terminal budgets. -/
theorem zero_mark_h5_no_shared_low_zero_seven (h : ZeroMarkH5Ambient G e) {l : Fin n}
    (hl : l ∉ univ.map e) (hBare0 : Bare G (e 0) l) (hBare7 : Bare G (e 7) l) : False := by
  classical
  let H := (univ : Finset (Fin 14)).map e
  let M := bareHighMask G H l
  have hMaskOf (i : Fin 14) (hBare : Bare G (e i) l) : e i ∈ M :=
    mem_bareHighMask.mpr ⟨mem_map.mpr ⟨i, mem_univ _, rfl⟩,
      ⟨hBare.1.symm, fun ⟨v, hv1, hv2⟩ => hBare.2 ⟨v, hv2, hv1⟩⟩⟩
  have hZero : e 0 ∈ M := hMaskOf 0 hBare0
  have hSeven : e 7 ∈ M := hMaskOf 7 hBare7
  have hNoCycle (q : Fin 14) (hq : q ∈ ({8, 9, 10, 11} : Finset (Fin 14))) : e q ∉ M := by
    intro hContact
    obtain ⟨K, hInd, _, hChain, hGain, hRows, _⟩ := zero_mark_h5_cycle_saturated_terminal h q hq
    have hNew := (enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain).2.2
    rw [inter_eq_left.mpr hNew] at hRows
    have hEntrants : K \ bareNeighborhood G (e q) = {e 0, e 1, e 5, e 12} ∨
        K \ bareNeighborhood G (e q) = {e 6, e 7, e 12, e 13} := by
      simpa only [zeroMarkH5CycleEntrantsA, zeroMarkH5CycleEntrantsB, map_insert, map_singleton]
        using hRows
    exact zero_mark_h5_shared_low_excludes_cycle_contact h hq hInd hChain hGain
      hEntrants hl hContact hZero hSeven
  obtain ⟨i, hi, hBarei⟩ := zero_mark_h5_source0_common_low_hits_entrant h l hl hBare0 hBare7
  have hUnion : ({8, 9, 10, 11, 12} : Finset (Fin 14)) =
      insert 12 {8, 9, 10, 11} := by decide
  rw [hUnion, mem_insert] at hi
  have hTwelve : e 12 ∈ M := by
    rcases hi with rfl | hi
    · exact hMaskOf 12 hBarei
    · exact (hNoCycle i hi (hMaskOf i hBarei)).elim
  have hNoNeighbor (i j : Fin 14) (hi : e i ∈ M) (hj : j ∈ zeroMarkH5Label.neighbors i) :
      e j ∉ M := by
    intro hHit
    exact (ordinary_nonadjacent_of_common_bare_neighbor (mem_bareHighMask.mp hi).2
      (mem_bareHighMask.mp hHit).2) ((h.bare i j).mp hj).1
  have hExact : M = ({0, 7, 12} : Finset (Fin 14)).map e := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨j, _, rfl⟩ := mem_map.mp (mem_bareHighMask.mp hz).1
      rcases zero_mark_h5_mask_label_cover j with hAllowed | hC | hN0 | hN7 | hN12
      · exact mem_map.mpr ⟨j, hAllowed, rfl⟩
      · exact (hNoCycle j hC hz).elim
      · exact (hNoNeighbor 0 j hZero hN0 hz).elim
      · exact (hNoNeighbor 7 j hSeven hN7 hz).elim
      · exact (hNoNeighbor 12 j hTwelve hN12 hz).elim
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hz
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact hZero
      · exact hSeven
      · exact hTwelve
  exact zero_mark_h5_no_mask0712 h hl hExact

/-- The two units record whether a physical low is bare to labels 0 and 7.
The common-low lemma supplies the positive unit, and the terminal budgets
supply the negative unit under the same assignment. -/
theorem zero_mark_h5_first_formula_sat (h : ZeroMarkH5Ambient G e) :
    ∃ assignment : Nat → Bool, degreeFiveFirstCNF.Sat assignment := by
  classical
  let present : Prop := ∃ l : Fin n, l ∉ univ.map e ∧ Bare G (e 0) l ∧ Bare G (e 7) l
  have hPresent : present := zero_mark_h5_common_low_zero_seven h
  have hAbsent : ¬ present := by
    rintro ⟨l, hl, h0, h7⟩
    exact zero_mark_h5_no_shared_low_zero_seven h hl h0 h7
  refine ⟨fun _ => decide present, ?_⟩
  have ht : decide present = true := decide_eq_true hPresent
  have hf : decide present = false := decide_eq_false hAbsent
  unfold CNF.Sat CNF.eval
  rw [Array.all_eq_true_iff_forall_mem]
  intro clause hClause
  simp [degreeFiveFirstCNF] at hClause
  rcases hClause with rfl | rfl
  · simp [CNF.Clause.eval, ht]
  · simp [CNF.Clause.eval, hf]

/-- The full graph-to-formula-to-contradiction theorem for the first
symbolic zero-mark degree-five graph. -/
theorem zero_mark_h5_first_label_excluded (h : ZeroMarkH5Ambient G e) : False := by
  obtain ⟨assignment, hSat⟩ := zero_mark_h5_first_formula_sat h
  exact degreeFiveFirstCNF_unsat assignment hSat

end Erdos151.Order67
