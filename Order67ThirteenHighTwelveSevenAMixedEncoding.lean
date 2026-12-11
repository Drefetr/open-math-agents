import Order67ThirteenHighTwelveSevenAMixedExteriorCheck

/-! The fifteen-bit graph code and six-bit supports cover every labelled six-vertex exterior. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset

theorem exists_fin_bit_pattern (n : ℕ) (f : Fin n → Bool) :
    ∃ x : Fin (2 ^ n), ∀ i : Fin n, x.val.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0, fun i => i.elim0⟩
  | succ n ih =>
      obtain ⟨x, hx⟩ := ih (fun i => f i.succ)
      refine ⟨⟨Nat.bit (f 0) x.val, Nat.bit_lt_two_pow_succ_iff.mpr x.isLt⟩, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Nat.testBit_bit_zero (f 0) x.val
      · exact (Nat.testBit_bit_succ j.val (f 0) x.val).trans (hx j)

theorem seven_a_mixed_mask_covers (S : Finset (Fin 6)) : ∃ m, sevenAMixedMask m = S := by
  obtain ⟨m, hm⟩ := exists_fin_bit_pattern 6 (fun i => decide (i ∈ S))
  refine ⟨m, ?_⟩
  ext i
  simp [sevenAMixedMask, hm i]

theorem sevenAMixedEdgeIndex_symm (u v : Fin 6) : sevenAMixedEdgeIndex u v = sevenAMixedEdgeIndex v u := by
  fin_cases u <;> fin_cases v <;> decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
theorem sevenAMixedEdgeIndex_inj :
    ∀ u v x y, u < v → x < y → sevenAMixedEdgeIndex u v = sevenAMixedEdgeIndex x y → u = x ∧ v = y := by
  decide +kernel

open Classical in
theorem seven_a_mixed_graph_code (rel : Fin 6 → Fin 6 → Prop)
    (hSym : ∀ ⦃u v⦄, rel u v → rel v u) (hIrr : ∀ u, ¬ rel u u) :
    ∃ g : Fin 32768, ∀ u v, sevenAMixedEdge g u v = true ↔ rel u v := by
  let p (i : Fin 15) := ∃ u v, u < v ∧ sevenAMixedEdgeIndex u v = i ∧ rel u v
  obtain ⟨g, hg⟩ := exists_fin_bit_pattern 15 (fun i => decide (p i))
  refine ⟨g, ?_⟩
  have hMain (u v : Fin 6) (huv : u < v) : p (sevenAMixedEdgeIndex u v) ↔ rel u v := by
    constructor
    · rintro ⟨x, y, hxy, h, hr⟩
      obtain ⟨rfl, rfl⟩ := sevenAMixedEdgeIndex_inj x y u v hxy huv h
      exact hr
    · exact fun h => ⟨u, v, huv, rfl, h⟩
  intro u v
  rcases lt_trichotomy u v with h | rfl | h
  · simp [sevenAMixedEdge, h.ne, hg, hMain u v h]
  · simp [sevenAMixedEdge, hIrr u]
  · simp [sevenAMixedEdge, h.ne.symm, hg, sevenAMixedEdgeIndex_symm u v, hMain v u h]
    exact ⟨fun h => hSym h, fun h => hSym h⟩

#print axioms seven_a_mixed_graph_code
end Erdos151.Order67.RankTwelveCrossing
