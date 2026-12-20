import order67_lean.failure65.Padding
import order67_lean.failure65.DecodeTriple
import order67_lean.failure65.DecodeJay
import order67_lean.failure65.Isolate

/-! Pad to eleven positions so the ten-outside step requires only the
same orientation census as the eleven-outside step. Eleven of the 1,001
codes admit an isolate. After dropping one isolate these give the complete
tripartite base or the subdivided-edge configuration. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

variable {K : Host} {X W : Set67}

/-- Decode the two possible shapes after removing an isolated position. -/
theorem ten_shapes (census : HeadCensus) (h4 : K4Free K) (n : count W = 11)
    (no : ¬ HasHeads K W) {v : V} (wv : W v) (iso : ¬ support K v) :
    (∃ A B C z, TripleBase K (fun i => W i ∧ i ≠ v) A B C z) ∨
    ∃ A B C b c z, Jay K (fun i => W i ∧ i ≠ v) A B C b c z := by
  obtain ⟨code,mem,real⟩ := census K W h4 n no
  rcases isolate_codes mem real ⟨v,wv,iso⟩ with list|rfl
  · exact .inl (decode_triple list real wv iso)
  · exact .inr (decode_jay real wv iso)

/-- No unrestricted colouring hypothesis or degree bound is needed here.
The edge budget enters only for the tripartite case. -/
theorem ten_extension (census : HeadCensus) (h4 : K4Free K) (tf : NoTriangle K X)
    (budget : edges K ≤ 64) (small : count X ≤ 13) (few : count (free K X) ≤ 10) :
    Blue K X := by
  obtain ⟨W,n,cover,out,v,wv,iso⟩ := pad_free (by omega) few
  by_cases heads : HasHeads K W
  · obtain ⟨_,p⟩ := heads
    exact blue_of_rows tf cover p.good (p.rows h4 X)
  have reduced : ∀ i, support K i → ¬ X i → (W i ∧ i ≠ v) :=
    fun i s ni => ⟨cover i s ni,fun e => iso (e ▸ s)⟩
  rcases ten_shapes census h4 n heads wv iso with ⟨_,_,_,_,t⟩ | ⟨_,_,_,_,_,_,j⟩
  · apply Classical.byContradiction
    intro bad
    have := triple_base_cost h4 tf bad reduced t
    rw [padded_edges reduced (fun i h => out i h.1)] at this
    omega
  · exact jay_blue h4 tf reduced small j

end Erdos151.Order67.Failure
