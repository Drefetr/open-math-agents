import Order67ThirteenHighTwelvePackedLookup
import Order67ThirteenHighTwelvePackedCutBridge

/-! Recover every sorted row from its five-bit encoding before applying a trace certificate. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

theorem packedMask_cons_zero (v : ℕ) (vs : List ℕ) (hv : v < 32) :
    packedMask (packMasks (v::vs)) 0 = v := by
  simp [packedMask,packMasks,Nat.add_mod,Nat.mod_eq_of_lt hv]

theorem packedMask_cons_succ (v : ℕ) (vs : List ℕ) (i : ℕ) (hv : v < 32) :
    packedMask (packMasks (v::vs)) (i+1) = packedMask (packMasks vs) i := by
  have hs : (v+32*packMasks vs) >>> 5 = packMasks vs := by
    rw [Nat.shiftRight_eq_div_pow]
    change (v+32*packMasks vs)/32 = _
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hv,zero_add]
  simp only [packedMask,packMasks,show 5*(i+1)=5+5*i by omega,Nat.shiftRight_add,hs]

theorem packedMask_get (vs : List ℕ) (h : ∀ v ∈ vs, v < 32) (j : Fin vs.length) :
    packedMask (packMasks vs) j = vs[j.val] := by
  induction vs with
  | nil => exact Fin.elim0 j
  | cons v vs ih =>
    have hv := h v (by simp)
    refine Fin.cases (by simpa using packedMask_cons_zero v vs hv) (fun i => ?_) j
    change packedMask (packMasks (v::vs)) (i.val+1) = vs[i.val]
    rw [packedMask_cons_succ v vs i hv]
    exact ih (fun y hy => h y (by simp [hy])) i

theorem packed_ofFn_row {w : ℕ} (m : Fin w → ℕ) (h : ∀ j, m j < 32) (j : Fin w) :
    packedMask (packMasks (List.ofFn m)) j = m j := by
  have hb : ∀ v ∈ List.ofFn m, v < 32 := by
    intro v hv
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hv
    exact h k
  simpa using packedMask_get _ hb (⟨j.val,by simp [j.isLt]⟩ : Fin (List.ofFn m).length)

theorem cut_impossible_of_packed_coverage {r w : ℕ} {hw : r+w=13} (hr : r ≤ 5)
    {B : SimpleGraph (Fin r)} {m : Fin w → ℕ} {core : ℕ}
    (hB : ∀ i j, (packedMask core i.val).testBit j.val = true ↔ B.Adj i j)
    (hRows : CandidateRows r core (List.ofFn m))
    (hCover : ∀ rows, CandidateRows r core rows → ∃ p, packedCutCheck r core (packMasks rows) p = true) :
    ¬ CutPossible hw B m := by
  obtain ⟨p,hp⟩ := hCover _ hRows
  have hm (j : Fin w) : m j < 32 := by
    have hh := (hRows.2.2.1 _ (List.mem_ofFn.mpr ⟨j,rfl⟩)).1
    exact hh.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  exact not_cut_possible_of_packed_check hB (fun j => (packed_ofFn_row m hm j).symm) hp

#print axioms cut_impossible_of_packed_coverage
end Erdos151.Order67.RankTwelveSupport
