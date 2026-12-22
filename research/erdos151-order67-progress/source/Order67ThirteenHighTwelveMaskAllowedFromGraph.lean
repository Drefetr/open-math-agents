import Order67ThirteenHighTwelveSmallMaskPopcount

import Order67ThirteenHighTwelveCutRowTriangleFree

import Order67ThirteenHighTwelveCutEnumeration

/-! Original cut hypotheses imply each row passes the finite mask check. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open scoped Classical

private theorem anyBelow_false_of_all (f : Nat → Bool) (n : Nat)
    (h : ∀ k < n, f k = false) : anyBelow f n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev : ∀ k < n, f k = false := fun k hk => h k (by omega)
    simp [anyBelow,h n (by omega),ih hprev]

theorem actual_cut_row_maskAllowed {r w core : Nat} (hw : r+w=13)
    (B : SimpleGraph (Fin r)) (m : Fin w → Nat) (hb : ∀ j, m j < 2^r)
    (hTri : AtlasTriangleFree (indexedCut hw B m))
    (hCore : ∀ i j : Fin r, (packedMask core i.val).testBit j.val = true ↔ B.Adj i j)
    (hcap : ∀ j, contacts (indexedCut hw B m) univ (insideLabel hw j) ≤ 4)
    (j : Fin w) : maskAllowed r core (m j) = true := by
  have hpop : pop13 (m j) ≤ 4 := by
    rw [indexed_cut_row_pop13 hw B m hb j]
    exact hcap j
  have hnone : anyBelow (fun i => (m j).testBit i && decide ((packedMask core i &&& m j) ≠ 0)) r = false := by
    apply anyBelow_false_of_all
    intro i hi
    by_cases hiBit : (m j).testBit i = true
    · have hAnd : (packedMask core i &&& m j) = 0 := by
        by_contra hn
        obtain ⟨k,hk⟩ := Nat.exists_testBit_of_ne_zero hn
        have hboth : (packedMask core i).testBit k = true ∧ (m j).testBit k = true := by
          simpa [Nat.testBit_and, Bool.and_eq_true] using hk
        have hkR : k < r := by
          by_contra hkn
          have hp : 2^r ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hb j) hp)
          rw [hf] at hboth
          simp at hboth
        have hEdge : B.Adj ⟨i,hi⟩ ⟨k,hkR⟩ := (hCore _ _).mp hboth.1
        exact indexed_cut_row_mask_independent hw B m hTri j _ _ hEdge ⟨hiBit,hboth.2⟩
      simp [hiBit,hAnd]
    · have hf : (m j).testBit i = false := Bool.eq_false_iff.mpr hiBit
      simp [hf]
  simp only [decide_not] at hnone
  simp [maskAllowed,hpop,hnone]

#print axioms actual_cut_row_maskAllowed
end Erdos151.Order67.RankTwelveSupport
