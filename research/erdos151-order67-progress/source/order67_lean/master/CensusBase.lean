import order67_lean.master.CensusLevel
import order67_lean.master.Level01Data

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27
open scoped Classical

theorem census02 : Census 2 (childList01.map toRows) := by
  intro X hXsat hXcap
  let z0 : Fin 2 := ⟨0, by decide⟩
  let z1 : Fin 2 := ⟨1, by decide⟩
  have hz01 : z0 ≠ z1 := by
    intro e
    have := congrArg Fin.val e
    simp [z0, z1] at this
  have h01 : X.adj z0 z1 := by
    by_cases h : X.adj z0 z1
    · exact h
    · exfalso
      let Y := addEdgeGraph X z0 z1 hz01
      have hkY : K4Free Y := by
        intro v a b c _ _ _ t
        by_cases hab : a = b
        · subst b; exact Y.loopless a t.1
        · by_cases hac : a = c
          · subst c; exact Y.loopless a t.2.2
          · have hbc : b = c := by
              apply Fin.ext
              have ha := a.isLt
              have hb := b.isLt
              have hc := c.isLt
              omega
            subst c
            exact Y.loopless b t.2.1
      have sub := hXsat.2 Y hkY (fun _ _ e => Or.inl e)
      have eY : Y.adj z0 z1 := Or.inr (Or.inl ⟨rfl,rfl⟩)
      exact h (sub eY)
  refine ⟨toRows 0x10002, ?_, ⟨⟨fun i => i, ?_, ?_, ?_⟩⟩⟩
  · apply List.mem_map.mpr
    exact ⟨0x10002, by simp [childList01], rfl⟩
  · intro i j e; exact e
  · intro j; exact ⟨j, rfl⟩
  · intro i j hij
    have hne : i ≠ j := by
      intro e; subst j; exact X.loopless i hij
    have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
    have hj : j.val = 0 ∨ j.val = 1 := by have := j.isLt; omega
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exfalso; exact hne (Fin.ext (by omega))
    · have hrow : (row (toRows (0x10002 : Nat)) i.val).testBit j.val = true := by
        rw [show i.val = 0 by omega, show j.val = 1 by omega]
        decide
      exact hrow
    · have hij' : X.adj z1 z0 := by
        have : i = z1 := Fin.ext (by omega)
        have : j = z0 := Fin.ext (by omega)
        subst i; subst j; exact X.symm h01
      have hrow : (row (toRows (0x10002 : Nat)) i.val).testBit j.val = true := by
        rw [show i.val = 1 by omega, show j.val = 0 by omega]
        decide
      exact hrow
    · exfalso; exact hne (Fin.ext (by omega))

end Erdos151.Order67.Master.Region14
