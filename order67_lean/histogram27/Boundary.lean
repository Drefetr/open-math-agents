import order67_lean.histogram27.Histogram

namespace Erdos151.Order67.Weighted27
open Reduction Exterior41

theorem survivor_cost : survivor.size = 40 ∧ survivor.cost = 101 ∧
    singletonRow.size = 5 ∧ singletonRow.cost = 9 := by decide

theorem bad_six : ¬ Allowed 0 0 ⟨0,1,4,1⟩ := by simp [Allowed,Row.size,Row.cheap]

/-- The first exclusion really matters. Deleting it would retain this
other starting population, at the full budget of 101. -/
theorem missing_exclusion : Start ⟨0,3,13,24⟩ ∧
    blocked outer ⟨0,3,13,24⟩ = true ∧ blocked outer.tail ⟨0,3,13,24⟩ = false := by
  decide +kernel

theorem singleton_gap : ¬ (13 + (singletonRow.size : Int) ≤ (singletonRow.cost : Int)) :=
  by decide

namespace Boundary

/-- A triangle on labels 0,1,2. The retained colour omits 0--1. -/
def triangle : Host where
  adj x y := x.val < 3 ∧ y.val < 3 ∧ x ≠ y
  symm := fun h => ⟨h.2.1,h.1,Ne.symm h.2.2⟩
  loopless := fun _ h => h.2.2 rfl

def tint (x y : V) : Bool := x == 2 || y == 2
def allV : Set67 := fun _ => True

theorem good : Good (inherited triangle allV) tint := by
  constructor
  · intro i j
    simp [tint,Bool.or_comm]
  · intro i j k ij jk ki eq
    have a : i.val < 3 ∧ j.val < 3 ∧ i ≠ j := ij.1.1
    have b : j.val < 3 ∧ k.val < 3 ∧ j ≠ k := jk.1.1
    have c : k.val < 3 ∧ i.val < 3 ∧ k ≠ i := ki.1.1
    have h : i = 2 ∨ j = 2 ∨ k = 2 := by
      have ab : i.val ≠ j.val := fun e => a.2.2 (Fin.ext e)
      have bc : j.val ≠ k.val := fun e => b.2.2 (Fin.ext e)
      have ca : k.val ≠ i.val := fun e => c.2.2 (Fin.ext e)
      have u : i.val = 2 ∨ j.val = 2 ∨ k.val = 2 := by omega
      exact u.imp Fin.ext (Or.imp Fin.ext Fin.ext)
    have ab := a.2.2
    have bc := b.2.2
    have ca := c.2.2
    rcases h with rfl|rfl|rfl <;> simp [tint] at eq <;> grind

theorem ambient_strict :
    count (nbr (comparison triangle allV tint good) allV 0) <
      count (nbr triangle allV 0) := by
  apply count_lt (v := (1 : V))
  · exact fun _ e => ⟨e.1,e.2.2.2.elim (fun b => b.1) (fun m => m.1.1)⟩
  · exact ⟨trivial,by decide,by decide,by decide⟩
  · intro e
    rcases e.2.2.2 with b|m
    · exact b.2 ⟨2,⟨by decide,by decide,by decide⟩,⟨by decide,by decide,by decide⟩⟩
    · exact Bool.false_ne_true m.2

end Boundary
end Erdos151.Order67.Weighted27
