import Obstruction

/-!
Second proof via the lower trace in Components/Capacity.lean.
Only this route uses an outside independence cap.
-/

namespace Erdos151.RamseyRelative.Direct
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components Site

variable {α : Type} {J : α → α → Prop} {d : Enumeration α}
    {P Q L X X' : α → Prop} {R : Rows α} {C k : Nat}

/-- The neighbours of v are precisely the independent four-set x,z,u,w. -/
theorem lower_hit (h : Fits d J P C R) :
    Hits J d.card (C - 3) (outside P (R x) (R z)) (BothRows (R u) (R w)) := by
  intro I iz ii n
  apply Classical.byContradiction
  intro miss
  have avoid : Avoids R (Adj v) I := by
    intro s vs i hi ri
    cases s with
    | x => exact (iz i hi).2.1 ri
    | z => exact (iz i hi).2.2 ri
    | u => exact miss ⟨i, hi, Or.inl ri⟩
    | w => exact miss ⟨i, hi, Or.inr ri⟩
    | y | v | t => contradiction
  have bnd := h.occ _ I (neighbours_independent v) (fun i hi => (iz i hi).1) ii avoid
  change degree v + d.card I ≤ C at bnd
  rw [degree_v, n] at bnd
  omega

/-- Specialise the original missed-trace lemma with the actual union U ∪ W.
Here k = C - 3, and the second witness family is specified on all of L. -/
theorem lower_trace_obstruction
    (cap : Capped J d.card k (outside P X X'))
    (pins : Witnesses J d.card (k + 2) P (outside P X X') Q (fun _ => False))
    (rest : Witnesses J d.card (k + 2) P (outside P X X') L (Excluded J Q))
    (size : d.card L = 2 * k) : ¬ Extension d J P (k + 3) X X' := by
  rintro ⟨R, rfl, rfl, sub, tf, bound⟩
  have h := fits_of_graph sub tf bound
  have yz : Inside (R y) (outside P (R x) (R z)) :=
    fun i yi => rows_outside h i (Or.inl yi)
  have vz : Inside (R v) (outside P (R x) (R z)) :=
    fun i vi => rows_outside h i (Or.inr vi)
  have disjoint : Apart (R v) (BothRows (R u) (R w)) :=
    fun i vi hi => hi.elim (h.legal.sep v u rfl i vi) (h.legal.sep v w rfl i vi)
  have top := pair_hits_tops h
  have low := lower_hit h
  rw [show k + 3 - 1 = k + 2 by omega] at top
  rw [show k + 3 - 3 = k by omega] at low
  exact lower_obstruction d.mono d.union_le cap pins rest size
    (h.legal.free y) (h.legal.free v) yz vz top disjoint low

end Erdos151.RamseyRelative.Direct
