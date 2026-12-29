import Variants

/-! Pointwise tests for a fixed order of the two anchors after deleting xv. -/
namespace Erdos151.RamseyRelative.Repair
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct hiding graph independent_iff Occupation cap_iff Legal triangle_iff
open Site

variable {α : Type}

def freeRows (X X' Y U V W T : α → Prop) : Rows α
  | x => X
  | y => Y
  | z => X'
  | u => U
  | v => V
  | w => W
  | t => T

/-- Only traces satisfying the filter have to meet the indicated row. -/
def FilterHits (d : Enumeration α) (J : α → α → Prop) (k : Nat) (P : α → Prop)
    (filter : (α → Prop) → Prop) (A : α → Prop) : Prop :=
  ∀ I, Inside I P → Independent J I → d.card I = k → filter I → ∃ i, I i ∧ A i

/-- All tests avoiding v, given the anchor guarantees. K is BothRows U W. -/
structure Preliminary (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) (X X' Y U W T : α → Prop) : Prop where
  subY : Inside Y (outside P X X')
  subU : Inside U P
  subW : Inside W P
  subT : Inside T P
  indY : Independent J Y
  indU : Independent J U
  indW : Independent J W
  indT : Independent J T
  offT : Apart T (BothRows (BothRows U W) Y)
  topU : FilterHits d J (C - 1) P (fun I => Apart I Y) U
  topW : FilterHits d J (C - 1) P (fun I => Apart I Y) W
  topK : Hits J d.card (C - 1) P (BothRows U W)
  nearK : FilterHits d J (C - 2) P
    (fun I => Apart I X ∨ Apart I X' ∨ Apart I Y) (BothRows U W)
  lowerK : Hits J d.card (C - 3) (outside P X X') (BothRows U W)

/-- No separation from X, Y or T is required. -/
structure LastRow (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) (X X' Y U V W T : α → Prop) : Prop where
  subV : Inside V (outside P X' (BothRows U W))
  indV : Independent J V
  topV : FilterHits d J (C - 1) P (fun I => Apart I Y ∨ Apart I T) V
  nearV : FilterHits d J (C - 2) P (fun I => Apart I (BothRows X T)) V

end Erdos151.RamseyRelative.Repair
