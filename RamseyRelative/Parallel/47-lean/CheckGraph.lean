import Assembly
import FiniteSearch

/-! Direct reflection on the whole output graph, independent of the row tests. -/

namespace Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Direct

variable {α : Type} [DecidableEq α]

/-- Only a subset larger than the cap needs an internal edge. -/
def checkGraph (d : Enumeration α) (C : Nat) (A : α → α → Bool) : Bool :=
  (d.labels.all fun x => decide (¬ A x x = true)) &&
  (d.labels.all fun x => d.labels.all fun y =>
    decide (A x y = true → A y x = true)) &&
  (d.labels.all fun x => d.labels.all fun y => d.labels.all fun z =>
    decide (A x y = true → A y z = true → A z x = true → False)) &&
  (predicates d).all fun p =>
    let s := d.labels.filter p
    decide (s.length ≤ C) || s.any fun x => s.any fun y => A x y

theorem checkGraph_iff (d : Enumeration α) (C : Nat) (A : α → α → Bool) :
    checkGraph d C A = true ↔ Good d C (fun x y => A x y = true) := by
  simp only [checkGraph, Bool.and_eq_true, true_implies, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, List.any_eq_true, List.mem_filter,
    d.covers, true_and, filter_card]
  constructor
  · rintro ⟨⟨⟨irr, sym⟩, tf⟩, cap⟩
    refine ⟨⟨sym, irr⟩, fun x y z _ _ _ => tf x y z, ?_⟩
    intro S _ ind
    obtain ⟨p, hp, rfl⟩ := predicates_complete d S
    rcases cap p hp with size | ⟨x, hx, y, hy, xy⟩
    · exact size
    · exact False.elim (ind x y hx hy xy)
  · rintro ⟨host, tf, cap⟩
    refine ⟨⟨⟨host.irr, host.symm⟩, fun x y z => tf x y z trivial trivial trivial⟩, ?_⟩
    intro p _
    by_cases edge : ∃ x, p x = true ∧ ∃ y, p y = true ∧ A x y = true
    · exact .inr edge
    · exact .inl (cap _ (fun _ _ => trivial) (fun x y hx hy xy => edge ⟨x, hx, y, hy, xy⟩))

end Erdos151.RamseyRelative.Triple
