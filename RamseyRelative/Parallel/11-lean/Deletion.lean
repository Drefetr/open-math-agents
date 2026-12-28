import Obstruction

/-!
A deletion removes a single incidence, possibly at a label still covered
by the other anchor. Only a formerly exclusive contact can enlarge Z.
-/

namespace Erdos151.RamseyRelative.Direct
open Erdos151.RamseyRelative.DegreeThree

variable {α : Type} {J : α → α → Prop} {d : Enumeration α}
    {P A A' X X' : α → Prop} {C : Nat}

def dropAt (A : α → Prop) (a : α) (i : α) : Prop := A i ∧ i ≠ a

inductive Edit (A A' : α → Prop) : (α → Prop) → (α → Prop) → Prop where
  | keep : Edit A A' A A'
  | left (a : α) : A a → Edit A A' (dropAt A a) A'
  | right (a : α) : A' a → Edit A A' A (dropAt A' a)

def Exclusive (A A' : α → Prop) (i : α) : Prop :=
  (A i ∧ ¬ A' i) ∨ (A' i ∧ ¬ A i)

theorem outside_edit (edit : Edit A A' X X') :
    Inside (outside P X X') (outside P A A') ∨
      ∃ a, Exclusive A A' a ∧
        Inside (outside P X X') (DegreeThree.Insert a (outside P A A')) := by
  cases edit with
  | keep => exact Or.inl (fun _ h => h)
  | left a ha =>
    by_cases shared : A' a
    · left
      rintro i ⟨ip, nx, na'⟩
      exact ⟨ip, fun ai => nx ⟨ai, fun e => na' (e.symm ▸ shared)⟩, na'⟩
    · right
      refine ⟨a, Or.inl ⟨ha, shared⟩, ?_⟩
      rintro i ⟨ip, nx, na'⟩
      by_cases eq : i = a
      · exact Or.inl eq
      · exact Or.inr ⟨ip, fun ai => nx ⟨ai, eq⟩, na'⟩
  | right a ha =>
    by_cases shared : A a
    · left
      rintro i ⟨ip, na, nx'⟩
      exact ⟨ip, na, fun ai => nx' ⟨ai, fun e => na (e.symm ▸ shared)⟩⟩
    · right
      refine ⟨a, Or.inr ⟨ha, shared⟩, ?_⟩
      rintro i ⟨ip, na, nx'⟩
      by_cases eq : i = a
      · exact Or.inl eq
      · exact Or.inr ⟨ip, na, fun ai => nx' ⟨ai, eq⟩⟩

theorem large_restrict {Z Z' : α → Prop} (big : Large d J P Z C) (sub : Inside Z' Z) :
    Large d J P Z' C :=
  fun L h => big L ⟨fun i li => sub i (h.sub i li), h.bip, h.hit⟩

/-- Check the old region once, and a separate enlarged region for each
exclusive contact. Deletions at shared labels need no extra hypothesis. -/
theorem no_single_deletion (old : Large d J P (outside P A A') C)
    (released : ∀ a, Exclusive A A' a →
      Large d J P (DegreeThree.Insert a (outside P A A')) C) :
    ∀ X X', Edit A A' X X' → ¬ Extension d J P C X X' := by
  intro X X' edit
  apply no_extension
  rcases outside_edit (P := P) edit with sub | ⟨a, ex, sub⟩
  · exact large_restrict old sub
  · exact large_restrict (released a ex) sub

end Erdos151.RamseyRelative.Direct
