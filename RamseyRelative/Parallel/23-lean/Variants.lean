import Criterion

/-!
An exact hit test for arbitrary site relations on the seven labels, and a
lower bound on the site edits needed for triangle-free site rank three.
-/

namespace Erdos151.RamseyRelative.Repair
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct hiding graph independent_iff Occupation cap_iff Legal triangle_iff
open Site

variable {α : Type} {d : Enumeration α} {J : α → α → Prop} {P : α → Prop}
    {B : Site → Site → Prop} {C : Nat} {R : Rows α}

def covered (R : Rows α) (S : Site → Prop) (i : α) : Prop :=
  ∃ a, S a ∧ R a i

/-- Even a site set larger than C is handled correctly. In that case
the condition would require hitting the empty exterior trace. -/
theorem cap_hits_iff :
    Capped (graph B J R) (sites.sum d).card C (region P) ↔
      ∀ S, Independent B S → Hits J d.card (C + 1 - sites.card S) P (covered R S) := by
  rw [cap_iff]
  constructor
  · intro occ S ss
    exact forced_hit occ (fun _ h => h) S ss (by omega)
      (fun s hs _ _ ri => ⟨s, hs, ri⟩)
  · intro hit S I ss ip ii away
    have miss : Apart I (covered R S) := by
      rintro i hi ⟨s, hs, ri⟩
      exact away s hs i hi ri
    have lt := hits_iff.mp (hit S ss) I ip ii miss
    omega

/-- The original nine edges form a maximal triangle-free graph. -/
theorem old_common (a b : Site) (ne : a ≠ b) (non : ¬ Adj a b) :
    ∃ c, Adj b c ∧ Adj c a := by
  have table : (sites.labels.all fun p => sites.labels.all fun q =>
      decide (p ≠ q → ¬ Adj p q → (sites.labels.any fun r => edge q r && edge r p) = true))
      = true := by decide +kernel
  have row := List.all_eq_true.mp table a (sites.covers a)
  have test := of_decide_eq_true (List.all_eq_true.mp row b (sites.covers b))
  obtain ⟨c, _, ok⟩ := List.any_eq_true.mp (test ne non)
  exact ⟨c, Bool.and_eq_true_iff.mp ok⟩

/-- Any successful change of site topology to rank at most three
must both add and delete an edge. This statement concerns sites alone. -/
theorem two_edits_needed (tf : TriangleFreeOn B (fun _ => True))
    (rank : ∀ S, Independent B S → sites.card S ≤ 3) :
    (∃ a b, B a b ∧ ¬ Adj a b) ∧ (∃ a b, Adj a b ∧ ¬ B a b) := by
  let F : Site → Prop := fun a => a = x ∨ a = z ∨ a = u ∨ a = w
  have four : sites.card F = 4 := by simp [F, sites, Enumeration.card]
  have free : Independent Adj F := by
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  have add : ∃ a b, B a b ∧ ¬ Adj a b := by
    apply Classical.byContradiction
    intro no
    have small := rank F (fun a b ha hb ab => no ⟨a, b, ab, free a b ha hb⟩)
    omega
  refine ⟨add, ?_⟩
  obtain ⟨a, b, ab, non⟩ := add
  have ne : a ≠ b := by
    rintro rfl
    exact tf a a a trivial trivial trivial ab ab ab
  obtain ⟨c, bc, ca⟩ := old_common a b ne non
  by_cases edgeBC : B b c
  · exact ⟨c, a, ca, tf a b c trivial trivial trivial ab edgeBC⟩
  · exact ⟨b, c, bc, edgeBC⟩

end Erdos151.RamseyRelative.Repair
