import Gap

/-! Identify the first order forcing an independent k-set in every
triangle-free graph. This also fixes the indexing of the Ramsey statement. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)

def Forces (k n : Nat) : Prop :=
  ∀ (α : Type) (d : Enumeration α) (Q : α → α → Prop), d.card allV = n →
    Host Q → TriangleFreeOn Q allV → ∃ I, Independent Q I ∧ d.card I = k

noncomputable def R3 : Nat → Nat
  | 0 => 0
  | q+1 => M q + 1

theorem realized_iff {q n : Nat} : Realized q n ↔ n ≤ M q :=
  ⟨(maximum q).2 n, trim (maximum q).1⟩

theorem threshold_iff (k n : Nat) : Forces k n ↔ R3 k ≤ n := by
  cases k with
  | zero =>
    exact iff_of_true (fun _ d _ _ _ _ =>
      ⟨fun _ => False, fun _ _ h => h.elim, card_empty d⟩) (Nat.zero_le _)
  | succ q =>
    change Forces (q+1) n ↔ M q + 1 ≤ n
    constructor
    · intro force
      apply Nat.lt_of_not_ge
      intro le
      obtain ⟨α, d, Q, h, size⟩ := realized_iff.mpr le
      obtain ⟨S, ind, eq⟩ := force α d Q size h.1 h.2.1
      have bound := h.2.2 S (fun _ _ => trivial) ind
      omega
    · intro le α d Q size g tf
      apply Classical.byContradiction
      intro none
      have cap : Capped Q d.card q allV := by
        intro I _ ind
        apply Nat.le_of_not_gt
        intro big
        obtain ⟨S, sub, eq⟩ := Repair.extract_rank I big
        exact none ⟨S, fun x y sx sy => ind x y (sub x sx) (sub y sy), eq⟩
      have ub := (maximum q).2 n ⟨α, d, Q, ⟨g, tf, cap⟩, size⟩
      omega

theorem threshold_gap {q : Nat} (hq : 3 ≤ q) :
    R3 (q+1) + 4 ≤ R3 (q+2) := by
  change M q + 1 + 4 ≤ M (q+1) + 1
  have := ramsey_gap hq
  omega

end Erdos151.RamseyRelative.Gap
