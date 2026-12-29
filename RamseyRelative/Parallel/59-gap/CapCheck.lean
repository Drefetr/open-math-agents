import Translate

/-! Kernel-reducible certification of a circulant independence cap. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)

variable {n : Nat} {D : Fin n → Bool}

def clearRow (D : Fin n → Bool) (x : Fin n) (xs : List (Fin n)) :=
  xs.filter fun y => !D (y-x)

/-- A successful computation bounds selections from the list. Exhausting
the fuel while the list is nonempty returns false. -/
def capTest (D : Fin n → Bool) : Nat → Nat → List (Fin n) → Bool
  | _, _, [] => true
  | 0, _, _::_ => false
  | _+1, 0, _::_ => false
  | r+1, q+1, x::xs => if xs.length ≤ q then true else
      capTest D r (q+1) xs && capTest D r q (clearRow D x xs)

private theorem short_bound (I : Fin n → Prop) (l : List (Fin n)) :
    weight I l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [weight_cons, List.length_cons]
    split <;> omega

private theorem clear_weight {I : Fin n → Prop} (ind : Independent (circulant D) I)
    {x : Fin n} (ix : I x) (xs : List (Fin n)) :
    weight I (clearRow D x xs) = weight I xs := by
  unfold clearRow
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases hit : D (y-x) with
    | false => simp [hit, ih]
    | true =>
      have no : ¬ I y := fun iy => ind x y ix iy hit
      simp [hit, no, ih]

theorem capTest_sound {I : Fin n → Prop} (ind : Independent (circulant D) I)
    (r q : Nat) (xs : List (Fin n)) (ok : capTest D r q xs = true) :
    weight I xs ≤ q := by
  induction r generalizing q xs with
  | zero =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons => simp [capTest] at ok
  | succ r ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      cases q with
      | zero => simp [capTest] at ok
      | succ q =>
        by_cases small : xs.length ≤ q
        · exact Nat.le_trans (short_bound I (x::xs)) (Nat.succ_le_succ small)
        rw [capTest, if_neg small, Bool.and_eq_true] at ok
        rw [weight_cons]
        by_cases ix : I x
        · have le := ih q _ ok.2
          rw [clear_weight ind ix] at le
          rw [if_pos ix]
          omega
        · rw [if_neg ix, Nat.zero_add]
          exact ih (q+1) _ ok.1

variable [NeZero n]

/-- Fix zero first and remove its neighbours before starting the test. -/
def checkZero (D : Fin n → Bool) (q : Nat) :=
  capTest D n q (clearRow D 0 (List.finRange n).tail)

theorem checked_cap {q : Nat} (ok : checkZero D q = true) :
    Capped (circulant D) (indices n).card (q+1) allV := by
  apply translate_zero
  intro I ind first
  have le := capTest_sound ind n q _ ok
  rw [clear_weight ind first] at le
  have eq : List.finRange n = 0 :: (List.finRange n).tail := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rw [List.finRange_succ]; rfl
  change weight I (List.finRange n) ≤ q+1
  rw [eq, weight_cons, if_pos first]
  omega

private theorem step_count (D : Fin n → Bool) (xs : List (Fin n)) :
    weight (circulant D 0) xs = (xs.filter D).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [weight_cons, ih]
    have sub : x - 0 = x := by rw [Fin.sub_eq_add_neg, ← Fin.add_zero (-0 : Fin n), Lean.Grind.Fin.neg_add_cancel, Fin.add_zero]
    cases hit : D x <;> simp [circulant, sub, hit, Nat.add_comm]

/-- The neighbours of zero form an independent set of the size of D. -/
theorem exact_row (shape : Host (circulant D) ∧ TriangleFreeOn (circulant D) allV) :
    Independent (circulant D) (circulant D 0) ∧
      (indices n).card (circulant D 0) = ((List.finRange n).filter D).length :=
  ⟨fun x y hx hy xy => shape.2 0 x y trivial trivial trivial hx xy (shape.1.symm _ _ hy),
    step_count D _⟩

end Erdos151.RamseyRelative.Gap
