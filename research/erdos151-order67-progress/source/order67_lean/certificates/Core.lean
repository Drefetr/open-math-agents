import Init

/-! Integer linear implications. No sign convention is imposed on the assignment. -/
namespace Erdos151.Order67.Certificates

abbrev Coeff (n : Nat) := Fin n → Int

structure Row (n : Nat) where
  a : Coeff n
  b : Int

variable {n : Nat}

def sumBy {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | i :: is => f i + sumBy f is

def dot (a x : Coeff n) : Int :=
  sumBy (fun i => a i * x i) (List.finRange n)

def Row.Holds (r : Row n) (x : Coeff n) : Prop := dot r.a x ≤ r.b

def Feasible (rows : List (Row n)) (x : Coeff n) : Prop :=
  ∀ r ∈ rows, r.Holds x

def zeroRow (n : Nat) : Row n := ⟨fun _ => 0, 0⟩

private theorem dot_zero (x : Coeff n) : dot (fun _ => 0) x = 0 := by
  unfold dot
  induction List.finRange n with
  | nil => rfl
  | cons i is ih => rw [sumBy, ih, Int.zero_mul, Int.add_zero]

private theorem dot_step (k : Int) (a c x : Coeff n) :
    dot (fun i => k * a i + c i) x = k * dot a x + dot c x := by
  unfold dot
  induction List.finRange n with
  | nil => simp [sumBy]
  | cons i is ih =>
    rw [sumBy, ih, sumBy, sumBy, Int.add_mul, Int.mul_assoc, Int.mul_add]
    omega

/-- For equality premises supply both r and r.reverse, each with a nonnegative weight. -/
def Row.reverse (r : Row n) : Row n := ⟨fun i => -r.a i, -r.b⟩

theorem equality_rows (r : Row n) (x : Coeff n) :
    Feasible [r, r.reverse] x ↔ dot r.a x = r.b := by
  have h := dot_step (-1) r.a (fun _ => 0) x
  simp only [dot_zero, Int.neg_one_mul, Int.add_zero] at h
  simp [Feasible, Row.Holds, Row.reverse, h]
  omega

/-- Combining fails on *either* length mismatch or any negative multiplier. -/
def combine : List (Row n) → List Int → Option (Row n)
  | [], [] => some (zeroRow n)
  | r :: rs, k :: ks =>
    if 0 ≤ k then
      (combine rs ks).map fun s => ⟨fun i => k * r.a i + s.a i, k * r.b + s.b⟩
    else none
  | _, _ => none

def check (rows : List (Row n)) (weights : List Int) (goal : Row n) : Bool :=
  match combine rows weights with
  | none => false
  | some r => (List.finRange n).all (fun i => decide (r.a i = goal.a i)) &&
              decide (r.b ≤ goal.b)

private theorem combine_sound {rows : List (Row n)} {weights : List Int} {s : Row n}
    {x : Coeff n} (ok : combine rows weights = some s) (hx : Feasible rows x) :
    s.Holds x := by
  induction rows generalizing weights s with
  | nil =>
    cases weights with
    | nil =>
      simp [combine] at ok
      subst s
      simp [Row.Holds, zeroRow, dot_zero]
    | cons => simp [combine] at ok
  | cons r rs ih =>
    cases weights with
    | nil => simp [combine] at ok
    | cons k ks =>
      rw [combine] at ok
      split at ok
      next hk =>
        cases he : combine rs ks with
        | none => simp [he] at ok
        | some t =>
          simp [he] at ok
          subst s
          have tail := ih he (fun q hq => hx q (List.mem_cons_of_mem _ hq))
          change dot (fun i => k * r.a i + t.a i) x ≤ k * r.b + t.b
          rw [dot_step]
          exact Int.add_le_add
            (Int.mul_le_mul_of_nonneg_left (hx r (List.mem_cons_self ..)) hk) tail
      next => contradiction

/-- Checking the weights, every coefficient, and the upper bound certifies implication. -/
theorem check_sound {rows : List (Row n)} {weights : List Int} {goal : Row n}
    (ok : check rows weights goal = true) {x : Coeff n} (hx : Feasible rows x) :
    dot goal.a x ≤ goal.b := by
  unfold check at ok
  cases hc : combine rows weights with
  | none => simp [hc] at ok
  | some r =>
    simp only [hc, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    have ha : r.a = goal.a := funext fun i => ok.1 i (List.mem_finRange i)
    rw [← ha]
    exact Int.le_trans (combine_sound hc hx) ok.2

/-- On integers an upper bound of -1 is exactly strict negativity. -/
def refute (rows : List (Row n)) (weights : List Int) : Bool :=
  check rows weights ⟨fun _ => 0, -1⟩

theorem refute_sound {rows : List (Row n)} {weights : List Int}
    (ok : refute rows weights = true) {x : Coeff n} (hx : Feasible rows x) : False := by
  have h : dot (fun _ => 0) x ≤ -1 := check_sound ok hx
  rw [dot_zero] at h
  contradiction

/-- Euclidean division rounds towards minus infinity for a positive denominator. -/
theorem floor_bound {b scale upper : Int} (pos : 0 < scale) (h : scale * b ≤ upper) :
    b ≤ upper / scale :=
  (Int.le_ediv_iff_mul_le pos).mpr (by rw [Int.mul_comm]; exact h)

end Erdos151.Order67.Certificates
