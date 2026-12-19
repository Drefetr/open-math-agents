import order67_lean.certificates.Core

/-! Sparse integer columns with equality rows first and lower bounds next.
Row n is a distinguished objective. Repeating a column represents multiplicity. -/
namespace Erdos151.Order67.Certificates.Sparse

abbrev Rate := Nat → Int

/-- Each 32-bit word holds a ten-bit row and a coefficient biased by 2^20. -/
def bill (w : Rate) : Nat → Nat → Int
  | 0, _ => 0
  | k + 1, c => if c = 0 then 0 else
      w (c % 1024) * (((c / 1024) % 4194304 : Nat) - (1048576 : Int)) +
        bill w k (c / 4294967296)

/-- Reject residual words and out-of-range row indices. -/
def fits (n : Nat) : Nat → Nat → Bool
  | 0, c => decide (c = 0)
  | k + 1, c => c == 0 || (decide (c % 1024 ≤ n) && fits n k (c / 4294967296))

def unit (i : Nat) : Rate := fun j => if j = i then 1 else 0

def total (xs : List Nat) (w : Rate) : Int := sumBy (bill w 13) xs

/-- Evaluate one row of the incidence matrix independently of all prices. -/
def entry (xs : List Nat) (i : Nat) : Int := total xs (unit i)

def cut (n : Nat) (w : Rate) : Rate := fun i => if i < n then w i else 0

def priced (n : Nat) (w : Rate) (s : Int) : Rate :=
  fun i => if i = n then s else cut n w i

private theorem bill_step (v w : Rate) (s : Int) (k c : Nat) :
    bill (fun i => v i + s * w i) k c = bill v k c + s * bill w k c := by
  induction k generalizing c with
  | zero => simp [bill]
  | succ k ih =>
    simp only [bill]
    split
    · simp
    · rw [ih, Int.add_mul, Int.mul_assoc, Int.mul_add]
      omega

private theorem total_step (xs : List Nat) (v w : Rate) (s : Int) :
    total xs (fun i => v i + s * w i) = total xs v + s * total xs w := by
  unfold total
  induction xs with
  | nil => simp [sumBy]
  | cons c cs ih =>
    rw [sumBy, ih, sumBy, sumBy, bill_step, Int.mul_add]
    omega

private theorem total_zero (xs : List Nat) : total xs (fun _ => 0) = 0 := by
  have h := total_step xs (fun _ => 0) (fun _ => 0) 1
  simp only [Int.one_mul, Int.zero_add] at h
  omega

theorem total_priced (xs : List Nat) (n : Nat) (w : Rate) (s : Int) :
    total xs (priced n w s) = total xs (cut n w) + s * entry xs n := by
  unfold entry
  rw [← total_step]
  congr 1
  funext i
  by_cases hi : i = n <;> simp [hi, priced, unit, cut]

def right (w rhs : Rate) : Nat → Int
  | 0 => 0
  | n + 1 => right w rhs n + w n * rhs n

/-- Equality prices are free, while prices on lower bounds must be nonpositive. -/
def signs (n eqs : Nat) (w : Rate) : Bool :=
  (List.range n).all fun i => decide (i < eqs ∨ w i ≤ 0)

def Matches (n eqs : Nat) (rhs : Rate) (q : Int) (xs : List Nat) : Prop :=
  ∀ i < n, if i < eqs then entry xs i = rhs i * q else rhs i * q ≤ entry xs i

theorem upper {n eqs : Nat} {w rhs : Rate} {xs : List Nat} {q : Int}
    (hs : signs n eqs w = true) (h : Matches n eqs rhs q xs) :
    total xs (cut n w) ≤ right w rhs n * q := by
  simp only [signs, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hs
  induction n with
  | zero =>
    rw [show cut 0 w = fun _ => 0 by funext i; simp [cut], total_zero, right, Int.zero_mul]
    exact Int.le_refl _
  | succ n ih =>
    have step : cut (n+1) w = fun i => cut n w i + w n * unit n i := by
      funext i
      by_cases hi : i = n
      · simp [cut, unit, hi]
      · simp [cut, unit, hi, show i < n+1 ↔ i < n by omega]
    rw [step, total_step, right, Int.add_mul, Int.mul_assoc]
    apply Int.add_le_add (ih (fun i hi => h i (by omega)) (fun i hi => hs i (by omega)))
    have hn := h n (by omega)
    split at hn
    · rw [← hn]; exact Int.le_refl _
    · exact Int.mul_le_mul_of_nonpos_left ((hs n (by omega)).resolve_left (by assumption)) hn

/-- Every selected column must be covered. A minimum attained once does not suffice. -/
theorem lower {xs : List Nat} {w : Rate} {lo : Int}
    (h : ∀ c ∈ xs, lo ≤ bill w 13 c) :
    lo * (xs.length : Int) ≤ total xs w := by
  unfold total
  induction xs with
  | nil => simp [sumBy]
  | cons c cs ih =>
    rw [List.length_cons, Int.natCast_add, Int.mul_add, sumBy]
    have hh := h c (List.mem_cons_self ..)
    have ht := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    simp only [Int.natCast_one, Int.mul_one]
    omega

end Erdos151.Order67.Certificates.Sparse
