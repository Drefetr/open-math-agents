/-! Componentwise comparisons in fixed-width blocks. A guard bit in each
block records whether the corresponding inequality holds. All inputs are
bounded before subtraction, so a digit cannot borrow from the next one. -/
namespace Erdos151.Order67.G11.Packed

def unit : Nat := 2^47
def base : Nat := 2^48

def pack : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f n + base * pack n f

def mask (n : Nat) : Nat := pack n fun _ => unit

def leTest (n a b : Nat) : Bool := decide ((mask n + b - a) &&& mask n = mask n)

theorem pack_add (n : Nat) (f g : Nat → Nat) :
    pack n (fun i => f i + g i) = pack n f + pack n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,pack,pack,ih,Nat.mul_add]; omega

theorem pack_mul (n c : Nat) (f : Nat → Nat) :
    pack n (fun i => c * f i) = c * pack n f := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack,pack,ih,Nat.mul_left_comm base c,Nat.mul_add]

theorem pack_const (n c : Nat) :
    pack n (fun _ => c) = c * pack n (fun _ => 1) := by
  simpa using pack_mul n c (fun _ => 1)

private theorem quotient (x y : Nat) (hx : x < base) :
    (x + base*y) >>> 48 = y := by
  rw [Nat.shiftRight_eq_div_pow]
  change (x + base*y) / base = y
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < base),Nat.div_eq_of_lt hx,Nat.zero_add]

private theorem rem (x y : Nat) (hx : x < base) :
    (x + base*y) % 2^48 = x := by
  change (x + base*y) % base = x
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

private theorem bounded (n : Nat) (f : Nat → Nat) (hf : ∀ i, i < n → f i < unit) :
    pack n f ≤ mask n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.add_le_add (Nat.le_of_lt (hf n (Nat.lt_succ_self _)))
      (Nat.mul_le_mul_left base (ih fun i hi => hf i (Nat.lt_succ_of_lt hi)))

/-- The comparison used by the arithmetic verifier implies every one of
the individual inequalities, including for the last digit. -/
theorem le_sound (n : Nat) (f g : Nat → Nat)
    (hf : ∀ i, i < n → f i < unit) (hg : ∀ i, i < n → g i < unit)
    (ok : leTest n (pack n f) (pack n g) = true) :
    ∀ i, i < n → f i ≤ g i := by
  induction n with
  | zero => exact fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    have fx := hf n (Nat.lt_succ_self _)
    have gx := hg n (Nat.lt_succ_self _)
    have ub := bounded n f (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have small : unit < base := by decide
    have big : base = unit + unit := by decide
    let a := unit + g n - f n
    let b := mask n + pack n g - pack n f
    have lt : a < base := by unfold a; omega
    have split : mask (n+1) + pack (n+1) g - pack (n+1) f = a + base*b := by
      change (unit + base * mask n) + (g n + base*pack n g) - (f n + base*pack n f) = _
      unfold a b
      rw [Nat.mul_sub,Nat.mul_add]
      have := Nat.mul_le_mul_left base ub
      omega
    have h := of_decide_eq_true ok
    rw [split, show mask (n+1) = unit + base*mask n from rfl] at h
    intro i hi
    by_cases hit : i = n
    · subst i
      have lo := congrArg (fun x => x % 2^48) h
      rw [Nat.and_mod_two_pow,rem _ _ lt,rem _ _ small] at lo
      have ge : unit ≤ a := by rw [← lo]; exact Nat.and_le_left
      unfold a at ge
      omega
    · have rest := congrArg (fun x => x >>> 48) h
      rw [Nat.shiftRight_and_distrib,quotient _ _ lt,quotient _ _ small] at rest
      exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
        (fun j hj => hg j (Nat.lt_succ_of_lt hj)) (decide_eq_true rest) i (by omega)

#print axioms le_sound
end Erdos151.Order67.G11.Packed
