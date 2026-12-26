import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Signed integer columns in 48-bit lanes. Every operation certifies its
own carry and borrow conditions. Only exact natural and integer operations
are reduced by the kernel. -/
namespace Erdos151.PriceCheck.Word

abbrev B : ℤ := 281474976710656
abbrev H : ℤ := 140737488355328

def digit (x : ℤ) (i : ℕ) : ℤ := x / B^i % B

theorem digit_range (x : ℤ) (i : ℕ) : 0 ≤ digit x i ∧ digit x i < B :=
  ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

private theorem step (x : ℤ) (i : ℕ) :
    x / B^i = digit x i + B*(x / B^(i+1)) := by
  rw [digit, pow_succ, ← Int.ediv_ediv_of_nonneg (show 0 ≤ B^i by positivity)]
  exact (Int.emod_add_mul_ediv _ _).symm

variable {n i : ℕ}
theorem linear (a x b y : ℤ)
    (h : ∀ i < n, 0 ≤ a*digit x i + b*digit y i ∧ a*digit x i + b*digit y i < B)
    (hi : i < n) : digit (a*x+b*y) i = a*digit x i + b*digit y i := by
  have aux (j : ℕ) (hj : j ≤ n) :
      (a*x+b*y) / B^j = a*(x / B^j) + b*(y / B^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← Int.ediv_ediv_of_nonneg (show 0 ≤ B^j by positivity),
        ih (by omega), step x j, step y j]
      rw [show a*(digit x j+B*(x/B^(j+1)))+b*(digit y j+B*(y/B^(j+1))) =
        a*digit x j+b*digit y j+B*(a*(x/B^(j+1))+b*(y/B^(j+1))) by ring,
        Int.add_mul_ediv_left _ _ (by decide), Int.ediv_eq_zero_of_lt
          (h j hj).1 (h j hj).2, zero_add,pow_succ]
  unfold digit at *
  rw [aux i hi.le, step x i, step y i]
  simp only [digit]
  rw [show a*(x/B^i%B+B*(x/B^(i+1)))+b*(y/B^i%B+B*(y/B^(i+1))) =
      a*(x/B^i%B)+b*(y/B^i%B)+B*(a*(x/B^(i+1))+b*(y/B^(i+1))) by ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (h i hi).1 (h i hi).2]
  simp only [Int.add_mul_emod_self_left,Int.emod_emod]

def radix (n : ℕ) : ℤ := ((1 <<< (48*n) : ℕ) : ℤ)
theorem radix_eq (n : ℕ) : radix n = B^n := by
  simp only [radix, Nat.shiftLeft_eq, one_mul, pow_mul, Int.natCast_pow]
  rfl

def ones (n : ℕ) : ℤ := (radix n - 1) / (B-1)

theorem ones_succ (n : ℕ) : ones (n+1) = 1+B*ones n := by
  have aux (k : ℕ) : B^k-1 = (B-1)*ones k := by
    induction k with
    | zero => decide
    | succ k ih =>
      have e : B^(k+1)-1 = (B-1)*(1+B*ones k) := by
        rw [pow_succ, show B^k = (B-1)*ones k+1 by omega]; ring
      unfold ones at *
      rw [radix_eq (k+1), e, Int.mul_ediv_cancel_left _ (by decide)]
  have a := aux (n+1)
  rw [pow_succ, show B^n = (B-1)*ones n+1 by have := aux n; omega] at a
  unfold B at *
  omega

theorem one_digit (hi : i < n) : digit (ones n) i = 1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [ones_succ]
    cases i with
    | zero => rw [digit,pow_zero,Int.ediv_one,Int.add_mul_emod_self_left]; decide
    | succ i =>
      rw [digit,pow_succ', ← Int.ediv_ediv_of_nonneg (by decide : 0 ≤ B),
        Int.add_mul_ediv_left _ _ (by decide), show (1:ℤ)/B = 0 by decide, zero_add]
      exact ih (by omega)

theorem const_digit {k : ℤ} (hk : 0 ≤ k) (h : k < B) (hi : i < n) :
    digit (k*ones n) i = k := by
  simpa [one_digit hi] using linear k (ones n) 0 0
    (n:=n) (by intro j hj; simp [one_digit hj,hk,h]) hi

def bits (n : ℕ) (x : ℤ) := (x % radix n).toNat

theorem bits_digit (x : ℤ) (hi : i < n) :
    ((bits n x / 2^(48*i) % 2^48 : ℕ) : ℤ) = digit x i := by
  rw [Int.natCast_emod,Int.natCast_ediv,bits,radix_eq,Int.toNat_of_nonneg
    (Int.emod_nonneg _ (by positivity)), pow_mul, Int.natCast_pow]
  change x % B^n / B^i % B = x / B^i % B
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
  have e : B^n = B^i*(B*B^k) := by rw [hk,pow_add,pow_succ]; ring
  conv => rhs; lhs; lhs; rw [← Int.emod_add_mul_ediv x (B^n)]
  rw [e,mul_assoc, Int.add_mul_ediv_left _ _ (by positivity),mul_assoc,
    Int.add_mul_emod_self_left]

def band (n : ℕ) (x y : ℤ) : ℤ := (bits n x &&& bits n y : ℕ)

theorem band_digit (x y : ℤ) (hi : i < n) :
    digit (band n x y) i = ((digit x i).toNat &&& (digit y i).toNat : ℕ) := by
  rw [← bits_digit x hi, ← bits_digit y hi, Int.toNat_natCast, Int.toNat_natCast,
    ← Nat.and_mod_two_pow, ← Nat.and_div_two_pow, Int.natCast_emod,
    Int.natCast_ediv,pow_mul,Int.natCast_pow]
  rfl

-- The top bit of each lane, shifted to the bottom of the same lane.
def flags (n : ℕ) (x : ℤ) := band n (x / H) (ones n)

theorem flags_digit (x : ℤ) (hi : i < n) :
    digit (flags n x) i = if H ≤ digit x i then 1 else 0 := by
  rw [flags, band_digit _ _ hi, one_digit hi, show (1:ℤ).toNat = 1 by decide,
    Nat.and_one_is_mod, Int.natCast_emod, Int.toNat_of_nonneg (digit_range _ _).1,
    digit,Int.ediv_ediv_of_nonneg (by decide : 0 ≤ H),mul_comm H,
    ← Int.ediv_ediv_of_nonneg (show 0 ≤ B^i by positivity)]
  unfold digit H B
  norm_num
  split <;> omega

structure V (n : ℕ) (f : ℕ → ℤ) where
  raw : ℤ
  r : ℤ
  ok : Bool
  spec : ok = true → ∀ i < n, digit raw i = f i + r ∧ -r ≤ f i ∧ f i ≤ r

namespace V
variable {f g : ℕ → ℤ}

def const (n : ℕ) (k : ℤ) : V n (fun _ => k) where
  raw := (k+|k|)*ones n
  r := |k|
  ok := decide (2*|k| < B)
  spec := by
    intro h i hi
    have a := neg_abs_le k
    have b := le_abs_self k
    have := of_decide_eq_true h
    exact ⟨const_digit (by omega) (by omega) hi,a,b⟩

def add (x : V n f) (y : V n g) : V n (fun i => f i + g i) where
  raw := x.raw+y.raw
  r := x.r+y.r
  ok := x.ok && y.ok && decide (2*(x.r+y.r)<B)
  spec := by
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨⟨a,b⟩,h⟩ i hi
    have hx := x.spec a i hi
    have hy := y.spec b i hi
    have d := linear 1 x.raw 1 y.raw (n:=n) (by
      intro j hj
      have := x.spec a j hj
      have := y.spec b j hj
      omega) hi
    simp only [one_mul] at d
    omega

def neg (x : V n f) : V n (fun i => -f i) where
  raw := 2*x.r*ones n-x.raw
  r := x.r
  ok := x.ok && decide (2*x.r<B)
  spec := by
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨a,h⟩ i hi
    have hx := x.spec a i hi
    have d := linear (2*x.r) (ones n) (-1) x.raw (n:=n) (by
      intro j hj
      rw [one_digit hj,mul_one]
      have := x.spec a j hj
      omega) hi
    rw [one_digit hi,mul_one,neg_one_mul,neg_one_mul,← sub_eq_add_neg] at d
    omega

def sub (x : V n f) (y : V n g) : V n (fun i => f i - g i) :=
  x.add y.neg

def mul (k : ℕ) (x : V n f) : V n (fun i => (k:ℤ)*f i) where
  raw := k*x.raw
  r := k*x.r
  ok := x.ok && decide (2*((k:ℤ)*x.r)<B)
  spec := by
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨a,h⟩ i hi
    have bound (j : ℕ) (hj : j < n) :
        (k:ℤ)*digit x.raw j = k*f j + k*x.r ∧ -(k*x.r) ≤ (k:ℤ)*f j ∧ (k:ℤ)*f j ≤ k*x.r := by
      obtain ⟨e,l,u⟩ := x.spec a j hj
      rw [e,mul_add,← mul_neg]
      exact ⟨rfl,Int.mul_le_mul_of_nonneg_left l (by omega),Int.mul_le_mul_of_nonneg_left u (by omega)⟩
    have d := linear k x.raw 0 0 (n:=n) (by
      intro j hj
      have := bound j hj
      simp only [zero_mul,add_zero]
      omega) hi
    simp only [zero_mul,add_zero] at d
    rw [d]
    exact bound i hi

def cast (x : V n f) (e : ∀ i, f i = g i) : V n g :=
  ⟨x.raw,x.r,x.ok,by rw [← funext e]; exact x.spec⟩

def scale (k : ℤ) (x : V n f) : V n (fun i => k*f i) :=
  match k with
  | .ofNat j => mul j x
  | .negSucc j => by
    exact (mul (j+1) x).neg.cast (by intro i; simp [Int.negSucc_eq]; ring)

def sign (x : V n f) := flags n (x.raw + (H-x.r)*ones n)

theorem sign_digit (x : V n f) (ok : x.ok) (h : x.r < H) (hi : i < n) :
    digit x.sign i = if 0 ≤ f i then 1 else 0 := by
  have d := linear 1 x.raw (H-x.r) (ones n) (n:=n) (by
    intro j hj
    rw [one_digit hj,mul_one,one_mul]
    have := x.spec ok j hj
    unfold H B at *
    omega) hi
  rw [one_digit hi,mul_one,one_mul] at d
  rw [sign,flags_digit _ hi,d]
  have := x.spec ok i hi
  split_ifs <;> omega

def nonneg (x : V n f) : Bool := x.ok && decide (x.r < H) && decide (x.sign = ones n)

theorem of_nonneg (x : V n f) (h : x.nonneg) (hi : i < n) : 0 ≤ f i := by
  simp only [nonneg,Bool.and_eq_true,decide_eq_true_eq] at h
  have e := x.sign_digit h.1.1 h.1.2 hi
  rw [h.2,one_digit hi] at e
  split at e <;> omega

def gate (x : V n f) (y : V n g) : V n (fun i => if 0 ≤ f i then g i else 0) where
  raw := band n ((B-1)*x.sign) y.raw + y.r*(ones n-x.sign)
  r := y.r
  ok := x.ok && y.ok && decide (x.r < H) && decide (y.r < H)
  spec := by
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨⟨⟨a,b⟩,h⟩,l⟩ i hi
    let w := band n ((B-1)*x.sign) y.raw
    have mw (j : ℕ) (hj : j < n) :
        digit w j = if 0 ≤ f j then digit y.raw j else 0 := by
      have d := linear (B-1) x.sign 0 0 (n:=n) (by
        intro k hk
        rw [x.sign_digit a h hk]
        split <;> norm_num [B]) hj
      simp only [zero_mul,add_zero,x.sign_digit a h hj] at d
      unfold w
      rw [band_digit _ _ hj,d]
      split
      · rw [mul_one,Nat.and_comm]
        change (((digit y.raw j).toNat &&& 2^48-1 : ℕ) : ℤ) = _
        have := digit_range y.raw j
        rw [Nat.and_two_pow_sub_one_of_lt_two_pow (by change _ < 281474976710656; unfold B at *; omega),
          Int.toNat_of_nonneg this.1]
      · simp
    have md (j : ℕ) (hj : j < n) :
        digit (ones n-x.sign) j = if 0 ≤ f j then 0 else 1 := by
      have d := linear 1 (ones n) (-1) x.sign (n:=n) (by
        intro k hk
        rw [one_digit hk,x.sign_digit a h hk]
        split <;> norm_num [B]) hj
      rw [one_digit hj,x.sign_digit a h hj,one_mul,one_mul,neg_one_mul,← sub_eq_add_neg] at d
      rw [d]
      split <;> decide
    have e := linear 1 w y.r (ones n-x.sign) (n:=n) (by
      intro j hj
      rw [mw j hj,md j hj,one_mul]
      have := y.spec b j hj
      unfold H B at *
      split <;> simp only [mul_zero,mul_one] <;> omega) hi
    rw [one_mul,one_mul,mw i hi,md i hi] at e
    have := y.spec b i hi
    change digit (w+_) i = _ ∧ _
    rw [e]
    by_cases c : 0 ≤ f i <;> simp [c] <;> omega


def maxV (x : V n f) (y : V n g) : V n (fun i => max (f i) (g i)) := by
  have e : (fun i => max (f i) (g i)) =
      fun i => g i + if 0 ≤ f i - g i then f i - g i else 0 := by
    funext i
    split <;> omega
  exact (y.add ((x.sub y).gate (x.sub y))).cast (congrFun e.symm)

end V

variable {α : Type}
def encode (f : α → ℤ) (r : ℤ) : List α → Option ℤ
  | [] => some 0
  | x :: xs =>
    if -r ≤ f x ∧ f x ≤ r then
      (encode f r xs).map fun v => f x + r + B*v
    else none

theorem encode_spec {f : α → ℤ} {r x : ℤ} (hr : 2*r < B) {xs : List α}
    (eq : encode f r xs = some x) (hi : i < xs.length) :
    digit x i = f xs[i] + r ∧ -r ≤ f xs[i] ∧ f xs[i] ≤ r := by
  induction xs generalizing i x with
  | nil => simp at hi
  | cons a xs ih =>
    rw [encode] at eq
    split at eq
    · rename_i h
      cases e : encode f r xs with
      | none => simp [e] at eq
      | some v =>
        simp [e] at eq
        subst x
        cases i with
        | zero =>
          simp only [digit,pow_zero,Int.ediv_one,Int.add_mul_emod_self_left,List.getElem_cons_zero]
          exact ⟨Int.emod_eq_of_lt (by omega) (by omega),h⟩
        | succ i =>
          rw [digit,pow_succ',← Int.ediv_ediv_of_nonneg (by decide : 0 ≤ B),
            Int.add_mul_ediv_left _ _ (by decide),show (f a+r)/B = 0 from Int.ediv_eq_zero_of_lt (by omega) (by omega),
            zero_add,List.getElem_cons_succ]
          exact ih e (by simpa using hi)
    · contradiction

def load {xs : List α} (sz : xs.length = n) (f : α → ℤ) (r x : ℤ)
    (hr : 2*r < B) (eq : encode f r xs = some x) [Inhabited α] :
    V n (fun i => f xs[i]!) :=
  ⟨x,r,true,by
    intro _ i hi
    have h : i < xs.length := by omega
    rw [getElem!_pos xs i h]
    exact encode_spec hr eq h⟩

#print axioms V.of_nonneg
#print axioms V.gate
#print axioms load
end Erdos151.PriceCheck.Word
