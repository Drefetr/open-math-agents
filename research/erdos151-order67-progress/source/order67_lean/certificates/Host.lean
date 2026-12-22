import order67_lean.certificates.Sparse

/-! H38 spanning prices. The semantic interface permits rational interpolation
by clearing a common positive denominator q before applying integer inequalities. -/
namespace Erdos151.Order67.Certificates.H38
open Sparse

def scale : Int := 10000000000000
def mass : Int := 20000

structure Point where
  e : Int
  d : Int
  x : Nat
  m : Int
  c : Int
  t : Int
  width : Int
  deriving DecidableEq

/-- Nonzero right sides occur only in the first nine equalities
A, M, Y, e, D, x, T, u, ext. B has zero price, and is the objective. -/
def Point.rhs (p : Point) : Rate
  | 0 => 29
  | 1 => p.m
  | 2 => 38 - p.m
  | 3 => p.e + p.c
  | 4 => p.d
  | 5 => p.x
  | 6 => p.t
  | 7 => p.d - p.e - p.c
  | 8 => p.t + p.c + p.e
  | _ => 0

theorem rhs_nine (w : Rate) (p : Point) {n : Nat} (hn : 9 ≤ n) :
    right w p.rhs n = right w p.rhs 9 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => rfl
  | succ k ih =>
    have z : p.rhs (9+k) = 0 := by rw [Nat.add_comm]; rfl
    rw [← Nat.add_assoc 9 k 1, right, ih (by omega), z, Int.mul_zero, Int.add_zero]

structure Card where
  e : Int
  m : Int
  u : Int
  v : Int
  cap : Int
  nextCap : Int
  count : Nat
  low : Int
  upper : Int
  n : Nat
  eqs : Nat
  prices : Nat
  witness : Nat

/-- Each signed price is stored with a bias of 2^63. Only rows below n are used. -/
def Card.w (a : Card) (i : Nat) : Int :=
  ((a.prices >>> (64*i)) % 18446744073709551616 : Nat) - (9223372036854775808 : Int)

def Card.score (a : Card) := bill (priced a.n a.w scale) 13

def Card.good (a : Card) (c : Nat) : Bool :=
  fits a.n 13 c && decide (a.low ≤ a.score c)

/-- A witness checks attainment only. The separate universal bound is essential. -/
def Card.test (a : Card) : Bool :=
  decide (9 ≤ a.eqs ∧ a.eqs ≤ a.n ∧ a.n < 1024 ∧ a.low ≤ 0 ∧
          a.upper / (2*scale) = a.nextCap ∧ a.nextCap < a.cap) &&
  signs a.n a.eqs a.w && a.good a.witness && decide (a.score a.witness = a.low)

def four (a b c d : Int) : Coeff 4 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Variables are P (priced total), N (mass), b*q and q. All rows are ≤. -/
def priceRows (raw low : Int) : List (Row 4) :=
  [⟨four 1 0 0 (-raw), 0⟩, ⟨four (-1) low (2*scale) 0, 0⟩,
   ⟨four 0 1 0 (-mass), 0⟩]

def goal (upper : Int) : Row 4 := ⟨four 0 0 (2*scale) (-upper), 0⟩

def Card.raw (a : Card) (p : Point) : Int := right a.w p.rhs 9

def Card.atPoint (a : Card) (p : Point) : Bool :=
  decide (p.e = a.e ∧ p.m = a.m ∧ p.width ≤ a.u ∧
          522 - p.d - (p.d - p.e - p.c) + 26*p.m - p.t ≤ a.v) &&
  check (priceRows (a.raw p) a.low) [1, 1, -a.low] (goal a.upper)

theorem adjusted {raw low upper P N b q : Int}
    (ok : check (priceRows raw low) [1, 1, -low] (goal upper) = true)
    (pos : 0 < q) (price : P ≤ raw*q) (leak : low*N ≤ P + scale*(-2*(b*q)))
    (size : N ≤ mass*q) : b ≤ upper / (2*scale) := by
  have hx : Feasible (priceRows raw low) (four P N (b*q) q) := by
    intro r hr
    simp [priceRows] at hr
    rcases hr with rfl | rfl | rfl
    · change 1*P + (0*N + (0*(b*q) + (-raw*q + 0))) ≤ 0
      rw [Int.neg_mul]
      omega
    · change -1*P + (low*N + (2*scale*(b*q) + (0*q + 0))) ≤ 0
      unfold scale at *
      omega
    · change 0*P + (1*N + (0*(b*q) + (-mass*q + 0))) ≤ 0
      rw [Int.neg_mul]
      omega
  have h := check_sound ok hx
  change 0*P + (0*N + (2*scale*(b*q) + (-upper*q + 0))) ≤ 0 at h
  rw [Int.neg_mul, ← Int.mul_assoc (2*scale)] at h
  exact floor_bound (by decide) (Int.le_of_mul_le_mul_right (by omega) pos)

/-- A possible incidence table, before pricing. Only the row directions,
the right sides, the objective identity and the mass cap enter here. -/
def Realizes (a : Card) (p : Point) (b : Int) (allowed : Nat → Prop) : Prop :=
  ∃ (q : Int) (xs : List Nat), 0 < q ∧ (∀ c ∈ xs, allowed c) ∧
    Matches a.n a.eqs p.rhs q xs ∧ entry xs a.n = -2*(b*q) ∧
    (xs.length : Int) ≤ mass*q

theorem bound {a : Card} {p : Point} {b : Int} {allowed : Nat → Prop}
    (ok : a.test = true) (hp : a.atPoint p = true)
    (cols : ∀ c, allowed c → a.good c = true)
    (h : Realizes a p b allowed) : b ≤ a.nextCap := by
  obtain ⟨q, xs, hq, hc, rows, obj, size⟩ := h
  simp only [Card.test, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hn, he, _, _, round, _⟩, hs⟩, _⟩, _⟩ := ok
  have totalBound := Sparse.upper hs rows
  rw [rhs_nine a.w p (Nat.le_trans hn he)] at totalBound
  have leak := Sparse.lower (xs := xs) (w := priced a.n a.w scale) (lo := a.low)
    (fun c hmem => of_decide_eq_true (Bool.and_eq_true_iff.mp (cols c (hc c hmem))).2)
  rw [total_priced, obj] at leak
  rw [← round]
  exact adjusted (Bool.and_eq_true_iff.mp hp).2 hq totalBound leak size

end Erdos151.Order67.Certificates.H38
