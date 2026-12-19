import order67_lean.prices34.Domain
import order67_lean.prices34.Columns

namespace Erdos151.Order67.Prices34
open Certificates Sparse

/-- The ten leading equalities are A, I, M, Y, D, e, u, x, T, S in that order. -/
def Point.equalities (p : Point) : Rate
  | 0 => 33
  | 1 => 0
  | 2 => p.m
  | 3 => 34 - p.m
  | 4 => p.d
  | 5 => p.e + p.c
  | 6 => p.u
  | 7 => p.x
  | 8 => p.c
  | _ => 0

/-- Lower rows begin with upper, B, rankcost, rank, strict, then slack if
present. The ordinary B price and the additional objective are distinct. -/
def Card.fixed (a : Card) (i : Nat) : Int :=
  if i < a.eqs then 0 else
    match i - a.eqs with
    | 0 => -a.wCap
    | 1 => -2*a.cap
    | 2 | 3 => 6
    | 4 => 25392 - 1524*(a.e+a.c)
    | 5 => if a.c ≠ 0 then 0 else if a.e = 18 then -2352 else if a.e = 20 then -6619 else 0
    | _ => 0

def Card.rhs (a : Card) (p : Point) : Rate := fun i => p.equalities i + a.fixed i
def Card.raw (a : Card) (p : Point) : Int :=
  right a.w p.equalities 10 + right a.w a.fixed a.n

private theorem right_add (v w f : Rate) (n : Nat) :
    right v (fun i => w i + f i) n = right v w n + right v f n := by
  induction n with
  | zero => simp [right]
  | succ n ih => rw [right, ih, right, right, Int.mul_add]; omega

theorem rhs_exact (a : Card) (p : Point) (hn : 10 ≤ a.n) :
    right a.w (a.rhs p) a.n = a.raw p := by
  have h : ∀ k, right a.w p.equalities (10+k) = right a.w p.equalities 10 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have z : p.equalities (10+k) = 0 := by rw [Nat.add_comm]; rfl
      rw [← Nat.add_assoc 10 k 1, right, ih, z, Int.mul_zero, Int.add_zero]
  unfold Card.rhs Card.raw
  rw [right_add]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk, h]

def four (a b c d : Int) : Coeff 4 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Variables (P, N, b*q, q). P excludes the objective, N counts columns. -/
def rows (limit raw lo : Int) : List (Row 4) :=
  [⟨four 1 0 0 (-raw), 0⟩, ⟨four (-1) lo (2*scale) 0, 0⟩,
   ⟨four 0 1 0 (-limit), 0⟩]

def target (num : Int) : Row 4 := ⟨four 0 0 (2*scale) (-num), 0⟩

theorem adjusted {limit raw lo num P N b q : Int}
    (ok : check (rows limit raw lo) [1, 1, -lo] (target num) = true)
    (pos : 0 < q) (price : P ≤ raw*q) (leak : lo*N ≤ P + scale*(-2*(b*q)))
    (size : N ≤ limit*q) : b ≤ num / (2*scale) := by
  have hx : Feasible (rows limit raw lo) (four P N (b*q) q) := by
    intro r hr
    simp [rows] at hr
    rcases hr with rfl | rfl | rfl
    · change 1*P + (0*N + (0*(b*q) + (-raw*q + 0))) ≤ 0
      rw [Int.neg_mul]
      omega
    · change -1*P + (lo*N + (2*scale*(b*q) + (0*q + 0))) ≤ 0
      unfold scale at *
      omega
    · change 0*P + (1*N + (0*(b*q) + (-limit*q + 0))) ≤ 0
      rw [Int.neg_mul]
      omega
  have h := check_sound ok hx
  change 0*P + (0*N + (2*scale*(b*q) + (-num*q + 0))) ≤ 0 at h
  rw [Int.neg_mul, ← Int.mul_assoc (2*scale)] at h
  exact floor_bound (by decide) (Int.le_of_mul_le_mul_right (by omega) pos)

def Card.num (a : Card) : Int := a.rawMax - mass*a.low

def Card.test (a : Card) : Bool :=
  decide (10 ≤ a.eqs ∧ a.eqs + 6 ≤ a.n ∧ a.n < 1024 ∧ a.low ≤ 0 ∧
          a.num / (2*scale) = a.nextCap ∧ a.nextCap < a.cap) &&
  signs a.n a.eqs a.w &&
  check (rows mass a.rawMax a.low) [1, 1, -a.low] (target a.num) &&
  a.good a.witness && decide (a.score a.witness = a.low)

def Card.atPoint (a : Card) (p : Point) : Bool :=
  decide (p.e = a.e ∧ p.c = a.c ∧ p.width ≤ a.wCap ∧ p.v ≤ a.vCap ∧ a.raw p ≤ a.rawMax)

/-- Incidences for a single price after clearing denominators. All ordinary
rows and the objective must be witnessed by the same multiset. -/
def Incidence (a : Card) (p : Point) (b q : Int) (xs : List Nat) (allowed : Nat → Prop) : Prop :=
  0 < q ∧ (∀ c ∈ xs, allowed c) ∧
  Matches a.n a.eqs (a.rhs p) q (xs.flatMap slices) ∧
  entry (xs.flatMap slices) a.n = -2*(b*q)

def Realizes (a : Card) (p : Point) (b : Int) (allowed : Nat → Prop) : Prop :=
  ∃ (q : Int) (xs : List Nat), Incidence a p b q xs allowed ∧ (xs.length : Int) ≤ mass*q

theorem bound {a : Card} {p : Point} {b : Int} {allowed : Nat → Prop}
    (ok : a.test = true) (hp : a.atPoint p = true)
    (cols : ∀ c, allowed c → a.good c = true)
    (h : Realizes a p b allowed) : b ≤ a.nextCap := by
  obtain ⟨q, xs, ⟨hq, hc, hm, obj⟩, size⟩ := h
  simp only [Card.test, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hn, he, _, _, round, _⟩, hs⟩, checkOk⟩, _⟩, _⟩ := ok
  have hr := Sparse.upper hs hm
  rw [rhs_exact a p (by omega)] at hr
  have hr' := (of_decide_eq_true hp).2.2.2.2
  have leak := column_floor (a := a) (xs := xs) (fun c hmem => cols c (hc c hmem))
  rw [total_priced, obj] at leak
  rw [← round]
  exact adjusted checkOk hq (Int.le_trans hr (Int.mul_le_mul_of_nonneg_right hr' (by omega)))
    leak size

end Erdos151.Order67.Prices34
