import Order67G11FlowSpec

/-! A deletion certificate supplies a lower bound at the current number
of deletions, live cardinality, internal excess and bare shortfall.
A certified step must cover every possible surviving state. -/
namespace Erdos151.Order67.G11Core.Tide

abbrev Goal := Nat → Nat → Nat → Nat → Nat → Prop

structure Legal (u i t e d : Nat) : Prop where
  low : 21 ≤ t
  high : t ≤ 43
  energy : t + e + 9*i ≤ 99
  even : e % 2 = 0
  minimum : 8 ≤ e
  debt : e ≤ d
  cap : d ≤ 5*t
  dense : e ≤ 5*u
  contacts : 2*t ≤ 10*u + e
  density : 14*t ≤ 48*e
  five : e ≤ 9 → 5 ≤ u

def triangle : Nat → Nat
  | 1 => 312
  | 2 => 299
  | 3 => 285
  | 4 => 272
  | 5 => 258
  | 6 => 244
  | 7 => 234
  | 8 => 223
  | 9 => 212
  | 10 => 201
  | _ => 0

def drop (c q : Nat) := if 21 ≤ c then 8 else max (8+q) (8*c+2*q-2*(c*c/3))

def admissible (u i t e d v : Nat) (B : Goal) (q y r : Nat) : Prop :=
  v ≤ 36-4*y+2*q + 4*triangle (i+1) ∧
  ∀ c e' d', r+1 ≤ c → Legal u (i+1) (t-c) e' d' →
    e' + drop c q ≤ e → d' ≤ d+5-2*y →
    B (i+1) (t-c) e' d' (v-(36-4*y+2*q))

def Rule (u t e d : Nat) (P : Nat → Nat → Nat → Prop) : Prop :=
  let U := min t (min u e)
  (∃ a b m h z : Nat,
    (∀ q y, q ≤ y → y ≤ 5 → ¬ P q y 0 → (if q=0 then m else h) + b*q ≤ a*y + z) ∧
    a*d + z*t < (t-U)*m + U*min m h + b*e) ∨
  (∃ r k : Nat, r ≤ 2 ∧ 0 < k ∧ k ≤ dynamicCount r t U e ∧
    ∀ y, y ≤ 5 → y ≤ d/k → P 0 y r) ∨
  (∃ r k : Nat, r ≤ 2 ∧ 0 < k ∧ k ≤ dynamicCount r t U e ∧
    ∀ q y, q ≤ y → y ≤ 5 → y-q ≤ (d-e)/k → P q y r)

def Closed (u : Nat) (B : Goal) : Prop :=
  ∀ i t e d v, Legal u i t e d → B i t e d v → Rule u t e d (admissible u i t e d v B)

end Erdos151.Order67.G11Core.Tide
