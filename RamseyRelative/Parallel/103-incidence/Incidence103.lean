import Init

/-! Cap twelve. See Columns.md for the graph-theoretic inputs. -/

namespace Erdos151.Incidence103

def ext : Nat → Nat → Nat
  | 0, _ => 0
  | 1, _ => 4
  | 2, 0 => 13
  | 2, _ => 10
  | 3, 0 => 26
  | 3, 1 => 20
  | 3, 2 => 18
  | 3, _ => 16
  | _, 0 => 46
  | _, 1 => 36
  | _, 2 => 31
  | _, 3 => 27
  | _, _ => 26

def spend (s b j : Nat) : Nat :=
  let t := s-b
  let a := (j+1)/2 - b - ((t+3)*(t+2)*(t+1)/6 - 1)
  max a (2*a - b*(t+1))

def cost (h p b : Nat) : Int :=
  let s := 12-p
  let j := ext s b
  let w := spend s b j
  let pi : Int := if p = 8 then 0 else if p ≤ 11 then 1 else 2
  let g : Int := 2*(b : Int) + pi - 2*((s : Int)-b)
  8 + 2*(28-(p : Int))*p - 6*h - 2*((p : Int)-h) + 4*j +
    (h : Int)*g + 14*((p : Int)-h) +
    2*((p : Int)*((s : Int)+1-b)+6*b-w) -
    (if p = 9 then (h : Int)-2 else 0) -
    (if h = 8 ∧ p = 8 ∧ b = 0 then 16 else 0)

def bounds (h p b : Nat) : Prop :=
  cost h p b + 25*((h : Int)-8) ≤ 484 ∧
  6*cost h p b - 12*b + 7*((p : Int)-h) + 138*((h : Int)-8) ≤ 2856

instance (h p b : Nat) : Decidable (bounds h p b) := by
  unfold bounds
  infer_instance

set_option maxHeartbeats 1200000 in
private theorem table :
    ∀ i ∈ List.range 5, ∀ j ∈ List.range 5, ∀ b ∈ List.range 5,
      i ≤ j → j+b ≤ 4 → bounds (8+i) (8+j) b := by
  decide

theorem envelope (h p b : Nat) (lo : 8 ≤ h) (hp : h ≤ p)
    (cap : p+b ≤ 12) : bounds h p b := by
  have v := table (h-8) (List.mem_range.mpr (by omega))
    (p-8) (List.mem_range.mpr (by omega))
    b (List.mem_range.mpr (by omega)) (by omega) (by omega)
  rwa [Nat.add_sub_of_le lo, Nat.add_sub_of_le (Nat.le_trans lo hp)] at v

structure Row where
  h : Nat
  p : Nat
  b : Nat
  lo : 8 ≤ h
  hp : h ≤ p
  cap : p+b ≤ 12

def sum (f : Row → Int) (rs : List Row) : Int :=
  (rs.map f).sum

def H (r : Row) := cost r.h r.p r.b
def E (r : Row) : Int := (r.h : Int) - 8
def F (r : Row) : Int := (r.p : Int) - r.h
def B (r : Row) : Int := r.b

theorem aggregate (rs : List Row) :
    sum H rs + 25*sum E rs ≤ 484*(rs.length : Int) ∧
    6*sum H rs - 12*sum B rs + 7*sum F rs + 138*sum E rs ≤
      2856*(rs.length : Int) := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    have a := envelope r.h r.p r.b r.lo r.hp r.cap
    unfold bounds at a
    simp only [sum, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one] at ih ⊢
    simp only [H, E, F, B] at ih ⊢
    omega

theorem order_ceiling (rs : List Row) (n δ l : Int)
    (size : (rs.length : Int) ≤ n) (excess : 16 ≤ sum E rs)
    (nonneg : 0 ≤ δ) (bare : sum B rs ≤ δ + 7*l)
    (hubs : 12*l ≤ 7*(n-(rs.length : Int)) + sum F rs)
    (rows : 8*n*(rs.length : Int) + 2*δ ≤ sum H rs) :
    n ≤ 58 := by
  have both := aggregate rs
  apply Classical.byContradiction
  intro large
  have a := Int.mul_le_mul_of_nonneg_right (show 472 ≤ 8*n by omega)
    (show 0 ≤ (rs.length : Int) by omega)
  have high : n ≤ 59 := by
    apply Classical.byContradiction
    intro hn
    have d := Int.mul_le_mul_of_nonneg_right (show 480 ≤ 8*n by omega)
      (show 0 ≤ (rs.length : Int) by omega)
    have hn' : 100 ≤ n := Int.le_trans (by omega) size
    have aux := Int.mul_le_mul_of_nonneg_right (show 800 ≤ 8*n by omega)
      (show 0 ≤ (rs.length : Int) by omega)
    omega
  omega

#print axioms envelope
#print axioms aggregate
#print axioms order_ceiling

end Erdos151.Incidence103
