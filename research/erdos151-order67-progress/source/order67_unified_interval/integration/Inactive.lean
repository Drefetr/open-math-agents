import Std

/-!
Adaptive inactive costs in Fibre.cpp. The graph rank and peeling facts
are explicit inputs to the arithmetic. Put removed=0 before peeling.
-/
namespace Erdos151.Order67.Integration.Inactive

def cost (h : Int) : Int :=
  if h = 5 then -40 else if h = 6 then -32 else if h = 7 then -8
  else if h = 8 then 24 else if h = 9 then 68 else if h = 10 then 96
  else 10*h

def five (h : Int) : Int := if h = 5 then 1 else 0

theorem local_bounds (h b : Int) (lo : 5 ≤ h) (hi : h+b ≤ 13)
    (bare : 0 ≤ b ∧ b ≤ 5) :
    cost h ≤ 10*h ∧ cost h ≤ 14*h-44 ∧
    cost h ≤ 28*h-184+4*five h ∧ 8*five h ≤ 13-h ∧
    cost h ≤ 24+44*(5-b)-21*(13-h-b) := by
  unfold cost five
  repeat' first | omega | split

structure Low where
  h : Int
  b : Int
  removed : Int

def ok (v : Low) : Prop :=
  0 ≤ v.b ∧ v.b ≤ 5 ∧ v.h+v.b ≤ 13 ∧ 0 ≤ v.removed ∧ 5 ≤ v.h-v.removed

def total (xs : List Low) (f : Low → Int) := (xs.map f).sum
def adjusted (v : Low) := cost (v.h-v.removed) + 8*v.removed
def n5 (v : Low) := five (v.h-v.removed)
def debt (v : Low) := 5-v.b

theorem aggregate (xs : List Low) (good : ∀ v ∈ xs, ok v) :
    let S := total xs Low.h
    let r : Int := xs.length
    let L := total xs Low.removed
    let t := total xs debt
    let M := total xs adjusted
    let F := total xs n5
    M ≤ 10*S-2*L ∧ M ≤ 14*S-44*r-6*L ∧
    M ≤ 28*S-184*r+4*F-20*L ∧ 8*F ≤ 13*r-S+L ∧
    M ≤ 24*r+21*(S-8*r)+23*t-13*L := by
  induction xs with
  | nil => simp [total]
  | cons v xs ih =>
    have tail := ih (fun x hx => good x (by simp [hx]))
    have hv := good v (by simp)
    unfold ok at hv
    have hp := local_bounds (v.h-v.removed) v.b (by omega) (by omega) (by omega)
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,
      Int.natCast_add,Int.natCast_one] at *
    unfold adjusted n5 debt at *
    omega

/-- lost is only a lower bound on removed incidences, so the floor
term must be combined with its negative linear correction. -/
theorem fibre (xs : List Low) (good : ∀ v ∈ xs, ok v)
    (small lost : Int) (rank : small ≤ total xs adjusted)
    (loss : 0 ≤ lost ∧ lost ≤ total xs Low.removed) :
    let S := total xs Low.h
    let r : Int := xs.length
    let t := total xs debt
    small ≤ 10*S-2*lost ∧ small ≤ 14*S-44*r-6*lost ∧
    small ≤ 28*S-184*r+4*((13*r-S+lost)/8)-20*lost ∧
    max 0 ((small-24*r-21*(S-8*r)+13*lost+22)/23) ≤ t := by
  have h := aggregate xs good
  have nonneg : 0 ≤ total xs debt := by
    clear rank loss h
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      have hx := good x (by simp)
      have tl := ih (fun v hv => good v (by simp [hv]))
      simp only [total, List.map_cons, List.sum_cons, debt, ok] at *
      omega
  omega

#print axioms local_bounds
#print axioms aggregate
#print axioms fibre
end Erdos151.Order67.Integration.Inactive
