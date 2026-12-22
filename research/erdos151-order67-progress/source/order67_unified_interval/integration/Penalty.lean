import Std

/-!
Savings on surviving neighbours during deletion with frozen edge labels.
The rate is paid for a bare neighbour, seven for a marked neighbour.
The remaining credit is charged once to the starting potential.
-/
namespace Erdos151.Order67.Integration.Penalty

def theta (k : Nat) : Nat :=
  if k ≤ 9 then 0 else if k = 10 then 6 else if k = 11 then 16
  else if k = 12 then 30 else 44

def P (w : Nat) := (theta (w/2) + theta ((w+1)/2))/2

/-- Nat subtraction retains only positive excess over the bare rate. -/
def V (rate : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | w+2 => V rate w + (P (w+2) - P w - rate)

private def check (r w : Nat) : Bool :=
  decide ((1 ≤ w → V r (w-1) ≤ V r w ∧ P w + V r (w-1) ≤ P (w-1) + 7 + V r w) ∧
          (2 ≤ w → P w + V r (w-2) ≤ P (w-2) + r + V r w))

set_option maxRecDepth 4000 in
private theorem table : ∀ w : Fin 27, check 6 w = true ∧ check 10 w = true := by
  decide +kernel

theorem step (r w : Nat) (rate : r=6 ∨ r=10) (cap : w ≤ 26) :
    (1 ≤ w → V r (w-1) ≤ V r w ∧ P w + V r (w-1) ≤ P (w-1) + 7 + V r w) ∧
    (2 ≤ w → P w + V r (w-2) ≤ P (w-2) + r + V r w) := by
  obtain ⟨a,b⟩ := table ⟨w,by omega⟩
  rcases rate with rfl|rfl
  · exact of_decide_eq_true a
  · exact of_decide_eq_true b

theorem monotone (r x y : Nat) (rate : r=6 ∨ r=10) (le : x ≤ y) (cap : y ≤ 26) :
    V r x ≤ V r y := by
  induction y with
  | zero => have : x=0 := by omega
            rw [this]
            exact Nat.le_refl _
  | succ y ih =>
    by_cases eq : x = y+1
    · rw [eq]
      exact Nat.le_refl _
    have h := ((step r (y+1) rate cap).1 (by omega)).1
    have h' := ih (by omega) (by omega)
    simpa using Nat.le_trans h' h

/-- b bare and m marked incidences lost at a surviving vertex,
whose final weight is w. Only the weight change matters. -/
theorem telescope (r w b m : Nat) (rate : r=6 ∨ r=10) (cap : w+2*b+m ≤ 26) :
    P (w+2*b+m) + V r w ≤ P w + r*b + 7*m + V r (w+2*b+m) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero,Nat.mul_zero] at *
    induction b with
    | zero => simp
    | succ b ih =>
      have prev := ih (by omega)
      have h := (step r (w+2*(b+1)) rate cap).2 (by omega)
      rw [show w+2*(b+1)-2 = w+2*b by omega] at h
      rw [Nat.mul_succ r]
      omega
  | succ m ih =>
    have prev := ih (by omega)
    have h := ((step r (w+2*b+(m+1)) rate cap).1 (by omega)).2
    rw [show w+2*b+(m+1)-1 = w+2*b+m by omega] at h
    omega

def flag (k b : Nat) := if k ≤ b then 1 else 0

private def pureTest (b : Nat) : Bool :=
  decide (V 10 (2*b) = 4*(flag 12 b + flag 13 b) ∧
          V 6 (2*b) = 4*(flag 11 b + 2*flag 12 b + 2*flag 13 b))

set_option maxRecDepth 4000 in
private theorem pureTable : ∀ b : Fin 14, pureTest b = true := by decide +kernel

theorem pure_values (b : Nat) (cap : b ≤ 13) :
    V 10 (2*b) = 4*(flag 12 b + flag 13 b) ∧
    V 6 (2*b) = 4*(flag 11 b + 2*flag 12 b + 2*flag 13 b) ∧
    V 6 (2*b) ≤ 4*(flag 11 b + 2*flag 12 b + 3*flag 13 b) := by
  have h := pureTable ⟨b,by omega⟩
  unfold pureTest at h
  have p := of_decide_eq_true h
  simp only at p
  omega

theorem small (w : Nat) (cap : w ≤ 21) :
    V 10 w = 0 ∧ V 6 w ≤ 2 ∧ (w ≤ 20 → V 6 w = 0) := by
  have a := monotone 10 w 21 (by omega) cap (by omega)
  have b := monotone 6 w 21 (by omega) cap (by omega)
  have c : V 10 21 = 0 ∧ V 6 21 = 2 ∧ V 6 20 = 0 := by decide +kernel
  refine ⟨by omega,by omega,?_⟩
  intro h
  have d := monotone 6 w 20 (by omega) h (by omega)
  omega

theorem exclude73 (Q X : Nat) (smallX : X ≤ 73)
    (upper : Q + 29*48 ≤ 522*67 + 48*X + 4*38) (lower : 37249 ≤ Q) : False := by
  omega

#print axioms step
#print axioms monotone
#print axioms telescope
#print axioms pure_values
#print axioms small
#print axioms exclude73
end Erdos151.Order67.Integration.Penalty
