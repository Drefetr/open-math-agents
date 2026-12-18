import Std

/-! Arithmetic transfer for the inactive-low projection. All graph inequalities
    are explicit hypotheses. No graph deletion is assumed. -/
namespace Order67.Inactive

theorem incidence (a r E D u i m bAA bAI bAB mAI mAB mII mIB sI δ K : Int)
    (bare : 2*bAA + bAI + bAB = 5*a-D)
    (marked : 2*i + mAI + mAB = D-E-u)
    (inactive : 2*mII + mAI + mIB = 7*r+δ-sI)
    (contact : K = bAI+bAB+mAI+mAB) (defm : m = mAI+mAB) :
    D = E+2*i+m+u ∧ K = 5*a-E-2*i-u-2*bAA ∧
    mAB+mIB = m+7*r+δ-sI-2*mAI-2*mII := by omega

theorem contact (H a r E D Q ρ i m u bAA bAI bAB mAI mAB : Int)
    (size : H+a+r=67) (debt : D=E+2*i+m+u)
    (bare : 2*bAA+bAI+bAB=5*a-D) (marked : mAI+mAB=m)
    (floor : 11*E+Q+6*ρ+18*i+6*m+u+8*bAI+2*mAI ≤ 6*a+3*H+5*bAB+3*mAB) :
    16*E+Q+6*ρ+28*i+8*m+6*u+10*bAA+13*bAI+5*mAI ≤ 28*a+201-3*r := by
  omega

theorem reducedContact (H a r E D Q ρ i m u bAA bAI bAB mAI mAB : Int)
    (size : H+a+r=67) (debt : D=E+2*i+m+u)
    (bare : 2*bAA+bAI+bAB=5*a-D) (marked : mAI+mAB=m)
    (floor : 2*(11*E+Q+6*ρ+18*i+6*m+u+8*bAI+2*mAI) ≤ 2*(6*a+3*H+5*bAB)-mAB) :
    2*(16*E+Q+6*ρ+28*i+6*u+10*bAA+13*bAI)+23*m+3*mAI ≤ 2*(28*a+201-3*r) := by
  omega

def fee (d : Int) : Int :=
  if d=1 then 24 else if d=2 then 68 else if d=3 then 96 else 10*d+70

def envelope (r d : Int) : Int :=
  min (min (44*d-20*r) (28*d+12*r)) (min (14*d+54*r) (10*d+70*r))

theorem step (r d x : Int) (h : 1 ≤ x ∧ x ≤ 6) :
    envelope r d + fee x ≤ envelope (r+1) (d+x) := by
  unfold fee envelope
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem total (xs : List Int) (h : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 6) :
    (xs.map fee).sum ≤ envelope xs.length xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hi := ih (fun y hy => h y (by simp [hy]))
    have hs := step xs.length xs.sum x (h x (by simp))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.cast_ofNat_Int]
    rw [Int.add_comm x xs.sum]
    omega

theorem forcedLoss (x : Int) (h : 3 ≤ x ∧ x ≤ 6) :
    fee x + 16 ≤ 44*x-20 := by
  unfold fee
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

/-- q denotes the ambient edge count on the 24 positions. The three
    alternatives encode the Turán increments and the coverage caps. -/
theorem overlap (s q z : Int)
    (input : (s=1 ∧ 2*q-192+8 ≤ z ∧ z ≤ 30) ∨
             (s=2 ∧ 2*q-192+14 ≤ z ∧ z ≤ 34) ∨
             (s=3 ∧ 2*q-192+18 ≤ z ∧ z ≤ 40)) (floor : q ≥ 106) :
    q ≤ 107 ∧ (s=2 → q=106 ∧ z=34) ∧ (s=3 → q=107 → z=40) := by
  omega

#print axioms incidence
#print axioms contact
#print axioms reducedContact
#print axioms total
#print axioms forcedLoss
#print axioms overlap
end Order67.Inactive
