import Std

/-!
Exact decomposition of the integrated score Q and a cut using induced e.
The rank and low-incidence hypotheses of the cut are kept explicit.
-/
namespace Erdos151.Order67.Integration.JointScore

structure Degree where
  b : Nat
  h : Nat

def admissible (v : Degree) : Prop :=
  v.b + v.h ≤ 13 ∧ (v.h = 0 ∨ 5 ≤ v.h)

def theta (k : Nat) : Nat :=
  if k ≤ 9 then 0 else if k = 10 then 6 else if k = 11 then 16
  else if k = 12 then 30 else 44

def score (v : Degree) : Nat :=
  let w := 2*v.b+v.h
  29*w - (theta (w/2) + theta ((w+1)/2))/2

def debt (v : Degree) : Nat := 5-v.b
def slack (v : Degree) : Nat := if v.b ≤ 5 then 13-(v.b+v.h) else 0
def excess (v : Degree) : Nat := v.b-9
def atLeast (k : Nat) (v : Degree) : Nat := if k ≤ v.b then 1 else 0
def mixed (k : Nat) (v : Degree) : Nat := if 6 ≤ v.b ∧ v.h = k then 1 else 0

/-- Cost relative to a pure nine, or to a mixed high saturating degree 13. -/
def loss (v : Degree) : Nat :=
  if v.b ≤ 5 then 0
  else if v.h = 0 then 58*(9-v.b)
  else if v.h = 5 ∧ v.b = 6 then 105
  else if v.h = 5 ∧ v.b = 7 then 50
  else if v.h = 6 ∧ v.b = 6 then 52
  else 0

private def test (b h : Nat) : Bool :=
  let v : Degree := ⟨b,h⟩
  decide (b+h ≤ 13 ∧ (h=0 ∨ 5≤h) →
     score v + 29*(debt v + slack v) + loss v =
       522 + 44*excess v + 8*atLeast 10 v + 4*atLeast 11 v +
       76*mixed 5 v + 52*mixed 6 v + 26*mixed 7 v)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
private theorem table : ∀ b h : Fin 14, test b h = true := by decide +kernel

theorem point (v : Degree) (h : admissible v) :
    score v + 29*(debt v + slack v) + loss v =
      522 + 44*excess v + 8*atLeast 10 v + 4*atLeast 11 v +
      76*mixed 5 v + 52*mixed 6 v + 26*mixed 7 v := by
  unfold admissible at h
  exact of_decide_eq_true (table ⟨v.b, by omega⟩ ⟨v.h, by omega⟩) h

def total (vs : List Degree) (f : Degree → Nat) : Nat := (vs.map f).sum

theorem decomposition (vs : List Degree) (ok : ∀ v ∈ vs, admissible v) :
    total vs score + 29*(total vs debt + total vs slack) + total vs loss =
      522*vs.length + 44*total vs excess + 8*total vs (atLeast 10) +
      4*total vs (atLeast 11) + 76*total vs (mixed 5) +
      52*total vs (mixed 6) + 26*total vs (mixed 7) := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    have localEq := point v (ok v (by simp))
    have tailEq := ih (fun y hy => ok y (by simp [hy]))
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem count (vs : List Degree) (ok : ∀ v ∈ vs, admissible v) :
    total vs (atLeast 10) + total vs (mixed 5) +
    total vs (mixed 6) + total vs (mixed 7) ≤ total vs (atLeast 6) := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    have h := ok v (by simp)
    have tailLe := ih (fun y hy => ok y (by simp [hy]))
    unfold admissible at h
    have localLe : atLeast 10 v + mixed 5 v + mixed 6 v + mixed 7 v ≤ atLeast 6 v := by
      unfold atLeast mixed
      repeat' first | omega | split
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

def lowMarked (v : Degree) : Nat := if v.b ≤ 5 then v.h else 0

theorem low_balance (vs : List Degree) (ok : ∀ v ∈ vs, admissible v) :
    total vs lowMarked + total vs slack + 8*total vs (atLeast 6) =
    8*vs.length + total vs debt := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    have h := ok v (by simp)
    have tail := ih (fun y hy => ok y (by simp [hy]))
    unfold admissible at h
    have pointEq :
        lowMarked v + slack v + 8*atLeast 6 v = 8+debt v := by
      unfold lowMarked slack atLeast debt
      repeat' first | omega | split
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

/-- e is the induced marked excess on A, c counts marked high-to-low
edges (c5, c6 for highs with h=5,6), and m counts internal low marked
edges having at least one inactive endpoint. Written as a lower bound on
incidences so any certified lower bounds on c5, c6 and m work as well. -/
theorem cut (vs : List Degree) (a e r c c5 c6 m : Nat)
    (ok : ∀ v ∈ vs, admissible v)
    (size : a + r + total vs (atLeast 6) = vs.length)
    (rank : 32*(5*total vs (mixed 5) + 4*total vs (mixed 6) + total vs (mixed 7))
        + 8*c5 + 5*c6 ≤ 40*c)
    (inc : 8*a + e + c + 2*m ≤ total vs lowMarked) :
    2*total vs score + 13*total vs debt + 103*total vs slack + 45*e +
      44*total vs (mixed 5) + 56*total vs (mixed 6) + 2*total vs loss +
      9*c5 + (45*c6+7)/8 + 90*m ≤
    1044*vs.length + 88*total vs excess + 16*total vs (atLeast 6) +
      8*total vs (atLeast 11) + 360*r := by
  have eq := decomposition vs ok
  have cnt := count vs ok
  have bl := low_balance vs ok
  omega

#print axioms point
#print axioms decomposition
#print axioms low_balance
#print axioms cut
end Erdos151.Order67.Integration.JointScore
