import Order67G11PrivateAssignment

/-! Local inequalities for the path count.  The table indexed by d
separates the cost of missing chords from the number of marked contacts. -/
namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

structure Row where
  marked : Bool
  b : Nat
  d : Nat
  r : Nat
  v : Nat
  U : Nat

def Row.Valid (w : Row) : Prop :=
  w.d + w.r ≤ 12 ∧ w.v ≤ w.d ∧
  if w.marked then 1 ≤ w.b ∧ w.b ≤ w.d+1 ∧ w.d+1 ≤ w.b+w.U ∧ w.b+w.U ≤ 11
  else w.d+2=w.b

def Row.C (w : Row) : Nat :=
  if w.r < 2 then 0 else if w.r = 2 then w.v*w.v/4
  else if w.r = 3 then min (w.d*w.d/4) (w.v*w.d-w.v*(w.v+1)/2)
  else w.d*w.d/4

def Row.X (w : Row) : Nat :=
  if w.marked ∧ w.b+w.U ≤ 10 then (w.d+1-w.b)*(w.d+1-w.b)/4 else 0

def Row.a (w : Row) : Nat :=
  if w.marked then 2*w.b+w.U else 2*(w.b-1)

def Row.H (w : Row) : Nat := if w.marked then 0 else 13-w.b

private def price (d : Nat) : Nat :=
  ([0,4,12,24,40,60,80,98,116,136,160,264,312][d]?).getD 0

private theorem price_lower (w : Row) (ok : w.Valid) :
    price w.d + 4*w.C ≤ 4*(w.d*(w.d+1)/2+w.r)+2*w.v+6*w.r := by
  have test : ∀ i j k : Fin 13,
      let d := i.val; let r := j.val; let v := k.val
      d+r ≤ 12 → v ≤ d → price d + 4*(Row.C ⟨false,0,d,r,v,0⟩) ≤
        4*(d*(d+1)/2+r)+2*v+6*r := by
    decide +kernel
  obtain ⟨dr,v,_⟩ := ok
  exact test ⟨w.d,by omega⟩ ⟨w.r,by omega⟩ ⟨w.v,by omega⟩ dr v

private theorem price_upper (w : Row) (ok : w.Valid) :
    10*w.d+7*w.a+6*w.H+4*w.X ≤ price w.d+112 := by
  obtain ⟨dr,v,h⟩ := ok
  by_cases hm : w.marked = true
  · rw [if_pos hm] at h
    have test : ∀ i j : Fin 11, let d := i.val; let b := j.val+1
        b ≤ d+1 →
        (10*d+7*(b+11) ≤ price d+112) ∧
        (d ≤ 9 → 10*d+7*(b+10)+4*((d+1-b)*(d+1-b)/4) ≤ price d+112) := by
      decide +kernel
    have bound := test ⟨w.d,by omega⟩ ⟨w.b-1,by omega⟩
    dsimp only at bound
    rw [Nat.sub_add_cancel h.1] at bound
    specialize bound h.2.1
    simp only [Row.a,Row.H,Row.X,hm,if_true,true_and]
    split <;> omega
  · rw [if_neg hm] at h
    have test : ∀ i : Fin 13, let d := i.val
        10*d+7*(2*(d+2-1))+6*(13-(d+2)) ≤ price d+112 := by
      decide +kernel
    have bound := test ⟨w.d,by omega⟩
    simp only [Row.a,Row.H,Row.X,hm,← h]
    exact bound

theorem scalar (w : Row) (ok : w.Valid) :
    10*w.d+7*w.a+6*w.H+4*w.C+4*w.X ≤
      4*(w.d*(w.d+1)/2+w.r)+2*w.v+6*w.r+112 := by
  have := price_lower w ok
  have := price_upper w ok
  omega

theorem impossible (S : Finset V) (W : V → Row) (size : S.card = 13)
    (ok : ∀ i ∈ S, (W i).Valid) (pairs : (∑ i ∈ S, (W i).d)=80)
    (actual : 186 ≤ ∑ i ∈ S, (W i).a)
    (hidden : (∑ i ∈ S, (W i).r) ≤ ∑ i ∈ S, (W i).H)
    (upper : (∑ i ∈ S, (4*((W i).d*((W i).d+1)/2+(W i).r)+2*(W i).v))
      ≤ 624 + ∑ i ∈ S, (4*(W i).C+4*(W i).X)) : False := by
  have h := sum_le_sum (s := S) fun i hi => scalar _ (ok i hi)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size] at h upper
  omega

#print axioms impossible
end Erdos151.Order67.G11.PrivatePath
