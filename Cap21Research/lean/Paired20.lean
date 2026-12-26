import TrialBudget

/-! Each inactive row carries one degree d on each side. A d1 entry
    counts one active survivor on each side. Expanding these entries
    gives exactly the six groups used by weak duality. -/
namespace Erdos151.Cap20.Limit
open Erdos151.Adaptive Erdos151.Adaptive.Trial Role

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def copies (a : ℕ × Sample) : Profile :=
  if a.2.role = idle then [a,(2*a.1,⟨d0,⟨0,0,0,0,false⟩,0,0,a.2.d⟩)]
  else if a.2.role = d1 then [(2*a.1,a.2)] else [a]

def assigned (L : Profile) : Bool :=
  L.all fun a => decide (0 < a.1 ∧ a.2.role ≠ d0 ∧ (a.2.role = idle →
    2*(a.2.x.h : ℤ) + a.2.x.r ≤ 2*a.2.d ∧ 2*(a.2.d : ℤ) ≤ a.2.x.width))

theorem all_cuts {L : Profile} (ok : assigned L) (r : ℤ) :
    ws (L.flatMap copies) (fun y => charge r (decide (y.role = idle)) (decide (y.role = d0)) y.x y.d) ≤ 0 := by
  induction L with
  | nil => simp [ws]
  | cons a L ih =>
    rw [assigned,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨head,tail⟩ := ok
    have h := of_decide_eq_true head
    have t := ih tail
    unfold ws at t ⊢
    rw [List.flatMap_cons,List.map_append,List.sum_append]
    refine add_nonpos ?_ t
    by_cases hi : a.2.role = idle
    · have b := (h.2.2 hi).2
      have u : gap (2*r) a.2.x.width ≤ 2*gap r a.2.d := by unfold gap; omega
      have l := mul_le_mul_of_nonneg_left u (Int.natCast_nonneg a.1)
      simp [copies,hi,charge]
      linarith only [l]
    · by_cases ht : a.2.role = d1 <;> simp [copies,hi,ht,h.2.1,charge]

def paired (n : ℕ) (L : Profile) : Prop :=
  assigned L ∧ feasible n 1 (L.flatMap copies) ∧ Trial.parity (hostSum L) ∧
  initialMax L ∧ sideTest n (L.flatMap copies)

instance (n : ℕ) (L : Profile) : Decidable (paired n L) := by
  unfold paired sideTest
  infer_instance

#print axioms all_cuts

def pairs160 : Profile := [
  (24,⟨stay,⟨8,12,1,8,true⟩,0,0,0⟩),
  (4,⟨stay,⟨11,9,6,11,true⟩,0,0,0⟩),
  (7,⟨stay,⟨19,1,1,18,true⟩,0,0,0⟩),
  (5,⟨stay,⟨20,0,0,18,true⟩,0,0,0⟩),
  (3,⟨stay,⟨20,0,0,19,true⟩,0,0,0⟩),
  (2,⟨pre,⟨8,12,3,8,true⟩,0,11,0⟩),
  (1,⟨pre,⟨8,12,3,8,true⟩,0,12,0⟩),
  (1,⟨pre,⟨8,12,4,8,true⟩,0,8,0⟩),
  (2,⟨pre,⟨9,11,2,9,true⟩,1,9,0⟩),
  (2,⟨pre,⟨9,11,3,9,true⟩,1,8,0⟩),
  (3,⟨pre,⟨9,11,3,9,true⟩,1,11,0⟩),
  (2,⟨pre,⟨11,9,3,11,true⟩,3,9,0⟩),
  (1,⟨pre,⟨12,8,1,12,true⟩,0,7,0⟩),
  (6,⟨pre,⟨14,6,1,14,true⟩,0,6,0⟩),
  (3,⟨pre,⟨14,6,1,14,true⟩,1,6,0⟩),
  (1,⟨pre,⟨15,5,2,15,true⟩,7,5,0⟩),
  (1,⟨pre,⟨17,3,1,17,true⟩,9,3,0⟩),
  (1,⟨pre,⟨20,0,0,18,true⟩,3,0,0⟩),
  (1,⟨last,⟨20,0,0,18,true⟩,0,0,0⟩),
  (5,⟨idle,⟨0,15,3,0,false⟩,0,0,15⟩),
  (13,⟨idle,⟨0,17,5,0,false⟩,0,0,17⟩),
  (2,⟨idle,⟨0,18,5,0,false⟩,0,0,17⟩),
  (8,⟨idle,⟨0,18,6,0,false⟩,0,0,16⟩),
  (43,⟨idle,⟨0,19,5,0,false⟩,0,0,16⟩),
  (17,⟨idle,⟨0,19,5,0,false⟩,0,0,18⟩),
  (2,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩),
  (25,⟨d1,⟨0,0,0,0,false⟩,0,0,11⟩),
  (17,⟨d1,⟨0,0,0,0,false⟩,0,0,12⟩),
  (1,⟨d1,⟨0,0,0,0,false⟩,0,0,13⟩)]

theorem paired160 : paired 160 pairs160 := by decide +kernel

theorem paired_block160 (b : Bid) :
    Scalar.accepts (atOrder 160) b 70 26 (-18) = false :=
  obstruction paired160.2.1 b

#print axioms paired160
#print axioms paired_block160

def pairs161 : Profile := [
  (23,⟨stay,⟨8,12,1,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨11,9,6,11,true⟩,0,0,0⟩),
  (7,⟨stay,⟨14,6,3,14,true⟩,0,0,0⟩),
  (2,⟨stay,⟨17,3,1,16,true⟩,0,0,0⟩),
  (10,⟨stay,⟨20,0,0,18,true⟩,0,0,0⟩),
  (1,⟨pre,⟨8,12,2,8,true⟩,0,10,0⟩),
  (2,⟨pre,⟨8,12,2,8,true⟩,0,12,0⟩),
  (4,⟨pre,⟨8,12,3,8,true⟩,0,9,0⟩),
  (1,⟨pre,⟨8,12,3,8,true⟩,0,11,0⟩),
  (2,⟨pre,⟨9,11,2,9,true⟩,1,9,0⟩),
  (1,⟨pre,⟨11,9,1,11,true⟩,0,8,0⟩),
  (3,⟨pre,⟨11,9,3,11,true⟩,3,9,0⟩),
  (3,⟨pre,⟨13,7,1,13,true⟩,1,6,0⟩),
  (1,⟨pre,⟨14,6,1,14,true⟩,0,5,0⟩),
  (3,⟨pre,⟨14,6,1,14,true⟩,0,6,0⟩),
  (2,⟨pre,⟨14,6,3,14,true⟩,6,6,0⟩),
  (2,⟨pre,⟨20,0,0,17,true⟩,3,0,0⟩),
  (1,⟨pre,⟨20,0,0,18,true⟩,2,0,0⟩),
  (1,⟨last,⟨20,0,0,18,true⟩,0,0,0⟩),
  (7,⟨idle,⟨0,15,3,0,false⟩,0,0,15⟩),
  (1,⟨idle,⟨0,15,4,0,false⟩,0,0,15⟩),
  (1,⟨idle,⟨0,17,4,0,false⟩,0,0,16⟩),
  (1,⟨idle,⟨0,17,5,0,false⟩,0,0,16⟩),
  (2,⟨idle,⟨0,17,5,0,false⟩,0,0,17⟩),
  (19,⟨idle,⟨0,18,6,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,18,6,0,false⟩,0,0,18⟩),
  (36,⟨idle,⟨0,19,5,0,false⟩,0,0,16⟩),
  (19,⟨idle,⟨0,19,5,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨2,18,5,2,false⟩,0,0,18⟩),
  (3,⟨idle,⟨10,9,0,10,false⟩,0,0,14⟩),
  (43,⟨d1,⟨0,0,0,0,false⟩,0,0,12⟩)]

theorem paired161 : paired 161 pairs161 := by decide +kernel

theorem paired_block161 (b : Bid) :
    Scalar.accepts (atOrder 161) b 70 26 (-18) = false :=
  obstruction paired161.2.1 b

#print axioms paired161
#print axioms paired_block161

end Erdos151.Cap20.Limit
