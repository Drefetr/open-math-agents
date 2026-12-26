import TrialBudget

/-! Each inactive row carries one degree d on each side. A d1 entry
    counts one active survivor on each side. Expanding these entries
    gives exactly the six groups used by weak duality. -/
namespace Erdos151.Cap21.Limit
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

def hostSum (L : Profile) (f : Erdos151.GeneralLower.PaidDeletion.DirectBand.CutRow → ℤ) : ℤ :=
  ws L (fun y => if y.graph then f y.x else 0)

def initialMax (L : Profile) : Bool :=
  L.any fun a => decide (a.2.role = Role.pre ∧ a.2.e = a.2.x.excess ∧ a.2.B = a.2.x.b) &&
    L.all fun b => decide (b.2.onSet → Trial.initial b.2.x ≤ Trial.initial a.2.x)

def half (L : Profile) : Profile :=
  (L.filter fun a => decide (¬ a.2.graph)).map fun a => (a.1/2,a.2)

def sideTest (n : ℕ) (L : Profile) : Prop :=
  (L.all fun a => decide (¬ a.2.graph → 2 ∣ a.1)) ∧
  count (half L) d0 = n-94 ∧ count (half L) d1 = 58 ∧
  2 ∣ ws (half L) (fun y => y.d) ∧ 0 ≤ ws (half L) (fun y => y.z n)

def paired (n : ℕ) (L : Profile) : Prop :=
  assigned L ∧ feasible n 1 (L.flatMap copies) ∧ Trial.parity (hostSum L) ∧
  initialMax L ∧ sideTest n (L.flatMap copies)

instance (n : ℕ) (L : Profile) : Decidable (paired n L) := by
  unfold paired sideTest
  infer_instance

#print axioms all_cuts

def pairs173 : Profile := [
  (19,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (14,⟨stay,⟨8,13,4,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨16,5,5,16,true⟩,0,0,0⟩),
  (22,⟨stay,⟨21,0,0,19,true⟩,0,0,0⟩),
  (2,⟨stay,⟨21,0,0,20,true⟩,0,0,0⟩),
  (1,⟨pre,⟨8,13,7,8,true⟩,0,13,0⟩),
  (5,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (11,⟨pre,⟨10,11,5,10,true⟩,1,6,0⟩),
  (11,⟨pre,⟨10,11,5,10,true⟩,2,11,0⟩),
  (1,⟨pre,⟨13,8,5,13,true⟩,5,8,0⟩),
  (5,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨19,2,2,19,true⟩,11,2,0⟩),
  (1,⟨last,⟨21,0,0,19,true⟩,0,0,0⟩),
  (47,⟨idle,⟨0,19,7,0,false⟩,0,0,15⟩),
  (25,⟨idle,⟨0,19,8,0,false⟩,0,0,19⟩),
  (1,⟨idle,⟨2,19,7,2,false⟩,0,0,17⟩),
  (3,⟨idle,⟨2,19,8,2,false⟩,0,0,15⟩),
  (2,⟨idle,⟨13,5,0,13,false⟩,0,0,11⟩),
  (1,⟨idle,⟨14,4,0,14,false⟩,0,0,11⟩),
  (44,⟨d1,⟨0,0,0,0,false⟩,0,0,11⟩),
  (1,⟨d1,⟨0,0,0,0,false⟩,0,0,13⟩),
  (13,⟨d1,⟨0,0,0,0,false⟩,0,0,14⟩)]

theorem paired173 : paired 173 pairs173 := by decide +kernel

theorem paired_block173 (b : Bid) :
    Scalar.accepts (atOrder 173) b 94 35 (-20) = false :=
  obstruction paired173.2.1 b

#print axioms paired173
#print axioms paired_block173

def pairs174 : Profile := [
  (24,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (15,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (19,⟨stay,⟨21,0,0,19,true⟩,0,0,0⟩),
  (4,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (3,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (1,⟨pre,⟨8,13,6,8,true⟩,0,7,0⟩),
  (1,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (5,⟨pre,⟨9,12,5,9,true⟩,1,7,0⟩),
  (3,⟨pre,⟨9,12,5,9,true⟩,1,11,0⟩),
  (2,⟨pre,⟨10,11,5,10,true⟩,2,11,0⟩),
  (2,⟨pre,⟨13,8,6,13,true⟩,5,8,0⟩),
  (5,⟨pre,⟨15,6,4,15,true⟩,0,6,0⟩),
  (2,⟨pre,⟨15,6,5,15,true⟩,7,6,0⟩),
  (1,⟨pre,⟨20,1,1,18,true⟩,2,1,0⟩),
  (1,⟨pre,⟨21,0,0,19,true⟩,2,0,0⟩),
  (5,⟨pre,⟨21,0,0,19,true⟩,3,0,0⟩),
  (1,⟨last,⟨21,0,0,19,true⟩,0,0,0⟩),
  (48,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (25,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (3,⟨idle,⟨2,19,8,2,false⟩,0,0,17⟩),
  (2,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (2,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩),
  (10,⟨d1,⟨0,0,0,0,false⟩,0,0,10⟩),
  (1,⟨d1,⟨0,0,0,0,false⟩,0,0,11⟩),
  (47,⟨d1,⟨0,0,0,0,false⟩,0,0,12⟩)]

theorem paired174 : paired 174 pairs174 := by decide +kernel

theorem paired_block174 (b : Bid) :
    Scalar.accepts (atOrder 174) b 94 35 (-20) = false :=
  obstruction paired174.2.1 b

#print axioms paired174
#print axioms paired_block174

def pairs175 : Profile := [
  (39,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (3,⟨stay,⟨19,2,2,17,true⟩,0,0,0⟩),
  (16,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (9,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (3,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (3,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨12,9,2,12,true⟩,0,7,0⟩),
  (1,⟨pre,⟨12,9,2,12,true⟩,1,7,0⟩),
  (2,⟨pre,⟨13,8,3,13,true⟩,5,8,0⟩),
  (3,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (4,⟨pre,⟨15,6,2,14,true⟩,0,6,0⟩),
  (1,⟨pre,⟨15,6,3,15,true⟩,7,6,0⟩),
  (1,⟨pre,⟨20,1,1,18,true⟩,2,1,0⟩),
  (3,⟨pre,⟨21,0,0,18,true⟩,2,0,0⟩),
  (3,⟨pre,⟨21,0,0,18,true⟩,3,0,0⟩),
  (1,⟨pre,⟨21,0,0,19,true⟩,3,0,0⟩),
  (1,⟨last,⟨21,0,0,18,true⟩,0,0,0⟩),
  (13,⟨idle,⟨0,19,6,0,false⟩,0,0,16⟩),
  (25,⟨idle,⟨0,19,8,0,false⟩,0,0,14⟩),
  (27,⟨idle,⟨0,19,8,0,false⟩,0,0,19⟩),
  (1,⟨idle,⟨2,19,8,2,false⟩,0,0,14⟩),
  (11,⟨idle,⟨2,19,9,2,false⟩,0,0,15⟩),
  (3,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩),
  (1,⟨idle,⟨13,5,0,13,false⟩,0,0,11⟩),
  (57,⟨d1,⟨0,0,0,0,false⟩,0,0,13⟩),
  (1,⟨d1,⟨0,0,0,0,false⟩,0,0,16⟩)]

theorem paired175 : paired 175 pairs175 := by decide +kernel

theorem paired_block175 (b : Bid) :
    Scalar.accepts (atOrder 175) b 94 35 (-20) = false :=
  obstruction paired175.2.1 b

#print axioms paired175
#print axioms paired_block175

def pairs176 : Profile := [
  (39,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨12,9,6,12,true⟩,0,0,0⟩),
  (18,⟨stay,⟨21,0,0,19,true⟩,0,0,0⟩),
  (4,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (1,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (1,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (4,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (2,⟨pre,⟨9,12,4,9,true⟩,1,11,0⟩),
  (3,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (4,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (2,⟨pre,⟨13,8,4,13,true⟩,5,8,0⟩),
  (1,⟨pre,⟨14,7,3,14,true⟩,6,7,0⟩),
  (9,⟨pre,⟨15,6,3,15,true⟩,0,6,0⟩),
  (1,⟨pre,⟨15,6,3,15,true⟩,7,6,0⟩),
  (1,⟨pre,⟨16,5,2,16,true⟩,8,5,0⟩),
  (2,⟨pre,⟨19,2,2,18,true⟩,1,2,0⟩),
  (1,⟨last,⟨21,0,0,19,true⟩,0,0,0⟩),
  (3,⟨idle,⟨0,19,7,0,false⟩,0,0,16⟩),
  (1,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (33,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (40,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (2,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (3,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (43,⟨d1,⟨0,0,0,0,false⟩,0,0,12⟩),
  (15,⟨d1,⟨0,0,0,0,false⟩,0,0,14⟩)]

theorem paired176 : paired 176 pairs176 := by decide +kernel

theorem paired_block176 (b : Bid) :
    Scalar.accepts (atOrder 176) b 94 35 (-20) = false :=
  obstruction paired176.2.1 b

#print axioms paired176
#print axioms paired_block176

def pairs177 : Profile := [
  (4,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (35,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨12,9,7,12,true⟩,0,0,0⟩),
  (18,⟨stay,⟨21,0,0,19,true⟩,0,0,0⟩),
  (2,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (4,⟨pre,⟨8,13,5,8,true⟩,0,8,0⟩),
  (4,⟨pre,⟨8,13,5,8,true⟩,0,13,0⟩),
  (4,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (2,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (3,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨10,11,5,10,true⟩,2,11,0⟩),
  (2,⟨pre,⟨12,9,4,12,true⟩,0,7,0⟩),
  (2,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (1,⟨pre,⟨15,6,2,15,true⟩,7,6,0⟩),
  (3,⟨pre,⟨15,6,3,15,true⟩,0,6,0⟩),
  (1,⟨pre,⟨16,5,3,15,true⟩,0,5,0⟩),
  (1,⟨pre,⟨17,4,1,16,true⟩,1,4,0⟩),
  (3,⟨pre,⟨21,0,0,19,true⟩,2,0,0⟩),
  (2,⟨pre,⟨21,0,0,19,true⟩,3,0,0⟩),
  (1,⟨last,⟨21,0,0,19,true⟩,0,0,0⟩),
  (3,⟨idle,⟨0,19,7,0,false⟩,0,0,15⟩),
  (1,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (28,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (40,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (2,⟨idle,⟨2,19,7,2,false⟩,0,0,15⟩),
  (6,⟨idle,⟨2,19,8,2,false⟩,0,0,15⟩),
  (1,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩),
  (1,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (1,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩),
  (13,⟨d1,⟨0,0,0,0,false⟩,0,0,11⟩),
  (24,⟨d1,⟨0,0,0,0,false⟩,0,0,13⟩),
  (21,⟨d1,⟨0,0,0,0,false⟩,0,0,14⟩)]

theorem paired177 : paired 177 pairs177 := by decide +kernel

theorem paired_block177 (b : Bid) :
    Scalar.accepts (atOrder 177) b 94 35 (-20) = false :=
  obstruction paired177.2.1 b

#print axioms paired177
#print axioms paired_block177

/-- Quarter weights at 178. This checks the pointwise budget after
    matching the two side degrees. Integrality at 178 is left open. -/
def pairs178 : Profile := [
  (36,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (117,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (19,⟨stay,⟨12,9,6,12,true⟩,0,0,0⟩),
  (15,⟨stay,⟨17,0,0,17,true⟩,0,0,0⟩),
  (1,⟨stay,⟨20,1,0,18,true⟩,0,0,0⟩),
  (44,⟨stay,⟨21,0,0,19,true⟩,0,0,0⟩),
  (4,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (3,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (12,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (2,⟨pre,⟨8,13,3,8,true⟩,0,13,0⟩),
  (13,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (13,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (2,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (12,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨11,10,4,11,true⟩,0,8,0⟩),
  (7,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (1,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (2,⟨pre,⟨12,9,3,12,true⟩,0,8,0⟩),
  (8,⟨pre,⟨12,9,3,12,true⟩,4,9,0⟩),
  (2,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (8,⟨pre,⟨15,6,1,15,true⟩,1,6,0⟩),
  (16,⟨pre,⟨15,6,2,15,true⟩,0,6,0⟩),
  (5,⟨pre,⟨15,6,2,15,true⟩,7,6,0⟩),
  (1,⟨pre,⟨16,5,2,16,true⟩,8,5,0⟩),
  (2,⟨pre,⟨18,3,1,17,true⟩,1,3,0⟩),
  (10,⟨pre,⟨21,0,0,19,true⟩,2,0,0⟩),
  (16,⟨pre,⟨21,0,0,19,true⟩,3,0,0⟩),
  (4,⟨last,⟨21,0,0,19,true⟩,0,0,0⟩),
  (53,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (72,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (189,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (10,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (6,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩),
  (2,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (4,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩),
  (144,⟨d1,⟨0,0,0,0,false⟩,0,0,13⟩),
  (88,⟨d1,⟨0,0,0,0,false⟩,0,0,14⟩)]

theorem paired178 :
    assigned pairs178 ∧ feasible 178 4 (pairs178.flatMap copies) ∧ initialMax pairs178 :=
  by decide +kernel

theorem paired_block178 (b : Bid) :
    Scalar.accepts (atOrder 178) b 94 35 (-20) = false :=
  obstruction paired178.2.1 b

#print axioms paired178
#print axioms paired_block178

end Erdos151.Cap21.Limit
