import MarkedProfiles

/-! A full-domain order-178 joint profile with the marked-edge cut.
    All multiplicities are numerators with denominator 2. -/

namespace Erdos151.Cap21.Limit
open Role Erdos151.Adaptive.Trial

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def EdgeHalf178Hosts : Profile := [
  (4,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (74,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (6,⟨stay,⟨12,9,6,12,true⟩,0,0,0⟩),
  (2,⟨stay,⟨14,7,5,14,true⟩,0,0,0⟩),
  (30,⟨stay,⟨21,0,0,19,true⟩,0,0,0⟩),
  (17,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (69,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (73,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (4,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (4,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩),
  (1,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩),
  (2,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (1,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (3,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (8,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (3,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (7,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (5,⟨pre,⟨9,12,3,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨9,12,4,9,true⟩,0,8,0⟩),
  (2,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (6,⟨pre,⟨12,9,3,12,true⟩,1,6,0⟩),
  (4,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (1,⟨pre,⟨15,6,1,15,true⟩,1,5,0⟩),
  (2,⟨pre,⟨15,6,1,15,true⟩,1,6,0⟩),
  (8,⟨pre,⟨15,6,3,15,true⟩,0,6,0⟩),
  (2,⟨pre,⟨15,6,3,15,true⟩,7,6,0⟩),
  (1,⟨pre,⟨16,5,2,16,true⟩,8,5,0⟩),
  (1,⟨pre,⟨16,5,3,16,true⟩,0,5,0⟩),
  (2,⟨pre,⟨17,3,1,17,true⟩,1,3,0⟩),
  (5,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (6,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (2,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩)]

def EdgeHalf178Tags : List Tag := [
  ⟨4,0,14,14⟩,
  ⟨58,1,14,14⟩,
  ⟨8,1,14,15⟩,
  ⟨8,1,16,14⟩,
  ⟨6,2,15,13⟩,
  ⟨2,3,14,14⟩,
  ⟨24,4,10,11⟩,
  ⟨6,4,11,10⟩]

theorem EdgeHalf178Joint : jointWithEdges 178 2 EdgeHalf178Hosts EdgeHalf178Tags := by decide +kernel

theorem EdgeHalf178Cuts (r : ℤ) :
    (jointMargins EdgeHalf178Hosts EdgeHalf178Tags).deficit r ≤ 0 := jointCut EdgeHalf178Joint.1 r

theorem EdgeHalf178Block (b : Bid) :
    Scalar.accepts (atOrder 178) b 94 35 (-20) = false :=
  obstruction EdgeHalf178Joint.1.2.1 b

#print axioms EdgeHalf178Joint
#print axioms EdgeHalf178Cuts
#print axioms EdgeHalf178Block

/-- The mass of this host type is one half, even after merging copies. -/
theorem EdgeHalf178Odd :
    ws EdgeHalf178Hosts (fun y => if y.role = Role.pre ∧ y.x.m = 8 ∧ y.x.b = 13 ∧
      y.x.a = 3 ∧ y.x.q = 8 ∧ y.e = 0 ∧ y.B = 10 then 1 else 0) = 1 := by
  decide +kernel

#print axioms EdgeHalf178Odd
end Erdos151.Cap21.Limit
