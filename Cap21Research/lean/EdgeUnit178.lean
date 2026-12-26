import MarkedProfiles

/-! A full-domain order-178 joint profile with the marked-edge cut.
    All multiplicities are numerators with denominator 1. -/

namespace Erdos151.Cap21.Limit
open Role Erdos151.Adaptive.Trial

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def EdgeUnit178Hosts : Profile := [
  (6,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (33,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (3,⟨stay,⟨12,9,6,12,true⟩,0,0,0⟩),
  (16,⟨stay,⟨21,0,0,19,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (7,⟨idle,⟨0,19,7,0,false⟩,0,0,16⟩),
  (25,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (46,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (3,⟨idle,⟨2,19,7,2,false⟩,0,0,17⟩),
  (1,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩),
  (1,⟨idle,⟨14,4,0,14,false⟩,0,0,11⟩),
  (1,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (4,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (5,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (3,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (3,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (3,⟨pre,⟨12,9,3,12,true⟩,1,6,0⟩),
  (1,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (1,⟨pre,⟨12,9,5,12,true⟩,4,9,0⟩),
  (5,⟨pre,⟨15,6,3,15,true⟩,0,6,0⟩),
  (1,⟨pre,⟨15,6,3,15,true⟩,7,6,0⟩),
  (2,⟨pre,⟨17,0,0,17,true⟩,3,0,0⟩),
  (3,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (2,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (1,⟨last,⟨17,0,0,17,true⟩,0,0,0⟩)]

def EdgeUnit178Tags : List Tag := [
  ⟨6,0,14,14⟩,
  ⟨3,1,13,14⟩,
  ⟨13,1,14,14⟩,
  ⟨17,1,14,15⟩,
  ⟨3,2,14,14⟩,
  ⟨15,3,11,10⟩,
  ⟨1,3,12,9⟩]

theorem EdgeUnit178Joint : jointWithEdges 178 1 EdgeUnit178Hosts EdgeUnit178Tags := by decide +kernel

theorem EdgeUnit178Cuts (r : ℤ) :
    (jointMargins EdgeUnit178Hosts EdgeUnit178Tags).deficit r ≤ 0 := jointCut EdgeUnit178Joint.1 r

theorem EdgeUnit178Block (b : Bid) :
    Scalar.accepts (atOrder 178) b 94 35 (-20) = false :=
  obstruction EdgeUnit178Joint.1.2.1 b

#print axioms EdgeUnit178Joint
#print axioms EdgeUnit178Cuts
#print axioms EdgeUnit178Block
end Erdos151.Cap21.Limit
