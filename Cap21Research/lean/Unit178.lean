import JointCuts

/-! The joint predicate allows host labels outside the old support.
    This witness has integer weights and two distinct side sums. -/
namespace Erdos151.Cap21.Limit
open Role Erdos151.Adaptive.Trial

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def Unit178Hosts : Profile := [
  (3,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (36,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (2,⟨stay,⟨12,9,6,12,true⟩,0,0,0⟩),
  (1,⟨stay,⟨14,7,5,14,true⟩,0,0,0⟩),
  (16,⟨stay,⟨21,0,0,19,true⟩,0,0,0⟩),
  (6,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (37,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (33,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (4,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (1,⟨idle,⟨2,19,8,2,false⟩,0,0,19⟩),
  (3,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩),
  (1,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (1,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (1,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (4,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (3,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (3,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (1,⟨pre,⟨9,12,3,9,true⟩,1,12,0⟩),
  (2,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨11,10,4,11,true⟩,0,8,0⟩),
  (3,⟨pre,⟨12,9,3,12,true⟩,1,6,0⟩),
  (1,⟨pre,⟨12,9,4,12,true⟩,0,7,0⟩),
  (2,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (4,⟨pre,⟨15,6,2,15,true⟩,0,6,0⟩),
  (1,⟨pre,⟨15,6,3,15,true⟩,7,6,0⟩),
  (3,⟨pre,⟨17,0,0,17,true⟩,3,0,0⟩),
  (3,⟨pre,⟨21,0,0,19,true⟩,2,0,0⟩),
  (1,⟨pre,⟨21,0,0,19,true⟩,3,0,0⟩),
  (1,⟨last,⟨17,0,0,17,true⟩,0,0,0⟩)]

def Unit178Tags : List Tag := [
  ⟨3,0,14,15⟩,
  ⟨23,1,14,14⟩,
  ⟨10,1,14,16⟩,
  ⟨3,1,16,14⟩,
  ⟨2,2,15,15⟩,
  ⟨1,3,14,14⟩,
  ⟨1,4,9,9⟩,
  ⟨15,4,11,10⟩]

theorem Unit178Joint : joint 178 1 Unit178Hosts Unit178Tags := by decide +kernel

theorem Unit178Cuts (r : ℤ) :
    (jointMargins Unit178Hosts Unit178Tags).deficit r ≤ 0 := jointCut Unit178Joint r

theorem Unit178Block (b : Bid) :
    Scalar.accepts (atOrder 178) b 94 35 (-20) = false :=
  obstruction Unit178Joint.2.1 b

#print axioms Unit178Joint
#print axioms Unit178Cuts
#print axioms Unit178Block
end Erdos151.Cap21.Limit
