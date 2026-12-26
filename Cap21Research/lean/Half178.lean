import JointCuts

/-! An exact reweighting of the archived labels in units of one half.
    Each tagged pair is attached to an index in the surviving active list. -/
namespace Erdos151.Cap21.Limit
open Role Erdos151.Adaptive.Trial

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def Half178Hosts : Profile := [
  (4,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (74,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (7,⟨stay,⟨12,9,6,12,true⟩,0,0,0⟩),
  (3,⟨stay,⟨17,0,0,17,true⟩,0,0,0⟩),
  (28,⟨stay,⟨21,0,0,19,true⟩,0,0,0⟩),
  (93,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (56,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (8,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (5,⟨idle,⟨2,19,8,2,false⟩,0,0,19⟩),
  (6,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩),
  (1,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (1,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (6,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (1,⟨pre,⟨8,13,3,8,true⟩,0,13,0⟩),
  (8,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (7,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (1,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (6,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (2,⟨pre,⟨11,10,4,11,true⟩,0,8,0⟩),
  (3,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (1,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (2,⟨pre,⟨12,9,3,12,true⟩,0,8,0⟩),
  (4,⟨pre,⟨12,9,3,12,true⟩,4,9,0⟩),
  (2,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨15,6,1,15,true⟩,1,6,0⟩),
  (7,⟨pre,⟨15,6,2,15,true⟩,0,6,0⟩),
  (3,⟨pre,⟨15,6,2,15,true⟩,7,6,0⟩),
  (2,⟨pre,⟨18,3,1,17,true⟩,1,3,0⟩),
  (5,⟨pre,⟨21,0,0,19,true⟩,2,0,0⟩),
  (7,⟨pre,⟨21,0,0,19,true⟩,3,0,0⟩),
  (2,⟨last,⟨21,0,0,19,true⟩,0,0,0⟩)]

def Half178Tags : List Tag := [
  ⟨1,0,13,13⟩,
  ⟨3,0,15,14⟩,
  ⟨34,1,14,14⟩,
  ⟨30,1,14,16⟩,
  ⟨10,1,16,14⟩,
  ⟨7,2,15,15⟩,
  ⟨1,3,8,7⟩,
  ⟨2,3,9,8⟩,
  ⟨28,4,11,10⟩]

theorem Half178Reweights : usesHosts Half178Hosts pairs178 := by decide +kernel

#print axioms Half178Reweights

theorem Half178Joint : joint 178 2 Half178Hosts Half178Tags := by decide +kernel

theorem Half178Cuts (r : ℤ) :
    (jointMargins Half178Hosts Half178Tags).deficit r ≤ 0 := jointCut Half178Joint r

theorem Half178Block (b : Bid) :
    Scalar.accepts (atOrder 178) b 94 35 (-20) = false :=
  obstruction Half178Joint.2.1 b

#print axioms Half178Joint
#print axioms Half178Cuts
#print axioms Half178Block

/-- The mass of this host type is one half, even after merging copies. -/
theorem Half178Odd :
    ws Half178Hosts (fun y => if y.role = Role.pre ∧ y.x.m = 8 ∧ y.x.b = 13 ∧
      y.x.a = 2 ∧ y.x.q = 8 ∧ y.e = 0 ∧ y.B = 11 then 1 else 0) = 1 := by
  decide +kernel

#print axioms Half178Odd
end Erdos151.Cap21.Limit
