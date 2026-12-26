import JointProfiles

/-! With the host multiplicities free, all three remaining cells have
    joint profiles. Only host labels appearing at that order are used.
    Inactive degrees can change, and each new tagged pair is linked to
    its own active survivor. -/
open Erdos151.Adaptive.Trial

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Erdos151.Cap20.Limit
open Role

def usesHosts (L original : Profile) : Bool :=
  L.all fun a => decide a.2.graph && original.any fun b =>
    decide (a.2.role = b.2.role ∧ a.2.x.m = b.2.x.m ∧ a.2.x.b = b.2.x.b ∧
      a.2.x.a = b.2.x.a ∧ a.2.x.q = b.2.x.q ∧ a.2.x.live = b.2.x.live ∧
      a.2.e = b.2.e ∧ a.2.B = b.2.B)

def hosts161 : Profile := [
  (24,⟨stay,⟨8,12,1,8,true⟩,0,0,0⟩),
  (4,⟨stay,⟨11,9,6,11,true⟩,0,0,0⟩),
  (2,⟨stay,⟨14,6,3,14,true⟩,0,0,0⟩),
  (13,⟨stay,⟨20,0,0,18,true⟩,0,0,0⟩),
  (3,⟨pre,⟨8,12,2,8,true⟩,0,12,0⟩),
  (3,⟨pre,⟨8,12,3,8,true⟩,0,9,0⟩),
  (4,⟨pre,⟨9,11,2,9,true⟩,1,9,0⟩),
  (2,⟨pre,⟨11,9,1,11,true⟩,0,8,0⟩),
  (2,⟨pre,⟨11,9,3,11,true⟩,3,9,0⟩),
  (2,⟨pre,⟨13,7,1,13,true⟩,1,6,0⟩),
  (5,⟨pre,⟨14,6,1,14,true⟩,0,6,0⟩),
  (2,⟨pre,⟨14,6,3,14,true⟩,6,6,0⟩),
  (2,⟨pre,⟨20,0,0,17,true⟩,3,0,0⟩),
  (1,⟨pre,⟨20,0,0,18,true⟩,2,0,0⟩),
  (1,⟨last,⟨20,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,15,4,0,false⟩,0,0,15⟩),
  (19,⟨idle,⟨0,17,4,0,false⟩,0,0,16⟩),
  (2,⟨idle,⟨0,17,5,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,18,6,0,false⟩,0,0,16⟩),
  (20,⟨idle,⟨0,18,6,0,false⟩,0,0,17⟩),
  (34,⟨idle,⟨0,19,5,0,false⟩,0,0,16⟩),
  (4,⟨idle,⟨0,19,5,0,false⟩,0,0,17⟩),
  (8,⟨idle,⟨2,18,5,2,false⟩,0,0,17⟩),
  (1,⟨idle,⟨10,9,0,10,false⟩,0,0,12⟩),
  (1,⟨idle,⟨10,9,0,10,false⟩,0,0,14⟩)]

def tags161 : List Tag := [
  ⟨24,0,13,13⟩,
  ⟨2,1,13,12⟩,
  ⟨2,1,13,14⟩,
  ⟨1,2,12,12⟩,
  ⟨1,2,13,13⟩,
  ⟨13,3,10,10⟩]

theorem joint161 :
    usesHosts hosts161 pairs161 ∧ joint 161 1 hosts161 tags161 := by decide +kernel

theorem joint_block161 (b : Bid) :
    Scalar.accepts (atOrder 161) b 70 26 (-18) = false :=
  obstruction joint161.2.2.1 b

#print axioms joint161
#print axioms joint_block161
end Erdos151.Cap20.Limit

namespace Erdos151.Cap21.Limit
open Role

def usesHosts (L original : Profile) : Bool :=
  L.all fun a => decide a.2.graph && original.any fun b =>
    decide (a.2.role = b.2.role ∧ a.2.x.m = b.2.x.m ∧ a.2.x.b = b.2.x.b ∧
      a.2.x.a = b.2.x.a ∧ a.2.x.q = b.2.x.q ∧ a.2.x.live = b.2.x.live ∧
      a.2.e = b.2.e ∧ a.2.B = b.2.B)

def hosts176 : Profile := [
  (39,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (19,⟨stay,⟨21,0,0,19,true⟩,0,0,0⟩),
  (2,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (2,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (4,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (5,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (5,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (4,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (3,⟨pre,⟨13,8,4,13,true⟩,5,8,0⟩),
  (5,⟨pre,⟨15,6,3,15,true⟩,0,6,0⟩),
  (1,⟨pre,⟨16,5,2,16,true⟩,8,5,0⟩),
  (4,⟨pre,⟨19,2,2,18,true⟩,1,2,0⟩),
  (1,⟨last,⟨21,0,0,19,true⟩,0,0,0⟩),
  (8,⟨idle,⟨0,19,7,0,false⟩,0,0,16⟩),
  (9,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (53,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (9,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (1,⟨idle,⟨2,19,8,2,false⟩,0,0,18⟩),
  (2,⟨idle,⟨12,5,0,12,false⟩,0,0,10⟩)]

def tags176 : List Tag := [
  ⟨20,0,12,12⟩,
  ⟨2,0,14,14⟩,
  ⟨5,0,15,15⟩,
  ⟨12,0,16,16⟩,
  ⟨1,1,9,9⟩,
  ⟨18,1,10,10⟩]

theorem joint176 :
    usesHosts hosts176 pairs176 ∧ joint 176 1 hosts176 tags176 := by decide +kernel

theorem joint_block176 (b : Bid) :
    Scalar.accepts (atOrder 176) b 94 35 (-20) = false :=
  obstruction joint176.2.2.1 b

#print axioms joint176
#print axioms joint_block176

def hosts178 : Profile := [
  (7,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (110,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (11,⟨stay,⟨12,9,6,12,true⟩,0,0,0⟩),
  (6,⟨stay,⟨17,0,0,17,true⟩,0,0,0⟩),
  (40,⟨stay,⟨21,0,0,19,true⟩,0,0,0⟩),
  (6,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (2,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (11,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (1,⟨pre,⟨8,13,3,8,true⟩,0,13,0⟩),
  (13,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (5,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (9,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (5,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (5,⟨pre,⟨12,9,3,12,true⟩,0,8,0⟩),
  (7,⟨pre,⟨12,9,3,12,true⟩,4,9,0⟩),
  (2,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (2,⟨pre,⟨15,6,1,15,true⟩,1,6,0⟩),
  (12,⟨pre,⟨15,6,2,15,true⟩,0,6,0⟩),
  (3,⟨pre,⟨15,6,2,15,true⟩,7,6,0⟩),
  (1,⟨pre,⟨16,5,2,16,true⟩,8,5,0⟩),
  (8,⟨pre,⟨21,0,0,19,true⟩,2,0,0⟩),
  (13,⟨pre,⟨21,0,0,19,true⟩,3,0,0⟩),
  (3,⟨last,⟨21,0,0,19,true⟩,0,0,0⟩),
  (127,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (100,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (17,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (1,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩),
  (3,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (4,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def tags178 : List Tag := [
  ⟨7,0,14,14⟩,
  ⟨11,1,14,14⟩,
  ⟨99,1,15,15⟩,
  ⟨11,2,14,14⟩,
  ⟨6,3,8,8⟩,
  ⟨40,4,10,10⟩]

theorem joint178 :
    usesHosts hosts178 pairs178 ∧ joint 178 3 hosts178 tags178 := by decide +kernel

theorem joint_block178 (b : Bid) :
    Scalar.accepts (atOrder 178) b 94 35 (-20) = false :=
  obstruction joint178.2.2.1 b

#print axioms joint178
#print axioms joint_block178
end Erdos151.Cap21.Limit
