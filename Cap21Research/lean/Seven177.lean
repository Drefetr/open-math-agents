import SevenProfiles

/-! Order 177 at support 94, 35 preliminary deletions and peak −20.
    All counts are numerators over four. The two degrees in a tag
    belong to one surviving active row, indexed from zero. -/
namespace Erdos151.Cap21.Limit
open Role Erdos151.Adaptive.Trial

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def Seven177Hosts : Profile := [
  (45,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (53,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (55,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (2,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (8,⟨stay,⟨12,9,6,12,true⟩,0,0,0⟩),
  (2,⟨stay,⟨16,5,3,14,true⟩,0,0,0⟩),
  (3,⟨stay,⟨16,5,5,14,true⟩,0,0,0⟩),
  (52,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (12,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (1,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (7,⟨pre,⟨8,13,2,8,true⟩,0,12,0⟩),
  (9,⟨pre,⟨8,13,2,8,true⟩,0,13,0⟩),
  (15,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (2,⟨pre,⟨9,12,2,9,true⟩,0,10,0⟩),
  (6,⟨pre,⟨9,12,2,9,true⟩,1,10,0⟩),
  (9,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (2,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (6,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨9,12,5,9,true⟩,0,7,0⟩),
  (1,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (5,⟨pre,⟨11,10,6,11,true⟩,3,10,0⟩),
  (3,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (3,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (2,⟨pre,⟨14,7,1,14,true⟩,0,6,0⟩),
  (2,⟨pre,⟨14,7,1,14,true⟩,1,7,0⟩),
  (2,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (16,⟨pre,⟨14,7,2,14,true⟩,1,6,0⟩),
  (14,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (3,⟨pre,⟨14,7,5,14,true⟩,6,7,0⟩),
  (13,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (18,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (4,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (11,⟨idle,⟨0,14,5,0,false⟩,0,0,14⟩),
  (1,⟨idle,⟨0,16,6,0,false⟩,0,0,16⟩),
  (1,⟨idle,⟨0,18,7,0,false⟩,0,0,18⟩),
  (2,⟨idle,⟨0,18,9,0,false⟩,0,0,18⟩),
  (61,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (32,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (159,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (21,⟨idle,⟨0,19,8,0,false⟩,0,0,19⟩),
  (1,⟨idle,⟨2,17,7,2,false⟩,0,0,18⟩),
  (1,⟨idle,⟨2,19,8,2,false⟩,0,0,17⟩),
  (31,⟨idle,⟨2,19,9,2,false⟩,0,0,18⟩),
  (3,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (4,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Seven177Tags : List Tag := [
  ⟨45,0,16,17⟩,
  ⟨46,1,17,16⟩,
  ⟨7,1,17,17⟩,
  ⟨5,2,16,16⟩,
  ⟨4,2,16,17⟩,
  ⟨46,2,17,16⟩,
  ⟨2,3,15,14⟩,
  ⟨8,4,13,12⟩,
  ⟨2,5,10,9⟩,
  ⟨3,6,11,10⟩,
  ⟨52,7,5,6⟩,
  ⟨12,8,8,7⟩]

theorem sevenProfile177 : jointWithSeven 177 4 Seven177Hosts Seven177Tags := by decide +kernel

theorem totals177 : jointSeven Seven177Hosts Seven177Tags = ⟨0,7,0,9,7⟩ := by decide +kernel

theorem sides177 :
    let side := terminalSide Seven177Hosts Seven177Tags
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8504:ℤ),(8486:ℤ),(48:ℤ),(0:ℤ)) := by decide +kernel

#print axioms sevenProfile177
#print axioms totals177
#print axioms sides177
end Erdos151.Cap21.Limit
