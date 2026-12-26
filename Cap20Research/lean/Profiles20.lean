import Dual20

/-! Exact weighted profiles. In each pair, the first entry counts copies
    in units of 1/D. The second entry is the tagged sample. -/
namespace Erdos151.Cap20.Limit
open Role

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def profile160 : Profile := [
  (24,⟨stay,⟨8,12,1,8,true⟩,0,0,0⟩),
  (2,⟨stay,⟨13,7,5,13,true⟩,0,0,0⟩),
  (2,⟨stay,⟨14,6,5,14,true⟩,0,0,0⟩),
  (6,⟨stay,⟨19,1,1,18,true⟩,0,0,0⟩),
  (9,⟨stay,⟨20,0,0,18,true⟩,0,0,0⟩),
  (2,⟨pre,⟨8,12,2,8,true⟩,0,10,0⟩),
  (2,⟨pre,⟨8,12,2,8,true⟩,0,11,0⟩),
  (2,⟨pre,⟨8,12,3,8,true⟩,0,9,0⟩),
  (1,⟨pre,⟨8,12,3,8,true⟩,0,12,0⟩),
  (1,⟨pre,⟨8,12,4,8,true⟩,0,8,0⟩),
  (1,⟨pre,⟨9,11,2,9,true⟩,1,10,0⟩),
  (3,⟨pre,⟨9,11,3,9,true⟩,0,8,0⟩),
  (1,⟨pre,⟨10,10,4,10,true⟩,2,10,0⟩),
  (1,⟨pre,⟨11,9,4,11,true⟩,3,9,0⟩),
  (2,⟨pre,⟨12,8,3,12,true⟩,4,8,0⟩),
  (7,⟨pre,⟨14,6,1,14,true⟩,0,6,0⟩),
  (1,⟨pre,⟨15,5,0,15,true⟩,1,5,0⟩),
  (1,⟨pre,⟨15,5,2,15,true⟩,7,5,0⟩),
  (1,⟨pre,⟨19,1,1,19,true⟩,11,0,0⟩),
  (1,⟨last,⟨20,0,0,18,true⟩,0,0,0⟩),
  (4,⟨idle,⟨0,15,3,0,false⟩,0,0,0⟩),
  (13,⟨idle,⟨0,17,5,0,false⟩,0,0,0⟩),
  (1,⟨idle,⟨0,18,5,0,false⟩,0,0,0⟩),
  (10,⟨idle,⟨0,18,6,0,false⟩,0,0,0⟩),
  (60,⟨idle,⟨0,19,5,0,false⟩,0,0,0⟩),
  (2,⟨idle,⟨13,5,0,13,false⟩,0,0,0⟩),
  (122,⟨d0,⟨0,0,0,0,false⟩,0,0,16⟩),
  (58,⟨d0,⟨0,0,0,0,false⟩,0,0,17⟩),
  (40,⟨d1,⟨0,0,0,0,false⟩,0,0,11⟩),
  (46,⟨d1,⟨0,0,0,0,false⟩,0,0,12⟩)]

theorem impossible160 (b : Bid) :
    Scalar.accepts (atOrder 160) b 70 26 (-18) = false :=
  obstruction (L:=profile160) (D:=1) (by decide +kernel) b

#print axioms impossible160

def profile161 : Profile := [
  (22795,⟨stay,⟨8,12,1,8,true⟩,0,0,0⟩),
  (7928,⟨stay,⟨12,8,5,12,true⟩,0,0,0⟩),
  (12280,⟨stay,⟨19,1,0,18,true⟩,0,0,0⟩),
  (1029,⟨stay,⟨20,0,0,18,true⟩,0,0,0⟩),
  (1,⟨pre,⟨8,12,1,8,true⟩,0,11,0⟩),
  (5341,⟨pre,⟨8,12,2,8,true⟩,0,10,0⟩),
  (844,⟨pre,⟨8,12,2,8,true⟩,0,11,0⟩),
  (1733,⟨pre,⟨8,12,3,8,true⟩,0,12,0⟩),
  (1762,⟨pre,⟨8,12,4,8,true⟩,0,8,0⟩),
  (991,⟨pre,⟨9,11,2,9,true⟩,1,9,0⟩),
  (476,⟨pre,⟨9,11,2,9,true⟩,1,10,0⟩),
  (983,⟨pre,⟨9,11,3,9,true⟩,1,11,0⟩),
  (2,⟨pre,⟨10,10,3,10,true⟩,0,7,0⟩),
  (1707,⟨pre,⟨11,9,3,11,true⟩,3,9,0⟩),
  (490,⟨pre,⟨12,8,3,12,true⟩,4,8,0⟩),
  (1605,⟨pre,⟨13,7,0,13,true⟩,0,7,0⟩),
  (935,⟨pre,⟨13,7,3,13,true⟩,5,7,0⟩),
  (470,⟨pre,⟨14,6,0,14,true⟩,1,6,0⟩),
  (3296,⟨pre,⟨14,6,1,14,true⟩,0,6,0⟩),
  (471,⟨pre,⟨14,6,1,14,true⟩,1,5,0⟩),
  (602,⟨pre,⟨14,6,2,14,true⟩,6,6,0⟩),
  (501,⟨pre,⟨15,5,1,15,true⟩,0,5,0⟩),
  (771,⟨pre,⟨16,4,1,16,true⟩,8,4,0⟩),
  (3643,⟨pre,⟨20,0,0,18,true⟩,3,0,0⟩),
  (1024,⟨last,⟨20,0,0,18,true⟩,0,0,0⟩),
  (7540,⟨idle,⟨0,15,3,0,false⟩,0,0,0⟩),
  (19436,⟨idle,⟨0,18,6,0,false⟩,0,0,0⟩),
  (63251,⟨idle,⟨0,19,5,0,false⟩,0,0,0⟩),
  (2953,⟨idle,⟨8,7,0,8,false⟩,0,0,0⟩),
  (4,⟨idle,⟨12,6,0,12,false⟩,0,0,0⟩),
  (120458,⟨d0,⟨0,0,0,0,false⟩,0,0,16⟩),
  (65910,⟨d0,⟨0,0,0,0,false⟩,0,0,17⟩),
  (6798,⟨d1,⟨0,0,0,0,false⟩,0,0,11⟩),
  (81266,⟨d1,⟨0,0,0,0,false⟩,0,0,12⟩)]

theorem impossible161 (b : Bid) :
    Scalar.accepts (atOrder 161) b 70 26 (-18) = false :=
  obstruction (L:=profile161) (D:=1024) (by decide +kernel) b

#print axioms impossible161

end Erdos151.Cap20.Limit
