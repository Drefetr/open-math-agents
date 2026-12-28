import MaxProfile

namespace Erdos151.Cap21.Limit.Sorted
open Maximum (Point)

/-- The first impossible X in each of the 107 affected branches. -/
def blocked : List Point := [
  ⟨⟨false,false⟩,⟨1,1⟩,9⟩,⟨⟨false,false⟩,⟨2,2⟩,20⟩,⟨⟨false,false⟩,⟨3,3⟩,21⟩,⟨⟨false,false⟩,⟨4,4⟩,18⟩,
  ⟨⟨false,false⟩,⟨5,5⟩,16⟩,⟨⟨false,false⟩,⟨6,6⟩,11⟩,⟨⟨false,false⟩,⟨7,7⟩,6⟩,⟨⟨false,false⟩,⟨8,8⟩,0⟩,
  ⟨⟨false,false⟩,⟨9,9⟩,0⟩,⟨⟨false,true⟩,⟨1,1⟩,3⟩,⟨⟨false,true⟩,⟨2,2⟩,13⟩,⟨⟨false,true⟩,⟨3,3⟩,12⟩,
  ⟨⟨false,true⟩,⟨4,4⟩,8⟩,⟨⟨false,true⟩,⟨5,5⟩,5⟩,⟨⟨false,true⟩,⟨6,6⟩,1⟩,⟨⟨false,true⟩,⟨7,7⟩,0⟩,
  ⟨⟨false,true⟩,⟨8,8⟩,0⟩,⟨⟨false,true⟩,⟨9,9⟩,0⟩,⟨⟨true,false⟩,⟨1,1⟩,7⟩,⟨⟨true,false⟩,⟨1,2⟩,7⟩,
  ⟨⟨true,false⟩,⟨1,3⟩,5⟩,⟨⟨true,false⟩,⟨1,4⟩,1⟩,⟨⟨true,false⟩,⟨1,5⟩,0⟩,⟨⟨true,false⟩,⟨1,6⟩,0⟩,
  ⟨⟨true,false⟩,⟨1,7⟩,0⟩,⟨⟨true,false⟩,⟨2,2⟩,19⟩,⟨⟨true,false⟩,⟨2,3⟩,19⟩,⟨⟨true,false⟩,⟨2,4⟩,16⟩,
  ⟨⟨true,false⟩,⟨2,5⟩,13⟩,⟨⟨true,false⟩,⟨2,6⟩,7⟩,⟨⟨true,false⟩,⟨2,7⟩,0⟩,⟨⟨true,false⟩,⟨2,8⟩,0⟩,
  ⟨⟨true,false⟩,⟨3,3⟩,19⟩,⟨⟨true,false⟩,⟨3,4⟩,17⟩,⟨⟨true,false⟩,⟨3,5⟩,15⟩,⟨⟨true,false⟩,⟨3,6⟩,7⟩,
  ⟨⟨true,false⟩,⟨3,7⟩,1⟩,⟨⟨true,false⟩,⟨3,8⟩,0⟩,⟨⟨true,false⟩,⟨3,9⟩,0⟩,⟨⟨true,false⟩,⟨4,4⟩,17⟩,
  ⟨⟨true,false⟩,⟨4,5⟩,16⟩,⟨⟨true,false⟩,⟨4,6⟩,9⟩,⟨⟨true,false⟩,⟨4,7⟩,2⟩,⟨⟨true,false⟩,⟨4,8⟩,0⟩,
  ⟨⟨true,false⟩,⟨4,9⟩,0⟩,⟨⟨true,false⟩,⟨5,5⟩,16⟩,⟨⟨true,false⟩,⟨5,6⟩,10⟩,⟨⟨true,false⟩,⟨5,7⟩,3⟩,
  ⟨⟨true,false⟩,⟨5,8⟩,0⟩,⟨⟨true,false⟩,⟨5,9⟩,0⟩,⟨⟨true,false⟩,⟨6,6⟩,10⟩,⟨⟨true,false⟩,⟨6,7⟩,5⟩,
  ⟨⟨true,false⟩,⟨6,8⟩,0⟩,⟨⟨true,false⟩,⟨6,9⟩,0⟩,⟨⟨true,false⟩,⟨7,7⟩,5⟩,⟨⟨true,false⟩,⟨7,8⟩,0⟩,
  ⟨⟨true,false⟩,⟨7,9⟩,0⟩,⟨⟨true,false⟩,⟨8,8⟩,0⟩,⟨⟨true,false⟩,⟨8,9⟩,0⟩,⟨⟨true,false⟩,⟨9,9⟩,0⟩,
  ⟨⟨true,false⟩,⟨9,10⟩,0⟩,⟨⟨true,true⟩,⟨1,1⟩,2⟩,⟨⟨true,true⟩,⟨1,2⟩,1⟩,⟨⟨true,true⟩,⟨1,3⟩,0⟩,
  ⟨⟨true,true⟩,⟨1,4⟩,0⟩,⟨⟨true,true⟩,⟨1,5⟩,0⟩,⟨⟨true,true⟩,⟨1,6⟩,0⟩,⟨⟨true,true⟩,⟨1,7⟩,0⟩,
  ⟨⟨true,true⟩,⟨1,8⟩,0⟩,⟨⟨true,true⟩,⟨2,2⟩,11⟩,⟨⟨true,true⟩,⟨2,3⟩,9⟩,⟨⟨true,true⟩,⟨2,4⟩,4⟩,
  ⟨⟨true,true⟩,⟨2,5⟩,0⟩,⟨⟨true,true⟩,⟨2,6⟩,0⟩,⟨⟨true,true⟩,⟨2,7⟩,0⟩,⟨⟨true,true⟩,⟨2,8⟩,0⟩,
  ⟨⟨true,true⟩,⟨2,9⟩,0⟩,⟨⟨true,true⟩,⟨3,3⟩,9⟩,⟨⟨true,true⟩,⟨3,4⟩,6⟩,⟨⟨true,true⟩,⟨3,5⟩,1⟩,
  ⟨⟨true,true⟩,⟨3,6⟩,0⟩,⟨⟨true,true⟩,⟨3,7⟩,0⟩,⟨⟨true,true⟩,⟨3,8⟩,0⟩,⟨⟨true,true⟩,⟨3,9⟩,0⟩,
  ⟨⟨true,true⟩,⟨4,4⟩,6⟩,⟨⟨true,true⟩,⟨4,5⟩,3⟩,⟨⟨true,true⟩,⟨4,6⟩,0⟩,⟨⟨true,true⟩,⟨4,7⟩,0⟩,
  ⟨⟨true,true⟩,⟨4,8⟩,0⟩,⟨⟨true,true⟩,⟨4,9⟩,0⟩,⟨⟨true,true⟩,⟨5,5⟩,3⟩,⟨⟨true,true⟩,⟨5,6⟩,0⟩,
  ⟨⟨true,true⟩,⟨5,7⟩,0⟩,⟨⟨true,true⟩,⟨5,8⟩,0⟩,⟨⟨true,true⟩,⟨5,9⟩,0⟩,⟨⟨true,true⟩,⟨6,6⟩,0⟩,
  ⟨⟨true,true⟩,⟨6,7⟩,0⟩,⟨⟨true,true⟩,⟨6,8⟩,0⟩,⟨⟨true,true⟩,⟨6,9⟩,0⟩,⟨⟨true,true⟩,⟨7,7⟩,0⟩,
  ⟨⟨true,true⟩,⟨7,8⟩,0⟩,⟨⟨true,true⟩,⟨7,9⟩,0⟩,⟨⟨true,true⟩,⟨8,8⟩,0⟩,⟨⟨true,true⟩,⟨8,9⟩,0⟩,
  ⟨⟨true,true⟩,⟨8,10⟩,0⟩,⟨⟨true,true⟩,⟨9,9⟩,0⟩,⟨⟨true,true⟩,⟨9,10⟩,0⟩]

set_option maxHeartbeats 0 in
theorem distinctCuts : blocked.Nodup := by decide +kernel

#print axioms distinctCuts
end Erdos151.Cap21.Limit.Sorted
