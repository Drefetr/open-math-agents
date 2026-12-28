import MaxProfile

namespace Erdos151.Cap21.Limit.StepSix
open Maximum (Point)

/-- The first impossible X in each of the 19 affected branches. -/
def blocked : List Point := [
  ⟨⟨false,false⟩,⟨8,8⟩,13⟩,⟨⟨false,true⟩,⟨9,9⟩,9⟩,⟨⟨false,true⟩,⟨10,10⟩,0⟩,⟨⟨true,false⟩,⟨4,8⟩,10⟩,
  ⟨⟨true,false⟩,⟨5,8⟩,11⟩,⟨⟨true,false⟩,⟨5,9⟩,4⟩,⟨⟨true,false⟩,⟨6,7⟩,18⟩,⟨⟨true,false⟩,⟨6,8⟩,12⟩,
  ⟨⟨true,false⟩,⟨6,9⟩,5⟩,⟨⟨true,false⟩,⟨7,7⟩,18⟩,⟨⟨true,false⟩,⟨7,8⟩,13⟩,⟨⟨true,false⟩,⟨7,9⟩,6⟩,
  ⟨⟨true,false⟩,⟨8,8⟩,13⟩,⟨⟨true,false⟩,⟨8,9⟩,7⟩,⟨⟨true,true⟩,⟨3,9⟩,3⟩,⟨⟨true,true⟩,⟨8,10⟩,1⟩,
  ⟨⟨true,true⟩,⟨9,9⟩,8⟩,⟨⟨true,true⟩,⟨9,10⟩,2⟩,⟨⟨true,true⟩,⟨10,10⟩,0⟩]

set_option maxHeartbeats 0 in
theorem distinctCuts : blocked.Nodup := by decide +kernel

#print axioms distinctCuts

end Erdos151.Cap21.Limit.StepSix
