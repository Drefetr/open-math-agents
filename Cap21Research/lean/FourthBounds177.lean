import MaxProfile

namespace Erdos151.Cap21.Limit.StepFour
open Maximum (Point)

/-- The first impossible X in each of the 92 affected branches. -/
def blocked : List Point := [
  ⟨⟨false,false⟩,⟨1,1⟩,23⟩,⟨⟨false,false⟩,⟨2,2⟩,32⟩,⟨⟨false,false⟩,⟨3,3⟩,31⟩,⟨⟨false,false⟩,⟨4,4⟩,30⟩,
  ⟨⟨false,false⟩,⟨5,5⟩,28⟩,⟨⟨false,false⟩,⟨6,6⟩,24⟩,⟨⟨false,true⟩,⟨1,1⟩,25⟩,⟨⟨false,true⟩,⟨2,2⟩,31⟩,
  ⟨⟨false,true⟩,⟨3,3⟩,30⟩,⟨⟨false,true⟩,⟨4,4⟩,28⟩,⟨⟨false,true⟩,⟨5,5⟩,27⟩,⟨⟨false,true⟩,⟨6,6⟩,24⟩,
  ⟨⟨false,true⟩,⟨7,7⟩,21⟩,⟨⟨false,true⟩,⟨8,8⟩,16⟩,⟨⟨false,true⟩,⟨9,9⟩,10⟩,⟨⟨false,true⟩,⟨10,10⟩,1⟩,
  ⟨⟨true,false⟩,⟨1,1⟩,22⟩,⟨⟨true,false⟩,⟨1,2⟩,21⟩,⟨⟨true,false⟩,⟨1,3⟩,20⟩,⟨⟨true,false⟩,⟨1,4⟩,17⟩,
  ⟨⟨true,false⟩,⟨1,5⟩,13⟩,⟨⟨true,false⟩,⟨1,6⟩,9⟩,⟨⟨true,false⟩,⟨1,7⟩,3⟩,⟨⟨true,false⟩,⟨2,2⟩,30⟩,
  ⟨⟨true,false⟩,⟨2,3⟩,29⟩,⟨⟨true,false⟩,⟨2,4⟩,26⟩,⟨⟨true,false⟩,⟨2,5⟩,23⟩,⟨⟨true,false⟩,⟨2,6⟩,19⟩,
  ⟨⟨true,false⟩,⟨2,7⟩,15⟩,⟨⟨true,false⟩,⟨2,8⟩,8⟩,⟨⟨true,false⟩,⟨3,3⟩,29⟩,⟨⟨true,false⟩,⟨3,4⟩,28⟩,
  ⟨⟨true,false⟩,⟨3,5⟩,25⟩,⟨⟨true,false⟩,⟨3,6⟩,21⟩,⟨⟨true,false⟩,⟨3,7⟩,16⟩,⟨⟨true,false⟩,⟨3,8⟩,9⟩,
  ⟨⟨true,false⟩,⟨4,4⟩,28⟩,⟨⟨true,false⟩,⟨4,5⟩,26⟩,⟨⟨true,false⟩,⟨4,6⟩,22⟩,⟨⟨true,false⟩,⟨4,7⟩,17⟩,
  ⟨⟨true,false⟩,⟨5,5⟩,26⟩,⟨⟨true,false⟩,⟨5,6⟩,23⟩,⟨⟨true,false⟩,⟨5,7⟩,17⟩,⟨⟨true,false⟩,⟨6,6⟩,23⟩,
  ⟨⟨true,true⟩,⟨1,1⟩,24⟩,⟨⟨true,true⟩,⟨1,2⟩,24⟩,⟨⟨true,true⟩,⟨1,3⟩,21⟩,⟨⟨true,true⟩,⟨1,4⟩,19⟩,
  ⟨⟨true,true⟩,⟨1,5⟩,16⟩,⟨⟨true,true⟩,⟨1,6⟩,13⟩,⟨⟨true,true⟩,⟨1,7⟩,9⟩,⟨⟨true,true⟩,⟨1,8⟩,4⟩,
  ⟨⟨true,true⟩,⟨2,2⟩,30⟩,⟨⟨true,true⟩,⟨2,3⟩,28⟩,⟨⟨true,true⟩,⟨2,4⟩,25⟩,⟨⟨true,true⟩,⟨2,5⟩,21⟩,
  ⟨⟨true,true⟩,⟨2,6⟩,18⟩,⟨⟨true,true⟩,⟨2,7⟩,14⟩,⟨⟨true,true⟩,⟨2,8⟩,9⟩,⟨⟨true,true⟩,⟨2,9⟩,1⟩,
  ⟨⟨true,true⟩,⟨3,3⟩,28⟩,⟨⟨true,true⟩,⟨3,4⟩,26⟩,⟨⟨true,true⟩,⟨3,5⟩,23⟩,⟨⟨true,true⟩,⟨3,6⟩,20⟩,
  ⟨⟨true,true⟩,⟨3,7⟩,15⟩,⟨⟨true,true⟩,⟨3,8⟩,11⟩,⟨⟨true,true⟩,⟨3,9⟩,4⟩,⟨⟨true,true⟩,⟨4,4⟩,26⟩,
  ⟨⟨true,true⟩,⟨4,5⟩,25⟩,⟨⟨true,true⟩,⟨4,6⟩,21⟩,⟨⟨true,true⟩,⟨4,7⟩,17⟩,⟨⟨true,true⟩,⟨4,8⟩,12⟩,
  ⟨⟨true,true⟩,⟨4,9⟩,5⟩,⟨⟨true,true⟩,⟨5,5⟩,25⟩,⟨⟨true,true⟩,⟨5,6⟩,23⟩,⟨⟨true,true⟩,⟨5,7⟩,18⟩,
  ⟨⟨true,true⟩,⟨5,8⟩,13⟩,⟨⟨true,true⟩,⟨5,9⟩,6⟩,⟨⟨true,true⟩,⟨6,6⟩,23⟩,⟨⟨true,true⟩,⟨6,7⟩,20⟩,
  ⟨⟨true,true⟩,⟨6,8⟩,14⟩,⟨⟨true,true⟩,⟨6,9⟩,7⟩,⟨⟨true,true⟩,⟨7,7⟩,20⟩,⟨⟨true,true⟩,⟨7,8⟩,15⟩,
  ⟨⟨true,true⟩,⟨7,9⟩,8⟩,⟨⟨true,true⟩,⟨7,10⟩,0⟩,⟨⟨true,true⟩,⟨8,8⟩,15⟩,⟨⟨true,true⟩,⟨8,9⟩,9⟩,
  ⟨⟨true,true⟩,⟨8,10⟩,2⟩,⟨⟨true,true⟩,⟨9,9⟩,9⟩,⟨⟨true,true⟩,⟨9,10⟩,3⟩,⟨⟨true,true⟩,⟨10,10⟩,1⟩]

set_option maxHeartbeats 0 in
theorem distinctCuts : blocked.Nodup := by decide +kernel

#print axioms distinctCuts
end Erdos151.Cap21.Limit.StepFour
