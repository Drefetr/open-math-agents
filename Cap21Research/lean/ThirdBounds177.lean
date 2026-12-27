import MaxProfile

namespace Erdos151.Cap21.Limit.StepThree
open Maximum (Point)

/-- The first impossible X in each of the 56 affected branches. -/
def blocked : List Point := [
  ⟨⟨false,false⟩,⟨4,4⟩,32⟩,⟨⟨false,false⟩,⟨6,6⟩,25⟩,⟨⟨false,false⟩,⟨7,7⟩,20⟩,⟨⟨false,false⟩,⟨8,8⟩,14⟩,
  ⟨⟨false,false⟩,⟨9,9⟩,7⟩,⟨⟨false,true⟩,⟨10,10⟩,3⟩,⟨⟨true,false⟩,⟨1,7⟩,4⟩,⟨⟨true,false⟩,⟨1,8⟩,0⟩,
  ⟨⟨true,false⟩,⟨2,7⟩,16⟩,⟨⟨true,false⟩,⟨2,8⟩,9⟩,⟨⟨true,false⟩,⟨2,9⟩,0⟩,⟨⟨true,false⟩,⟨3,7⟩,17⟩,
  ⟨⟨true,false⟩,⟨3,8⟩,10⟩,⟨⟨true,false⟩,⟨3,9⟩,2⟩,⟨⟨true,false⟩,⟨4,7⟩,18⟩,⟨⟨true,false⟩,⟨4,8⟩,11⟩,
  ⟨⟨true,false⟩,⟨4,9⟩,3⟩,⟨⟨true,false⟩,⟨4,10⟩,0⟩,⟨⟨true,false⟩,⟨5,6⟩,24⟩,⟨⟨true,false⟩,⟨5,7⟩,18⟩,
  ⟨⟨true,false⟩,⟨5,8⟩,12⟩,⟨⟨true,false⟩,⟨5,9⟩,5⟩,⟨⟨true,false⟩,⟨5,10⟩,0⟩,⟨⟨true,false⟩,⟨6,6⟩,24⟩,
  ⟨⟨true,false⟩,⟨6,7⟩,19⟩,⟨⟨true,false⟩,⟨6,8⟩,13⟩,⟨⟨true,false⟩,⟨6,9⟩,6⟩,⟨⟨true,false⟩,⟨6,10⟩,0⟩,
  ⟨⟨true,false⟩,⟨7,7⟩,19⟩,⟨⟨true,false⟩,⟨7,8⟩,14⟩,⟨⟨true,false⟩,⟨7,9⟩,7⟩,⟨⟨true,false⟩,⟨7,10⟩,0⟩,
  ⟨⟨true,false⟩,⟨8,8⟩,14⟩,⟨⟨true,false⟩,⟨8,9⟩,8⟩,⟨⟨true,false⟩,⟨8,10⟩,0⟩,⟨⟨true,false⟩,⟨9,9⟩,6⟩,
  ⟨⟨true,false⟩,⟨9,10⟩,1⟩,⟨⟨true,false⟩,⟨10,10⟩,0⟩,⟨⟨true,true⟩,⟨1,6⟩,16⟩,⟨⟨true,true⟩,⟨1,7⟩,12⟩,
  ⟨⟨true,true⟩,⟨1,8⟩,7⟩,⟨⟨true,true⟩,⟨1,9⟩,0⟩,⟨⟨true,true⟩,⟨2,9⟩,4⟩,⟨⟨true,true⟩,⟨3,9⟩,6⟩,
  ⟨⟨true,true⟩,⟨4,9⟩,8⟩,⟨⟨true,true⟩,⟨5,9⟩,9⟩,⟨⟨true,true⟩,⟨5,10⟩,0⟩,⟨⟨true,true⟩,⟨6,9⟩,10⟩,
  ⟨⟨true,true⟩,⟨6,10⟩,0⟩,⟨⟨true,true⟩,⟨7,9⟩,11⟩,⟨⟨true,true⟩,⟨7,10⟩,1⟩,⟨⟨true,true⟩,⟨8,8⟩,17⟩,
  ⟨⟨true,true⟩,⟨8,10⟩,3⟩,⟨⟨true,true⟩,⟨9,9⟩,10⟩,⟨⟨true,true⟩,⟨9,10⟩,4⟩,⟨⟨true,true⟩,⟨10,10⟩,3⟩]

theorem distinctCuts : blocked.Nodup := by decide +kernel

#print axioms distinctCuts
end Erdos151.Cap21.Limit.StepThree
