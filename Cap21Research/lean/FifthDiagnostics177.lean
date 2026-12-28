import FifthPartition
import FifthRanges177

/-! Failures of the archived fourth-deletion mixtures with weights held
    fixed. The test permits arbitrary replacement states on these weights. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open StepFour
open Maximum (Point)
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option synthInstance.maxSize 512

namespace Pinned

structure Segment where
  endpoint : Point
  loDen : ℕ
  hiDen : ℕ
  lo : Profile
  hi : Profile
  z : CutRow
  v : State
  w : State
  t : State
  crossings : List ℕ

def segments : List Segment := [
  ⟨⟨⟨false,false⟩,⟨7,7⟩,19⟩,1685463422261508001268352,299369479040809920,
    FourthZero7_177Hosts,FourthTop7_177Hosts,
    ⟨18,3,0,18,true⟩,⟨⟨12,9,4,12,true⟩,4,9⟩,⟨⟨11,10,3,11,true⟩,3,10⟩,⟨⟨9,12,4,9,true⟩,1,12⟩,
    [3,4,5,6,7,8,9,10,11,12,13,14,15]⟩,
  ⟨⟨⟨false,false⟩,⟨8,8⟩,13⟩,6008712997700496242880,21006930757472710560,
    FourthZero8_177Hosts,FourthTop8_177Hosts,
    ⟨18,3,0,18,true⟩,⟨⟨12,9,3,12,true⟩,4,9⟩,⟨⟨11,10,3,11,true⟩,3,10⟩,⟨⟨9,12,4,9,true⟩,1,12⟩,
    [4,5,6,7,8,9,10]⟩,
  ⟨⟨⟨false,true⟩,⟨3,3⟩,29⟩,68763856661090655840,3737485959374817216,
    FourthZero13_177Hosts,FourthTop13_177Hosts,
    ⟨21,0,0,21,true⟩,⟨⟨12,9,4,12,true⟩,4,9⟩,⟨⟨12,9,4,12,true⟩,4,9⟩,⟨⟨10,11,3,10,true⟩,2,11⟩,
    [5,6,7,8,9,10,11]⟩,
  ⟨⟨⟨true,false⟩,⟨1,1⟩,21⟩,1408951756800905021544,546847675390600704,
    FourthZero21_177Hosts,FourthTop21_177Hosts,
    ⟨18,3,0,18,true⟩,⟨⟨12,9,5,12,true⟩,4,9⟩,⟨⟨12,9,4,12,true⟩,4,9⟩,⟨⟨9,12,4,9,true⟩,1,12⟩,
    [7,8]⟩,
  ⟨⟨⟨true,false⟩,⟨1,2⟩,20⟩,1437450836661576918048,2587221249782858304,
    FourthZero22_177Hosts,FourthTop22_177Hosts,
    ⟨18,3,0,18,true⟩,⟨⟨12,9,5,12,true⟩,4,9⟩,⟨⟨12,9,5,12,true⟩,4,9⟩,⟨⟨9,12,4,9,true⟩,1,12⟩,
    [2,3,4,5,6,7]⟩,
  ⟨⟨⟨true,false⟩,⟨1,3⟩,19⟩,87425402798001622752,2358782880611040,
    FourthZero23_177Hosts,FourthTop23_177Hosts,
    ⟨18,3,0,18,true⟩,⟨⟨12,9,5,12,true⟩,4,9⟩,⟨⟨12,9,5,12,true⟩,4,9⟩,⟨⟨9,12,4,9,true⟩,1,12⟩,
    [4,5,6,7]⟩,
  ⟨⟨⟨true,false⟩,⟨2,2⟩,29⟩,9697484841102363394304,26458467132691072800,
    FourthZero29_177Hosts,FourthTop29_177Hosts,
    ⟨18,3,0,18,true⟩,⟨⟨12,9,5,12,true⟩,4,9⟩,⟨⟨12,9,5,12,true⟩,4,9⟩,⟨⟨9,12,4,9,true⟩,1,12⟩,
    [14]⟩,
  ⟨⟨⟨true,false⟩,⟨3,8⟩,8⟩,11896306786843870608,44831595991398624,
    FourthZero42_177Hosts,FourthTop42_177Hosts,
    ⟨18,3,0,18,true⟩,⟨⟨12,9,3,12,true⟩,4,9⟩,⟨⟨11,10,3,11,true⟩,3,10⟩,⟨⟨9,12,4,9,true⟩,1,12⟩,
    [3,4,5]⟩,
  ⟨⟨⟨true,false⟩,⟨6,7⟩,18⟩,29291686144686979803720,194919448778492256,
    FourthZero58_177Hosts,FourthTop58_177Hosts,
    ⟨18,3,0,18,true⟩,⟨⟨12,9,4,12,true⟩,4,9⟩,⟨⟨11,10,3,11,true⟩,3,10⟩,⟨⟨9,12,4,9,true⟩,1,12⟩,
    [4,5,6,7,8,9,10,11,12]⟩,
  ⟨⟨⟨true,false⟩,⟨7,7⟩,18⟩,885651593152826763144,43708986225159840,
    FourthZero62_177Hosts,FourthTop62_177Hosts,
    ⟨18,3,0,18,true⟩,⟨⟨12,9,4,12,true⟩,4,9⟩,⟨⟨11,10,3,11,true⟩,3,10⟩,⟨⟨9,12,4,9,true⟩,1,12⟩,
    [5,6,7,8,9,10,11,12,13]⟩,
  ⟨⟨⟨true,false⟩,⟨7,8⟩,13⟩,135100480924308601856,169419148505305039440,
    FourthZero63_177Hosts,FourthTop63_177Hosts,
    ⟨18,3,0,18,true⟩,⟨⟨12,9,3,12,true⟩,4,9⟩,⟨⟨11,10,3,11,true⟩,3,10⟩,⟨⟨9,12,4,9,true⟩,1,12⟩,
    [2,3,4,5,6,7,8,9,10]⟩,
  ⟨⟨⟨true,true⟩,⟨2,4⟩,24⟩,68838979443727041443160,5824312150265280,
    FourthZero83_177Hosts,FourthTop83_177Hosts,
    ⟨21,0,0,21,true⟩,⟨⟨12,9,4,12,true⟩,4,9⟩,⟨⟨12,9,4,12,true⟩,4,9⟩,⟨⟨10,11,3,10,true⟩,2,11⟩,
    [6,7,8,9]⟩,
  ⟨⟨⟨true,true⟩,⟨4,5⟩,24⟩,968767876265762736173602752,1198939879136688480,
    FourthZero97_177Hosts,FourthTop97_177Hosts,
    ⟨21,0,0,21,true⟩,⟨⟨12,9,4,12,true⟩,4,9⟩,⟨⟨12,9,4,12,true⟩,4,9⟩,⟨⟨10,11,3,10,true⟩,2,11⟩,
    [8,9]⟩,
  ⟨⟨⟨true,true⟩,⟨4,6⟩,20⟩,956605324174195928912280,2387871868274722368,
    FourthZero98_177Hosts,FourthTop98_177Hosts,
    ⟨21,0,0,21,true⟩,⟨⟨12,9,3,12,true⟩,4,9⟩,⟨⟨12,9,3,12,true⟩,4,9⟩,⟨⟨10,11,3,10,true⟩,2,11⟩,
    [6,7]⟩,
  ⟨⟨⟨true,true⟩,⟨9,9⟩,8⟩,3165367951246239024,739859220882305568,
    FourthZero120_177Hosts,FourthTop120_177Hosts,
    ⟨21,0,0,21,true⟩,⟨⟨12,9,4,12,true⟩,4,9⟩,⟨⟨11,10,4,11,true⟩,3,10⟩,⟨⟨9,12,3,9,true⟩,1,12⟩,
    [5,6,7,8]⟩,
  ⟨⟨⟨true,true⟩,⟨9,10⟩,2⟩,14978111090431104,2207368665726748128,
    FourthZero121_177Hosts,FourthTop121_177Hosts,
    ⟨21,0,0,21,true⟩,⟨⟨12,9,3,12,true⟩,4,9⟩,⟨⟨11,10,4,11,true⟩,3,10⟩,⟨⟨9,12,3,9,true⟩,1,12⟩,
    [2]⟩]

def cases177 := segments.flatMap fun s => s.crossings.map fun x => (s,x)

def key (p : Segment × ℕ) := ((p.1.endpoint.flags,p.1.endpoint.pair),p.2)

def scale (l : Profile) (a : ℕ) : Profile :=
  if a = 0 then [] else l.map fun u => (u.1*a,u.2)

def Segment.mix (s : Segment) (x : ℕ) : Profile :=
  scale s.lo (s.hiDen*(s.endpoint.bound-x)) ++ scale s.hi (s.loDen*x)

def Segment.den (s : Segment) : ℤ := (s.loDen:ℤ)*s.hiDen*s.endpoint.bound

def verify (p : Segment × ℕ) :=
  let s := p.1
  let x := p.2
  decide (s.endpoint ∈ fourthEnds ∧ x ≤ s.endpoint.bound ∧
    fourthUnit s.den (s.mix x) s.z s.v s.w s.t ∧ StepFive.short s.den (s.mix x))

theorem census :
    segments.length = 16 ∧ cases177.length = 83 ∧ (cases177.map key).Nodup := by
  decide +kernel

private theorem checked : cases177.all verify = true := by
  decide +kernel

/-- No choice of the five preliminary states repairs these fixed mixtures,
    even though the old four ordered states still pass. -/
theorem rejection {s : Segment} {x : ℕ} (h : (s,x) ∈ cases177) :
    key (s,x) ∈ fifthTable ∧ fourthUnit s.den (s.mix x) s.z s.v s.w s.t ∧
    ¬ ∃ z v w t r, fifthUnit s.den (s.mix x) z v w t r := by
  obtain ⟨mem,le,old,short⟩ := of_decide_eq_true (List.all_eq_true.mp checked _ h)
  refine ⟨(fifthIntervals177 _ _ _).mpr ⟨_,mem,le⟩,old,?_⟩
  rintro ⟨z,v,w,t,r,u⟩
  exact short.impossible u

#print axioms census
#print axioms rejection
end Pinned
end Erdos151.Cap21.Paired
