import StageProfiles

/-! Two simultaneous assignments for the stage link and all earlier
    prices. The live rows in both assignments have integral weights. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

def Stage177Hosts : Profile := [
  (74,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (390,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (136,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (24,⟨stay,⟨19,2,2,17,true⟩,0,0,0⟩),
  (72,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (7,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (50,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (37,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (57,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (18,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (3,⟨pre,⟨8,13,5,8,true⟩,0,8,0⟩),
  (4,⟨pre,⟨9,12,3,9,true⟩,1,11,0⟩),
  (14,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (4,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (13,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (27,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (20,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (1,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (7,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (50,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (49,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (59,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (12,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (6,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (416,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (478,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (53,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (43,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩)]

def Stage177Entries : Entries := [
  (⟨74,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨22,1,15,16⟩,⟨1,0,0,0⟩),
  (⟨216,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨12,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨140,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨4,2,6,6⟩,⟨0,0,0,0⟩),
  (⟨24,3,7,7⟩,⟨0,1,0,0⟩),
  (⟨96,2,7,6⟩,⟨0,1,0,1⟩),
  (⟨12,4,7,6⟩,⟨0,1,0,2⟩),
  (⟨12,2,7,7⟩,⟨0,1,1,0⟩),
  (⟨24,2,6,6⟩,⟨0,1,1,1⟩),
  (⟨12,4,6,6⟩,⟨0,1,1,2⟩),
  (⟨48,4,7,7⟩,⟨0,1,1,2⟩)]

theorem stageWitness177 : jointStage 177 12 Stage177Hosts Stage177Entries true := by
  decide +kernel

theorem stageData177 :
    let L := Stage177Hosts
    let U := Stage177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    stageTotals false L U = (464,324,164,0,0) ∧ stageTest false L U 2916 2948 ∧
    stageTotals true L U = (468,364,132,40,0) ∧ stageTest true L U 3276 3300 ∧
    nineBalance (false,6) L U = 398 ∧ nineBalance (true,6) L U = 174 ∧
    report 12 L U = (240,264,0,60,768,288) ∧ clientScore L U = 516 ∧ linkScore L U = 816 ∧
    incidenceScore L U = 4776 ∧ excessScore L U = 720 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (48,120,72,12,24,60) ∧
    jointSeven L (tags U) = ⟨0,22,0,44,22⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((25442:ℤ),(25486:ℤ),(42:ℤ),(90:ℤ)) := by
  unfold stageTest
  decide +kernel

theorem stageIntegralLive177 :
    (Stage177Entries.all fun u => u.2.onSet == 0 || u.1.count % 12 == 0) = true ∧
    (Stage177Hosts.filter fun u => u.2.role == last).map Prod.fst = [12] := by decide +kernel

#print axioms stageWitness177
#print axioms stageData177
#print axioms stageIntegralLive177

def StageWide177Hosts : Profile := [
  (230,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (1003,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (5,⟨stay,⟨14,7,5,14,true⟩,0,0,0⟩),
  (362,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (64,⟨stay,⟨19,2,2,17,true⟩,0,0,0⟩),
  (192,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (1,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (19,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (132,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (98,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (148,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (47,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (18,⟨pre,⟨8,13,5,8,true⟩,0,8,0⟩),
  (1,⟨pre,⟨8,13,5,8,true⟩,0,12,0⟩),
  (10,⟨pre,⟨9,12,3,9,true⟩,1,11,0⟩),
  (40,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (9,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (33,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (2,⟨pre,⟨12,9,4,12,true⟩,0,8,0⟩),
  (67,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (48,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (4,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (20,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (134,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (1,⟨pre,⟨16,4,1,16,true⟩,1,4,0⟩),
  (131,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (157,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (32,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (15,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (1131,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (1260,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨2,19,7,2,false⟩,0,0,19⟩),
  (132,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (1,⟨idle,⟨2,19,9,2,false⟩,0,0,20⟩),
  (116,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩)]

def StageWide177Entries : Entries := [
  (⟨21,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨209,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨4,1,15,14⟩,⟨2,0,0,0⟩),
  (⟨5,1,15,16⟩,⟨1,0,0,0⟩),
  (⟨603,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨15,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨376,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨5,2,8,9⟩,⟨2,0,0,0⟩),
  (⟨10,3,6,6⟩,⟨0,0,0,0⟩),
  (⟨64,4,7,7⟩,⟨0,1,0,0⟩),
  (⟨256,3,7,6⟩,⟨0,1,0,1⟩),
  (⟨32,5,7,6⟩,⟨0,1,0,2⟩),
  (⟨32,3,7,7⟩,⟨0,1,1,0⟩),
  (⟨64,3,6,6⟩,⟨0,1,1,1⟩),
  (⟨32,5,6,6⟩,⟨0,1,1,2⟩),
  (⟨128,5,7,7⟩,⟨0,1,1,2⟩)]

theorem stageWideWitness177 : jointStage 177 32 StageWide177Hosts StageWide177Entries true := by
  decide +kernel

theorem stageWideData177 :
    let L := StageWide177Hosts
    let U := StageWide177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    stageTotals false L U = (1233,857,467,0,0) ∧ stageTest false L U 7713 7865 ∧
    stageTotals true L U = (1248,992,352,130,0) ∧ stageTest true L U 8928 9010 ∧
    nineBalance (false,6) L U = 1824 ∧ nineBalance (true,6) L U = 804 ∧
    report 32 L U = (640,704,0,160,2048,768) ∧ clientScore L U = 1376 ∧ linkScore L U = 2176 ∧
    incidenceScore L U = 12736 ∧ excessScore L U = 1920 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (128,320,192,32,64,160) ∧
    jointSeven L (tags U) = ⟨0,23,0,46,23⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((67848:ℤ),(67966:ℤ),(0:ℤ),(0:ℤ)) := by
  unfold stageTest
  decide +kernel

theorem stageWideIntegralLive177 :
    (StageWide177Entries.all fun u => u.2.onSet == 0 || u.1.count % 32 == 0) = true ∧
    (StageWide177Hosts.filter fun u => u.2.role == last).map Prod.fst = [32] := by decide +kernel

#print axioms stageWideWitness177
#print axioms stageWideData177
#print axioms stageWideIntegralLive177

open Erdos151.PriceCheck.Paired.Live.Nine (selectedBoundary)
open Erdos151.PriceCheck.Paired.Live.Stage (chosen)

/-- Split the rowwise boundary allowance by the only two positive
    live row types. Record multiplicities and total allowances separately. -/
def stageSupply (L : Profile) (U : Entries) :=
  let b := selectedBoundary (chosen true)
  let one := fun x d (u : Erdos151.PriceCheck.Paired.Live.Label) => u.onSet = 1 ∧ u.link = 1 ∧ u.extra = 0 ∧ b x d u = 3
  let four := fun x d (u : Erdos151.PriceCheck.Paired.Live.Label) => u.onSet = 1 ∧ u.link = 1 ∧ u.extra = 2 ∧ b x d u = 2
  (tally L U (fun x d u => if one x d u then 1 else 0),
   tally L U (fun x d u => if four x d u then 1 else 0),
   tally L U (fun x d u => if one x d u then b x d u else 0),
   tally L U (fun x d u => if four x d u then b x d u else 0),
   tally L U (fun x d u => if one x d u ∨ four x d u ∨ b x d u = 0 then 0 else 1))

theorem stageSupply177 :
    stageSupply Stage177Hosts Stage177Entries = (12,48,36,96,0) ∧
    stageSupply StageWide177Hosts StageWide177Entries = (32,128,96,256,0) := by
  decide +kernel

#print axioms stageSupply177
end Erdos151.Cap21.Limit.LiveCell
