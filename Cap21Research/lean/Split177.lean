import SplitProfiles
import StageObstruction177

/-! Each assignment funds each branch separately. The denominators
    apply to all rows. Only the first two have integral live labels. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

def Split177Hosts : Profile := [
  (688,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (89,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (222,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (40,⟨stay,⟨19,2,2,17,true⟩,0,0,0⟩),
  (120,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (16,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (82,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (62,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (89,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (30,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (5,⟨pre,⟨9,12,3,9,true⟩,1,11,0⟩),
  (15,⟨pre,⟨9,12,4,9,true⟩,0,8,0⟩),
  (33,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (4,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (23,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (13,⟨pre,⟨12,9,4,12,true⟩,0,8,0⟩),
  (15,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (41,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (1,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (12,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (83,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (80,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (96,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (20,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,13,2,0,false⟩,0,0,13⟩),
  (1,⟨idle,⟨0,18,7,0,false⟩,0,0,15⟩),
  (145,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (748,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (638,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨2,18,6,2,false⟩,0,0,19⟩),
  (63,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (17,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (46,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Split177Entries : Entries := [
  (⟨4,0,15,16⟩,⟨1,0,0,0⟩),
  (⟨297,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨143,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨244,0,17,17⟩,⟨0,0,0,0⟩),
  (⟨1,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨89,2,15,16⟩,⟨0,0,0,0⟩),
  (⟨2,3,5,6⟩,⟨0,0,0,0⟩),
  (⟨40,4,7,7⟩,⟨0,1,0,0⟩),
  (⟨160,3,7,6⟩,⟨0,1,0,1⟩),
  (⟨20,5,7,6⟩,⟨0,1,0,2⟩),
  (⟨20,3,6,6⟩,⟨0,1,1,0⟩),
  (⟨40,3,6,6⟩,⟨0,1,1,1⟩),
  (⟨20,5,6,6⟩,⟨0,1,1,2⟩),
  (⟨80,5,7,7⟩,⟨0,1,1,2⟩)]

theorem splitWitness177 :
    jointStage 177 20 Split177Hosts Split177Entries true ∧
    splitChecks 20 Split177Hosts Split177Entries := by
  unfold splitChecks
  decide +kernel

theorem splitBoth177 (branch : Erdos151.PriceCheck.Paired.Live.Split.Branch) (sharp : Bool) :
    jointSplit branch 177 20 Split177Hosts Split177Entries sharp :=
  ⟨Erdos151.Cap21.Paired.stageBoth177 (D:=20) (by decide) splitWitness177.1 sharp,
   splitWitness177.2.all branch⟩

theorem splitData177 :
    let L := Split177Hosts
    let U := Split177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    splitTotals L U = (689,445,817,4,3,0) ∧ splitTest 20 L U 445 445 819 300 ∧
    stageTotals false L U = (778,623,194,89,4) ∧ stageTest false L U 5607 5683 ∧
    stageTotals true L U = (780,645,180,109,4) ∧ stageTest true L U 5805 5861 ∧
    nineBalance (false,6) L U = 90 ∧ nineBalance (true,6) L U = 2 ∧
    report 20 L U = (400,440,0,100,1280,480) ∧ clientScore L U = 860 ∧ linkScore L U = 1360 ∧
    incidenceScore L U = 7960 ∧ excessScore L U = 1200 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (80,200,120,20,40,100) ∧
    jointSeven L (tags U) = ⟨4,4,0,8,4⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((42406:ℤ),(42474:ℤ),(278:ℤ),(208:ℤ)) := by
  unfold stageTest splitTest
  decide +kernel

#print axioms splitWitness177
#print axioms splitBoth177
#print axioms splitData177

theorem splitIntegralLive177 :
    (Split177Entries.all fun u => u.2.onSet == 0 || u.1.count % 20 == 0) = true ∧
    (Split177Hosts.filter fun u => u.2.role == last).map Prod.fst = [20] := by decide +kernel

#print axioms splitIntegralLive177

def SplitWide177Hosts : Profile := [
  (1090,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (5,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (149,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (1,⟨stay,⟨11,10,7,11,true⟩,0,0,0⟩),
  (355,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (64,⟨stay,⟨19,2,2,17,true⟩,0,0,0⟩),
  (192,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (21,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (131,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (99,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (143,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (3,⟨pre,⟨8,13,4,8,true⟩,0,10,0⟩),
  (48,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (7,⟨pre,⟨9,12,3,9,true⟩,1,11,0⟩),
  (27,⟨pre,⟨9,12,4,9,true⟩,0,8,0⟩),
  (1,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (55,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (6,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (37,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (1,⟨pre,⟨12,9,4,12,true⟩,0,7,0⟩),
  (20,⟨pre,⟨12,9,4,12,true⟩,0,8,0⟩),
  (25,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (63,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (1,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (18,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (132,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (128,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (154,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (32,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,13,2,0,false⟩,0,0,13⟩),
  (6,⟨idle,⟨0,14,4,0,false⟩,0,0,14⟩),
  (3,⟨idle,⟨0,18,7,0,false⟩,0,0,15⟩),
  (229,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (1164,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (1036,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (4,⟨idle,⟨0,20,7,0,false⟩,0,0,15⟩),
  (1,⟨idle,⟨2,18,6,2,false⟩,0,0,19⟩),
  (111,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (1,⟨idle,⟨3,18,6,3,false⟩,0,0,15⟩),
  (1,⟨idle,⟨11,7,0,11,false⟩,0,0,12⟩),
  (29,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (69,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def SplitWide177Entries : Entries := [
  (⟨2,0,15,16⟩,⟨1,0,0,0⟩),
  (⟨472,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨222,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨394,0,17,17⟩,⟨0,0,0,0⟩),
  (⟨5,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨149,2,15,16⟩,⟨0,0,0,0⟩),
  (⟨1,3,14,13⟩,⟨0,0,0,0⟩),
  (⟨3,4,5,6⟩,⟨0,0,0,0⟩),
  (⟨64,5,7,7⟩,⟨0,1,0,0⟩),
  (⟨256,4,7,6⟩,⟨0,1,0,1⟩),
  (⟨32,6,7,6⟩,⟨0,1,0,2⟩),
  (⟨32,4,6,6⟩,⟨0,1,1,0⟩),
  (⟨64,4,6,6⟩,⟨0,1,1,1⟩),
  (⟨32,6,6,6⟩,⟨0,1,1,2⟩),
  (⟨128,6,7,7⟩,⟨0,1,1,2⟩)]

theorem splitWideWitness177 :
    jointStage 177 32 SplitWide177Hosts SplitWide177Entries true ∧
    splitChecks 32 SplitWide177Hosts SplitWide177Entries := by
  unfold splitChecks
  decide +kernel

theorem splitWideBoth177 (branch : Erdos151.PriceCheck.Paired.Live.Split.Branch) (sharp : Bool) :
    jointSplit branch 177 32 SplitWide177Hosts SplitWide177Entries sharp :=
  ⟨Erdos151.Cap21.Paired.stageBoth177 (D:=32) (by decide) splitWideWitness177.1 sharp,
   splitWideWitness177.2.all branch⟩

theorem splitWideData177 :
    let L := SplitWide177Hosts
    let U := SplitWide177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    splitTotals L U = (1095,701,1359,0,3,0) ∧ splitTest 32 L U 701 707 1359 480 ∧
    stageTotals false L U = (1244,999,316,149,0) ∧ stageTest false L U 8991 9121 ∧
    stageTotals true L U = (1248,1036,288,182,0) ∧ stageTest true L U 9324 9414 ∧
    nineBalance (false,6) L U = 270 ∧ nineBalance (true,6) L U = 10 ∧
    report 32 L U = (640,704,0,160,2048,768) ∧ clientScore L U = 1376 ∧ linkScore L U = 2176 ∧
    incidenceScore L U = 12736 ∧ excessScore L U = 1920 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (128,320,192,32,64,160) ∧
    jointSeven L (tags U) = ⟨0,2,0,4,2⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((67846:ℤ),(67956:ℤ),(6:ℤ),(16:ℤ)) := by
  unfold stageTest splitTest
  decide +kernel

#print axioms splitWideWitness177
#print axioms splitWideBoth177
#print axioms splitWideData177

theorem splitWideIntegralLive177 :
    (SplitWide177Entries.all fun u => u.2.onSet == 0 || u.1.count % 32 == 0) = true ∧
    (SplitWide177Hosts.filter fun u => u.2.role == last).map Prod.fst = [32] := by decide +kernel

#print axioms splitWideIntegralLive177

def SplitFive177Hosts : Profile := [
  (111,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (707,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (111,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (7,⟨stay,⟨14,7,5,14,true⟩,0,0,0⟩),
  (288,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (120,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (48,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (19,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (94,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (80,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (112,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (39,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (13,⟨pre,⟨8,13,5,8,true⟩,0,8,0⟩),
  (2,⟨pre,⟨9,12,2,9,true⟩,1,11,0⟩),
  (40,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (2,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (29,⟨pre,⟨11,10,5,11,true⟩,3,10,0⟩),
  (28,⟨pre,⟨13,8,1,13,true⟩,0,8,0⟩),
  (52,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (1,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (101,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (18,⟨pre,⟨14,7,3,14,true⟩,0,7,0⟩),
  (96,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (114,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (24,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (2,⟨idle,⟨0,13,2,0,false⟩,0,0,13⟩),
  (81,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,19,7,0,false⟩,0,0,19⟩),
  (3,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (944,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (830,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (54,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (21,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (56,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def SplitFive177Entries : Entries := [
  (⟨111,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,1,15,14⟩,⟨2,0,0,0⟩),
  (⟨1,1,15,16⟩,⟨1,0,0,0⟩),
  (⟨351,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨62,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨292,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨111,2,15,16⟩,⟨0,0,0,0⟩),
  (⟨7,3,8,9⟩,⟨2,0,0,0⟩),
  (⟨240,4,7,6⟩,⟨0,1,0,1⟩),
  (⟨24,5,7,6⟩,⟨0,1,0,2⟩),
  (⟨48,6,7,8⟩,⟨0,1,1,0⟩),
  (⟨44,4,6,6⟩,⟨0,1,1,1⟩),
  (⟨4,4,8,8⟩,⟨0,1,1,1⟩),
  (⟨96,5,7,7⟩,⟨0,1,1,2⟩)]

theorem splitFiveWitness177 :
    jointStage 177 24 SplitFive177Hosts SplitFive177Entries true ∧
    splitChecks 24 SplitFive177Hosts SplitFive177Entries := by
  unfold splitChecks
  decide +kernel

theorem splitFiveBoth177 (branch : Erdos151.PriceCheck.Paired.Live.Split.Branch) (sharp : Bool) :
    jointSplit branch 177 24 SplitFive177Hosts SplitFive177Entries sharp :=
  ⟨Erdos151.Cap21.Paired.stageBoth177 (D:=24) (by decide) splitFiveWitness177.1 sharp,
   splitFiveWitness177.2.all branch⟩

theorem splitFiveData177 :
    let L := SplitFive177Hosts
    let U := SplitFive177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    splitTotals L U = (818,526,1034,0,3,0) ∧ splitTest 24 L U 526 531 1034 360 ∧
    stageTotals false L U = (929,748,257,111,0) ∧ stageTest false L U 6732 6830 ∧
    stageTotals true L U = (936,797,208,153,0) ∧ stageTest true L U 7173 7201 ∧
    nineBalance (false,6) L U = 646 ∧ nineBalance (true,6) L U = 2 ∧
    report 24 L U = (480,528,0,96,1536,552) ∧ clientScore L U = 984 ∧ linkScore L U = 1560 ∧
    incidenceScore L U = 9264 ∧ excessScore L U = 1440 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (72,288,120,48,48,96) ∧
    jointSeven L (tags U) = ⟨0,17,0,34,17⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((50872:ℤ),(50952:ℤ),(678:ℤ),(124:ℤ)) := by
  unfold stageTest splitTest
  decide +kernel

#print axioms splitFiveWitness177
#print axioms splitFiveBoth177
#print axioms splitFiveData177

end Erdos151.Cap21.Limit.LiveCell
