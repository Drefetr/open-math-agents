import ComponentProfiles

/-! A reweighted assignment at (94, 35, -20) pays all component
    thresholds on the same survivors and the same deletion rows. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
open Erdos151.PriceCheck.Paired.Live.Components

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def Component177Hosts : Profile := [
  (142,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (11,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (2,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (42,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (20,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (6,⟨stay,⟨17,4,3,16,true⟩,0,0,0⟩),
  (9,⟨stay,⟨20,1,0,18,true⟩,0,0,0⟩),
  (1,⟨pre,⟨8,13,1,8,true⟩,0,13,0⟩),
  (11,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (4,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (12,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (13,⟨pre,⟨8,13,5,8,true⟩,0,9,0⟩),
  (5,⟨pre,⟨8,13,5,8,true⟩,0,13,0⟩),
  (8,⟨pre,⟨9,12,3,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨9,12,4,9,true⟩,0,8,0⟩),
  (3,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (1,⟨pre,⟨9,12,5,9,true⟩,0,7,0⟩),
  (2,⟨pre,⟨10,11,4,10,true⟩,1,7,0⟩),
  (4,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (4,⟨pre,⟨12,9,4,12,true⟩,0,7,0⟩),
  (10,⟨pre,⟨12,9,4,12,true⟩,0,8,0⟩),
  (5,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (14,⟨pre,⟨12,9,5,12,true⟩,0,6,0⟩),
  (5,⟨pre,⟨13,8,3,13,true⟩,1,6,0⟩),
  (3,⟨pre,⟨14,7,1,14,true⟩,1,7,0⟩),
  (1,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (2,⟨pre,⟨16,4,1,16,true⟩,1,4,0⟩),
  (13,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (18,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,14,3,0,false⟩,0,0,13⟩),
  (74,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (101,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (127,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨2,18,8,2,false⟩,0,0,13⟩),
  (17,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (4,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (7,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Component177Entries : Entries := [
  (⟨7,0,15,16⟩,⟨1,0,0,0⟩),
  (⟨40,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨94,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,0,17,17⟩,⟨0,0,0,0⟩),
  (⟨11,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨2,2,15,14⟩,⟨1,0,0,0⟩),
  (⟨3,3,6,6⟩,⟨0,1,0,0⟩),
  (⟨38,3,6,7⟩,⟨0,1,0,1⟩),
  (⟨4,4,6,7⟩,⟨0,1,0,2⟩),
  (⟨6,5,7,7⟩,⟨1,1,1,0⟩),
  (⟨9,6,6,6⟩,⟨0,1,1,1⟩),
  (⟨1,3,6,6⟩,⟨0,1,1,1⟩),
  (⟨16,4,6,6⟩,⟨0,1,1,2⟩)]

theorem componentWitness177 : jointComponents 177 4 Component177Hosts Component177Entries true := by decide +kernel

theorem componentData177 :
    let L := Component177Hosts
    let U := Component177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    componentTotals L U = (153,152,14,0,0) ∧ componentBalance 14 L U = 468 ∧
    componentBalance 19 L U = 38 ∧
    report 4 L U = (81,88,0,16,257,93) ∧ clientScore L U = 168 ∧ linkScore L U = 265 ∧
    incidenceScore L U = 1560 ∧ excessScore L U = 242 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (13,48,20,6,10,16) ∧
    jointSeven L (tags U) = ⟨0,15,0,30,15⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8504:ℤ),(8486:ℤ),(50:ℤ),(6:ℤ)) := by decide +kernel

#print axioms componentWitness177
#print axioms componentData177

def ComponentSix177Hosts : Profile := [
  (79,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (74,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (2,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (1,⟨stay,⟨11,10,7,11,true⟩,0,0,0⟩),
  (12,⟨stay,⟨19,2,2,17,true⟩,0,0,0⟩),
  (40,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (24,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (2,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (4,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (18,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (7,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (1,⟨pre,⟨8,13,5,8,true⟩,0,8,0⟩),
  (1,⟨pre,⟨8,13,5,8,true⟩,0,11,0⟩),
  (5,⟨pre,⟨8,13,5,8,true⟩,0,12,0⟩),
  (14,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (2,⟨pre,⟨9,12,3,9,true⟩,1,10,0⟩),
  (6,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (2,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (16,⟨pre,⟨10,11,5,10,true⟩,0,8,0⟩),
  (3,⟨pre,⟨11,10,5,11,true⟩,3,10,0⟩),
  (4,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (16,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (3,⟨pre,⟨14,7,3,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,3,14,true⟩,6,7,0⟩),
  (16,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (19,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,13,2,0,false⟩,0,0,13⟩),
  (1,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (1,⟨idle,⟨0,17,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,18,7,0,false⟩,0,0,15⟩),
  (2,⟨idle,⟨0,18,8,0,false⟩,0,0,18⟩),
  (7,⟨idle,⟨0,18,9,0,false⟩,0,0,18⟩),
  (12,⟨idle,⟨0,19,7,0,false⟩,0,0,19⟩),
  (235,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (41,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (2,⟨idle,⟨2,12,2,2,false⟩,0,0,13⟩),
  (1,⟨idle,⟨2,18,5,2,false⟩,0,0,19⟩),
  (1,⟨idle,⟨2,18,6,2,false⟩,0,0,19⟩),
  (2,⟨idle,⟨2,19,8,2,false⟩,0,0,20⟩),
  (13,⟨idle,⟨2,19,9,2,false⟩,0,0,20⟩),
  (6,⟨idle,⟨11,7,0,11,false⟩,0,0,12⟩),
  (4,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (2,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def ComponentSix177Entries : Entries := [
  (⟨79,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨1,1,15,14⟩,⟨2,0,0,0⟩),
  (⟨19,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨54,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨2,2,15,16⟩,⟨0,0,0,0⟩),
  (⟨1,3,14,13⟩,⟨0,0,0,0⟩),
  (⟨8,4,7,7⟩,⟨0,1,0,0⟩),
  (⟨32,5,7,6⟩,⟨0,1,0,1⟩),
  (⟨4,6,6,7⟩,⟨0,1,0,2⟩),
  (⟨4,4,7,6⟩,⟨0,1,1,0⟩),
  (⟨8,5,6,6⟩,⟨0,1,1,1⟩),
  (⟨20,6,6,6⟩,⟨0,1,1,2⟩)]

theorem componentSixWitness177 : jointComponents 177 4 ComponentSix177Hosts ComponentSix177Entries true := by decide +kernel

theorem componentSixData177 :
    let L := ComponentSix177Hosts
    let U := ComponentSix177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    componentTotals L U = (153,153,21,2,0) ∧ componentBalance 14 L U = 1588 ∧
    componentBalance 19 L U = 38 ∧
    report 4 L U = (80,88,0,20,256,96) ∧ clientScore L U = 172 ∧ linkScore L U = 272 ∧
    incidenceScore L U = 1592 ∧ excessScore L U = 240 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (16,40,24,4,8,20) ∧
    jointSeven L (tags U) = ⟨2,2,0,4,2⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8496:ℤ),(8508:ℤ),(312:ℤ),(160:ℤ)) := by decide +kernel

theorem componentSixIntegralLive177 :
    (ComponentSix177Entries.all fun u => u.2.onSet == 0 || u.1.count % 4 == 0) = true ∧
    (ComponentSix177Hosts.filter fun u => u.2.role == last).map Prod.fst = [4] := by decide +kernel

#print axioms componentSixIntegralLive177

#print axioms componentSixWitness177
#print axioms componentSixData177

def ComponentHigh177Hosts : Profile := [
  (3,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (150,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (1,⟨stay,⟨14,7,5,14,true⟩,0,0,0⟩),
  (32,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (44,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (19,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (3,⟨pre,⟨8,13,4,8,true⟩,0,10,0⟩),
  (12,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (6,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (17,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (7,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨10,11,4,10,true⟩,0,8,0⟩),
  (13,⟨pre,⟨11,10,4,11,true⟩,0,8,0⟩),
  (5,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (1,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (1,⟨pre,⟨13,8,1,13,true⟩,0,8,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (18,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (3,⟨pre,⟨14,7,3,14,true⟩,0,7,0⟩),
  (6,⟨pre,⟨17,0,0,17,true⟩,3,0,0⟩),
  (16,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (11,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (2,⟨idle,⟨0,19,7,0,false⟩,0,0,15⟩),
  (59,⟨idle,⟨0,19,7,0,false⟩,0,0,16⟩),
  (11,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (11,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (215,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,20,7,0,false⟩,0,0,15⟩),
  (1,⟨idle,⟨0,20,8,0,false⟩,0,0,16⟩),
  (17,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (1,⟨idle,⟨3,18,6,3,false⟩,0,0,15⟩),
  (1,⟨idle,⟨3,18,7,3,false⟩,0,0,15⟩),
  (4,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (9,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def ComponentHigh177Entries : Entries := [
  (⟨3,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨74,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨76,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,2,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,3,15,16⟩,⟨0,0,0,0⟩),
  (⟨1,4,8,9⟩,⟨2,0,0,0⟩),
  (⟨24,5,6,7⟩,⟨0,1,0,1⟩),
  (⟨20,6,7,6⟩,⟨0,1,0,2⟩),
  (⟨8,5,6,6⟩,⟨0,1,1,1⟩),
  (⟨24,6,6,6⟩,⟨0,1,1,2⟩)]

theorem componentHighWitness177 : jointComponents 177 4 ComponentHigh177Hosts ComponentHigh177Entries true := by decide +kernel

theorem componentHighData177 :
    let L := ComponentHigh177Hosts
    let U := ComponentHigh177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    componentTotals L U = (154,154,14,4,0) ∧ componentBalance 14 L U = 776 ∧
    componentBalance 19 L U = 76 ∧
    report 4 L U = (80,120,0,24,320,100) ∧ clientScore L U = 196 ∧ linkScore L U = 316 ∧
    incidenceScore L U = 1864 ∧ excessScore L U = 272 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (4,32,44,0,8,24) ∧
    jointSeven L (tags U) = ⟨4,2,0,4,2⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8498:ℤ),(8498:ℤ),(28:ℤ),(250:ℤ)) := by decide +kernel

theorem componentHighIntegralLive177 :
    (ComponentHigh177Entries.all fun u => u.2.onSet == 0 || u.1.count % 4 == 0) = true ∧
    (ComponentHigh177Hosts.filter fun u => u.2.role == last).map Prod.fst = [4] := by decide +kernel

#print axioms componentHighIntegralLive177

#print axioms componentHighWitness177
#print axioms componentHighData177

end Erdos151.Cap21.Limit.LiveCell
