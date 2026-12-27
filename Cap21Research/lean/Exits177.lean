import InitialProfiles

/-! Intermediate tests and simultaneous witnesses at (94, 35, -20). -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
open Erdos151.PriceCheck.Paired.Live.Components (lost units boundary)

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def Outside177Hosts : Profile := [
  (154,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (8,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (4,⟨stay,⟨19,2,2,17,true⟩,0,0,0⟩),
  (40,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (24,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (2,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (14,⟨pre,⟨8,13,2,8,true⟩,0,12,0⟩),
  (4,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (6,⟨pre,⟨8,13,3,8,true⟩,0,13,0⟩),
  (14,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (2,⟨pre,⟨9,12,2,9,true⟩,1,11,0⟩),
  (8,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (7,⟨pre,⟨9,12,3,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨10,11,2,10,true⟩,2,11,0⟩),
  (3,⟨pre,⟨10,11,4,10,true⟩,0,9,0⟩),
  (2,⟨pre,⟨10,11,4,10,true⟩,1,7,0⟩),
  (1,⟨pre,⟨11,10,2,11,true⟩,3,10,0⟩),
  (3,⟨pre,⟨11,10,5,11,true⟩,3,10,0⟩),
  (2,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (10,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (6,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (1,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (16,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (3,⟨pre,⟨14,7,3,14,true⟩,0,7,0⟩),
  (8,⟨pre,⟨17,0,0,17,true⟩,2,0,0⟩),
  (8,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (19,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,14,4,0,false⟩,0,0,14⟩),
  (9,⟨idle,⟨0,19,7,0,false⟩,0,0,15⟩),
  (162,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (136,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,20,7,0,false⟩,0,0,15⟩),
  (9,⟨idle,⟨2,19,7,2,false⟩,0,0,19⟩),
  (1,⟨idle,⟨4,17,6,4,false⟩,0,0,15⟩),
  (1,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩),
  (3,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (9,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Outside177Entries : Entries := [
  (⟨1,0,14,15⟩,⟨2,0,0,0⟩),
  (⟨72,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨39,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨42,0,17,17⟩,⟨0,0,0,0⟩),
  (⟨1,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,2,15,16⟩,⟨0,0,0,0⟩),
  (⟨4,3,8,8⟩,⟨0,1,0,0⟩),
  (⟨4,4,7,7⟩,⟨0,1,0,0⟩),
  (⟨32,5,7,6⟩,⟨0,1,0,1⟩),
  (⟨4,6,6,7⟩,⟨0,1,0,2⟩),
  (⟨4,3,7,8⟩,⟨0,1,1,0⟩),
  (⟨8,5,6,6⟩,⟨0,1,1,1⟩),
  (⟨20,6,6,6⟩,⟨0,1,1,2⟩)]

theorem outsideWitness177 : jointComponents 177 4 Outside177Hosts Outside177Entries true := by decide +kernel

theorem outsideData177 :
    let L := Outside177Hosts
    let U := Outside177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    componentTotals L U = (155,113,7,0,0) ∧ componentBalance 14 L U = 1026 ∧
    linkBalance L U = -80 ∧ crossBalance 11 L U = -710 ∧ crossBalance 14 L U = -708 ∧
    report 4 L U = (80,88,0,20,256,96) ∧ clientScore L U = 172 ∧ linkScore L U = 272 ∧
    incidenceScore L U = 1592 ∧ excessScore L U = 240 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (16,40,24,4,8,20) ∧
    jointSeven L (tags U) = ⟨0,2,0,4,2⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8486:ℤ),(8496:ℤ),(20:ℤ),(10:ℤ)) := by decide +kernel

theorem outsideIntegralLive177 :
    (Outside177Entries.all fun u => u.2.onSet == 0 || u.1.count % 4 == 0) = true ∧
    (Outside177Hosts.filter fun u => u.2.role == last).map Prod.fst = [4] := by decide +kernel

#print axioms outsideIntegralLive177

#print axioms outsideWitness177
#print axioms outsideData177

def EndpointSix177Hosts : Profile := [
  (150,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (3,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (3,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (12,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (40,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (24,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (10,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (13,⟨pre,⟨8,13,2,8,true⟩,0,12,0⟩),
  (3,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (8,⟨pre,⟨8,13,3,8,true⟩,0,13,0⟩),
  (17,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (3,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (6,⟨pre,⟨9,12,3,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨10,11,2,10,true⟩,2,11,0⟩),
  (1,⟨pre,⟨10,11,4,10,true⟩,0,9,0⟩),
  (1,⟨pre,⟨10,11,4,10,true⟩,1,7,0⟩),
  (4,⟨pre,⟨11,10,5,11,true⟩,3,10,0⟩),
  (2,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (8,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (8,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (1,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (14,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (5,⟨pre,⟨14,7,3,14,true⟩,0,7,0⟩),
  (16,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (19,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (197,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (111,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,20,7,0,false⟩,0,0,15⟩),
  (10,⟨idle,⟨2,19,7,2,false⟩,0,0,19⟩),
  (3,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (10,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def EndpointSix177Entries : Entries := [
  (⟨67,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨33,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨50,0,17,17⟩,⟨0,0,0,0⟩),
  (⟨3,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨3,2,15,16⟩,⟨0,0,0,0⟩),
  (⟨8,3,8,8⟩,⟨0,1,0,0⟩),
  (⟨32,4,7,6⟩,⟨0,1,0,1⟩),
  (⟨4,5,6,7⟩,⟨0,1,0,2⟩),
  (⟨4,3,7,8⟩,⟨0,1,1,0⟩),
  (⟨8,4,6,6⟩,⟨0,1,1,1⟩),
  (⟨20,5,6,6⟩,⟨0,1,1,2⟩)]

theorem endpointSixWitness177 : jointComponents 177 4 EndpointSix177Hosts EndpointSix177Entries true := by decide +kernel

theorem endpointSixData177 :
    let L := EndpointSix177Hosts
    let U := EndpointSix177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    componentTotals L U = (153,103,21,0,0) ∧ componentBalance 14 L U = 3310 ∧
    linkBalance L U = 12 ∧ crossBalance 11 L U = -322 ∧ crossBalance 14 L U = -236 ∧
    report 4 L U = (80,88,0,20,256,96) ∧ clientScore L U = 172 ∧ linkScore L U = 272 ∧
    incidenceScore L U = 1592 ∧ excessScore L U = 240 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (16,40,24,4,8,20) ∧
    jointSeven L (tags U) = ⟨0,0,0,0,0⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8484:ℤ),(8494:ℤ),(18:ℤ),(10:ℤ)) := by decide +kernel

theorem endpointSixIntegralLive177 :
    (EndpointSix177Entries.all fun u => u.2.onSet == 0 || u.1.count % 4 == 0) = true ∧
    (EndpointSix177Hosts.filter fun u => u.2.role == last).map Prod.fst = [4] := by decide +kernel

#print axioms endpointSixIntegralLive177

#print axioms endpointSixWitness177
#print axioms endpointSixData177

def Exit177Hosts : Profile := [
  (4,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (143,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (3,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (5,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (9,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (42,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (20,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (6,⟨stay,⟨20,1,0,18,true⟩,0,0,0⟩),
  (15,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (3,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (11,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (18,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (3,⟨pre,⟨8,13,5,8,true⟩,0,12,0⟩),
  (6,⟨pre,⟨8,13,5,8,true⟩,0,13,0⟩),
  (3,⟨pre,⟨9,12,4,9,true⟩,0,8,0⟩),
  (1,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (6,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (5,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (4,⟨pre,⟨12,9,4,12,true⟩,0,8,0⟩),
  (1,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (9,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (16,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (4,⟨pre,⟨14,7,3,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,3,14,true⟩,6,7,0⟩),
  (15,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (19,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,19,7,0,false⟩,0,0,16⟩),
  (33,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (137,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (135,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (13,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (8,⟨idle,⟨11,7,0,11,false⟩,0,0,12⟩),
  (5,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩)]

def Exit177Entries : Entries := [
  (⟨4,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨7,1,15,16⟩,⟨1,0,0,0⟩),
  (⟨14,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨69,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨53,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨3,2,17,16⟩,⟨0,0,0,0⟩),
  (⟨5,3,15,16⟩,⟨0,0,0,0⟩),
  (⟨9,4,8,8⟩,⟨0,1,0,0⟩),
  (⟨32,5,6,7⟩,⟨0,1,0,1⟩),
  (⟨4,6,7,6⟩,⟨0,1,0,2⟩),
  (⟨6,7,6,6⟩,⟨0,1,1,1⟩),
  (⟨10,5,6,6⟩,⟨0,1,1,1⟩),
  (⟨16,6,6,6⟩,⟨0,1,1,2⟩)]

theorem exitWitness177 : jointExits 177 4 Exit177Hosts Exit177Entries true := by decide +kernel

theorem exitData177 :
    let L := Exit177Hosts
    let U := Exit177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    componentTotals L U = (150,97,35,0,0) ∧ componentBalance 14 L U = 5414 ∧
    linkBalance L U = 62 ∧ crossBalance 11 L U = 26 ∧ crossBalance 14 L U = 204 ∧
    report 4 L U = (81,88,0,16,257,93) ∧ clientScore L U = 174 ∧ linkScore L U = 271 ∧
    incidenceScore L U = 1560 ∧ excessScore L U = 242 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (13,48,20,0,16,16) ∧
    jointSeven L (tags U) = ⟨0,7,0,14,7⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8500:ℤ),(8486:ℤ),(194:ℤ),(0:ℤ)) := by decide +kernel

#print axioms exitWitness177
#print axioms exitData177

def ExitSix177Hosts : Profile := [
  (142,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (9,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (5,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (12,⟨stay,⟨19,2,2,17,true⟩,0,0,0⟩),
  (40,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (24,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (16,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (12,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (19,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (3,⟨pre,⟨8,13,4,8,true⟩,0,10,0⟩),
  (6,⟨pre,⟨8,13,5,8,true⟩,0,13,0⟩),
  (6,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (3,⟨pre,⟨10,11,4,10,true⟩,0,8,0⟩),
  (1,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (2,⟨pre,⟨11,10,2,11,true⟩,3,10,0⟩),
  (3,⟨pre,⟨11,10,5,11,true⟩,3,10,0⟩),
  (4,⟨pre,⟨12,9,4,12,true⟩,0,8,0⟩),
  (1,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (9,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (1,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (16,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (3,⟨pre,⟨14,7,3,14,true⟩,0,7,0⟩),
  (16,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (19,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (2,⟨idle,⟨0,13,2,0,false⟩,0,0,13⟩),
  (1,⟨idle,⟨0,14,4,0,false⟩,0,0,14⟩),
  (4,⟨idle,⟨0,18,7,0,false⟩,0,0,15⟩),
  (31,⟨idle,⟨0,19,7,0,false⟩,0,0,16⟩),
  (116,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (145,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (1,⟨idle,⟨2,18,5,2,false⟩,0,0,19⟩),
  (14,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (5,⟨idle,⟨2,19,9,2,false⟩,0,0,20⟩),
  (8,⟨idle,⟨11,7,0,11,false⟩,0,0,12⟩),
  (3,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (1,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def ExitSix177Entries : Entries := [
  (⟨4,0,15,16⟩,⟨1,0,0,0⟩),
  (⟨71,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨15,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨52,0,17,17⟩,⟨0,0,0,0⟩),
  (⟨9,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨5,2,15,16⟩,⟨0,0,0,0⟩),
  (⟨8,3,7,7⟩,⟨0,1,0,0⟩),
  (⟨32,4,7,6⟩,⟨0,1,0,1⟩),
  (⟨4,5,7,6⟩,⟨0,1,0,2⟩),
  (⟨4,3,7,6⟩,⟨0,1,1,0⟩),
  (⟨8,4,6,6⟩,⟨0,1,1,1⟩),
  (⟨20,5,6,6⟩,⟨0,1,1,2⟩)]

theorem exitSixWitness177 : jointExits 177 4 ExitSix177Hosts ExitSix177Entries true := by decide +kernel

theorem exitSixData177 :
    let L := ExitSix177Hosts
    let U := ExitSix177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    componentTotals L U = (151,99,35,0,0) ∧ componentBalance 14 L U = 5366 ∧
    linkBalance L U = 50 ∧ crossBalance 11 L U = 10 ∧ crossBalance 14 L U = 188 ∧
    report 4 L U = (80,88,0,20,256,96) ∧ clientScore L U = 172 ∧ linkScore L U = 272 ∧
    incidenceScore L U = 1592 ∧ excessScore L U = 240 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (16,40,24,4,8,20) ∧
    jointSeven L (tags U) = ⟨0,4,0,8,4⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8486:ℤ),(8502:ℤ),(12:ℤ),(2:ℤ)) := by decide +kernel

theorem exitSixIntegralLive177 :
    (ExitSix177Entries.all fun u => u.2.onSet == 0 || u.1.count % 4 == 0) = true ∧
    (ExitSix177Hosts.filter fun u => u.2.role == last).map Prod.fst = [4] := by decide +kernel

#print axioms exitSixIntegralLive177

#print axioms exitSixWitness177
#print axioms exitSixData177

/-- The two intermediate profiles distinguish the successive tests. -/
theorem exitSteps177 :
    (11*tally Outside177Hosts Outside177Entries lost = 1243) ∧
    8*tally Outside177Hosts Outside177Entries units +
      tally Outside177Hosts Outside177Entries boundary +
      6*(jointSeven Outside177Hosts (tags Outside177Entries)).slack2 = 1247 ∧
    linkBalance Outside177Hosts Outside177Entries < 0 ∧
    0 ≤ linkBalance EndpointSix177Hosts EndpointSix177Entries ∧
    crossBalance 14 EndpointSix177Hosts EndpointSix177Entries < 0 := by decide +kernel

/-- The balance is twice the crossing surplus, in numerator units.
    Both minima occur at M = 11. -/
theorem exitMinima177 :
    crossBalance 11 Exit177Hosts Exit177Entries = 2*13 ∧
    crossBalance 11 ExitSix177Hosts ExitSix177Entries = 2*5 ∧
    ∀ r, 2*13 ≤ crossBalance r Exit177Hosts Exit177Entries ∧
         2*5 ≤ crossBalance r ExitSix177Hosts ExitSix177Entries := by decide +kernel

#print axioms exitSteps177
#print axioms exitMinima177
end Erdos151.Cap21.Limit.LiveCell
