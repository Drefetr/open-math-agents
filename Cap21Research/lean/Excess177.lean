import Incidence177
import ExcessPrices

/-! The excess floor excludes both assignments for target 386.
    Test the new assignments on the same labelled degree pairs. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
open Erdos151.PriceCheck.Paired.Live.Excess renaming cut → excessCut

def excessScore (L : Profile) (U : Entries) : ℤ :=
  tally L U (fun _ _ u => excessCut.row u) +
    ws L (fun y => if y.role = last then excessCut.last y.e else 0)

def jointExcess (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) : Prop :=
  jointIncidence n D L U sharp ∧ 60*D ≤ excessScore L U

instance (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) :
    Decidable (jointExcess n D L U sharp) := by
  unfold jointExcess
  infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rejectsIncidences177 (sharp : Bool) :
    excessScore IncidenceSix177Hosts IncidenceSix177Entries = 232 ∧
    excessScore IncidenceSlack177Hosts IncidenceSlack177Entries = 234 ∧
    ¬ jointExcess 177 4 IncidenceSix177Hosts IncidenceSix177Entries sharp ∧
    ¬ jointExcess 177 4 IncidenceSlack177Hosts IncidenceSlack177Entries sharp := by
  have a : excessScore IncidenceSix177Hosts IncidenceSix177Entries = 232 := by decide +kernel
  have b : excessScore IncidenceSlack177Hosts IncidenceSlack177Entries = 234 := by decide +kernel
  exact ⟨a,b,fun h => by have := h.2; omega,fun h => by have := h.2; omega⟩

#print axioms rejectsIncidences177

def Excess177Hosts : Profile := [
  (89,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (37,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (29,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨16,4,4,16,true⟩,0,0,0⟩),
  (48,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (20,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (8,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (1,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (15,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (15,⟨pre,⟨8,13,4,8,true⟩,0,11,0⟩),
  (10,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (7,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (2,⟨pre,⟨9,12,2,9,true⟩,1,10,0⟩),
  (7,⟨pre,⟨9,12,4,9,true⟩,0,8,0⟩),
  (2,⟨pre,⟨9,12,4,9,true⟩,0,10,0⟩),
  (1,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (5,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (3,⟨pre,⟨10,11,4,10,true⟩,1,7,0⟩),
  (4,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (5,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (4,⟨pre,⟨12,9,5,12,true⟩,4,9,0⟩),
  (5,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (2,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (16,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (1,⟨pre,⟨14,7,3,14,true⟩,1,4,0⟩),
  (16,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (18,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (2,⟨idle,⟨0,14,4,0,false⟩,0,0,14⟩),
  (3,⟨idle,⟨0,14,5,0,false⟩,0,0,14⟩),
  (2,⟨idle,⟨0,15,4,0,false⟩,0,0,15⟩),
  (3,⟨idle,⟨0,15,5,0,false⟩,0,0,15⟩),
  (8,⟨idle,⟨0,18,7,0,false⟩,0,0,17⟩),
  (106,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (167,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (3,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (1,⟨idle,⟨0,20,5,0,false⟩,0,0,16⟩),
  (1,⟨idle,⟨2,17,5,2,false⟩,0,0,15⟩),
  (13,⟨idle,⟨2,19,7,2,false⟩,0,0,16⟩),
  (12,⟨idle,⟨2,19,10,2,false⟩,0,0,16⟩),
  (1,⟨idle,⟨3,17,6,3,false⟩,0,0,17⟩),
  (1,⟨idle,⟨9,8,0,9,false⟩,0,0,12⟩),
  (3,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (6,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Excess177Entries : Entries := [
  (⟨54,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨35,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,1,16,16⟩,⟨0,0,0,0⟩),
  (⟨36,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨1,2,16,16⟩,⟨0,0,0,0⟩),
  (⟨3,2,16,17⟩,⟨0,0,0,0⟩),
  (⟨19,2,17,16⟩,⟨0,0,0,0⟩),
  (⟨6,2,17,17⟩,⟨0,0,0,0⟩),
  (⟨1,3,7,8⟩,⟨0,0,0,0⟩),
  (⟨40,4,7,6⟩,⟨0,1,0,1⟩),
  (⟨4,5,6,7⟩,⟨0,1,0,2⟩),
  (⟨8,6,7,8⟩,⟨0,1,1,0⟩),
  (⟨8,4,6,6⟩,⟨0,1,1,1⟩),
  (⟨16,5,6,6⟩,⟨0,1,1,2⟩)]

theorem excessWitness177 : jointExcess 177 4 Excess177Hosts Excess177Entries true := by decide +kernel

theorem excessData177 :
    let L := Excess177Hosts
    let U := Excess177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    report 4 L U = (80,88,0,16,256,92) ∧ clientScore L U = 164 ∧ linkScore L U = 260 ∧
    incidenceScore L U = 1544 ∧ excessScore L U = 240 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (12,48,20,8,8,16) ∧
    jointSeven L (tags U) = ⟨4,0,0,2,2⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8486:ℤ),(8498:ℤ),(86:ℤ),(104:ℤ)) := by decide +kernel

theorem excessIntegralLive177 :
    (Excess177Entries.all fun u => u.2.onSet == 0 || u.1.count % 4 == 0) = true ∧
    (Excess177Hosts.filter fun u => u.2.role == last).map Prod.fst = [4] := by decide +kernel

#print axioms excessWitness177
#print axioms excessData177
#print axioms excessIntegralLive177

def ExcessSix177Hosts : Profile := [
  (29,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (114,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (13,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (48,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (4,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (4,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (20,⟨stay,⟨20,0,0,18,true⟩,0,0,0⟩),
  (2,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (14,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (4,⟨pre,⟨8,13,4,8,true⟩,0,11,0⟩),
  (12,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (1,⟨pre,⟨8,13,5,8,true⟩,0,8,0⟩),
  (1,⟨pre,⟨8,13,5,8,true⟩,0,10,0⟩),
  (6,⟨pre,⟨8,13,5,8,true⟩,0,13,0⟩),
  (11,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (6,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨9,12,5,9,true⟩,0,7,0⟩),
  (3,⟨pre,⟨9,12,5,9,true⟩,1,7,0⟩),
  (1,⟨pre,⟨9,12,6,9,true⟩,0,8,0⟩),
  (2,⟨pre,⟨10,11,3,10,true⟩,1,8,0⟩),
  (6,⟨pre,⟨11,10,5,11,true⟩,3,10,0⟩),
  (3,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (2,⟨pre,⟨12,9,5,12,true⟩,1,4,0⟩),
  (2,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (15,⟨pre,⟨14,7,2,14,true⟩,1,6,0⟩),
  (16,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (1,⟨pre,⟨14,7,4,14,true⟩,6,7,0⟩),
  (1,⟨pre,⟨16,4,1,16,true⟩,1,4,0⟩),
  (14,⟨pre,⟨17,0,0,17,true⟩,3,0,0⟩),
  (16,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (2,⟨idle,⟨0,15,4,0,false⟩,0,0,15⟩),
  (1,⟨idle,⟨0,16,5,0,false⟩,0,0,15⟩),
  (4,⟨idle,⟨0,17,4,0,false⟩,0,0,15⟩),
  (1,⟨idle,⟨0,18,8,0,false⟩,0,0,17⟩),
  (12,⟨idle,⟨0,19,7,0,false⟩,0,0,15⟩),
  (19,⟨idle,⟨0,19,7,0,false⟩,0,0,16⟩),
  (14,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (3,⟨idle,⟨0,19,7,0,false⟩,0,0,18⟩),
  (1,⟨idle,⟨0,19,7,0,false⟩,0,0,19⟩),
  (7,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (62,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (180,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (2,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (1,⟨idle,⟨2,19,7,2,false⟩,0,0,15⟩),
  (6,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (2,⟨idle,⟨2,19,8,2,false⟩,0,0,17⟩),
  (1,⟨idle,⟨2,19,8,2,false⟩,0,0,18⟩),
  (3,⟨idle,⟨2,19,8,2,false⟩,0,0,20⟩),
  (1,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩),
  (3,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (7,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def ExcessSix177Entries : Entries := [
  (⟨1,0,15,16⟩,⟨1,0,0,0⟩),
  (⟨1,0,16,15⟩,⟨1,0,0,0⟩),
  (⟨16,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨11,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨2,1,15,15⟩,⟨2,0,0,0⟩),
  (⟨17,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨95,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨13,2,17,16⟩,⟨0,0,0,0⟩),
  (⟨8,3,6,6⟩,⟨0,1,0,0⟩),
  (⟨32,3,6,7⟩,⟨0,1,0,1⟩),
  (⟨4,4,6,7⟩,⟨0,1,0,2⟩),
  (⟨4,5,7,8⟩,⟨0,1,1,0⟩),
  (⟨8,3,6,6⟩,⟨0,1,1,1⟩),
  (⟨20,6,5,6⟩,⟨0,1,1,2⟩)]

theorem excessSixWitness177 : jointExcess 177 4 ExcessSix177Hosts ExcessSix177Entries true := by decide +kernel

theorem excessSixData177 :
    let L := ExcessSix177Hosts
    let U := ExcessSix177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    report 4 L U = (80,88,0,20,256,96) ∧ clientScore L U = 172 ∧ linkScore L U = 272 ∧
    incidenceScore L U = 1592 ∧ excessScore L U = 240 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (16,40,24,4,8,20) ∧
    jointSeven L (tags U) = ⟨0,6,0,10,6⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8514:ℤ),(8488:ℤ),(110:ℤ),(72:ℤ)) := by decide +kernel

theorem excessSixIntegralLive177 :
    (ExcessSix177Entries.all fun u => u.2.onSet == 0 || u.1.count % 4 == 0) = true ∧
    (ExcessSix177Hosts.filter fun u => u.2.role == last).map Prod.fst = [4] := by decide +kernel

#print axioms excessSixWitness177
#print axioms excessSixData177
#print axioms excessSixIntegralLive177

def ExcessSlack177Hosts : Profile := [
  (155,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨11,10,8,11,true⟩,0,0,0⟩),
  (40,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (24,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (4,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (8,⟨stay,⟨20,1,0,18,true⟩,0,0,0⟩),
  (8,⟨pre,⟨8,13,2,8,true⟩,0,12,0⟩),
  (3,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (15,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (14,⟨pre,⟨8,13,4,8,true⟩,0,11,0⟩),
  (6,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (9,⟨pre,⟨8,13,5,8,true⟩,0,8,0⟩),
  (4,⟨pre,⟨8,13,5,8,true⟩,0,12,0⟩),
  (1,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (1,⟨pre,⟨9,12,4,9,true⟩,1,11,0⟩),
  (5,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (2,⟨pre,⟨10,11,4,10,true⟩,1,7,0⟩),
  (1,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (4,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (4,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (8,⟨pre,⟨13,8,3,13,true⟩,1,6,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (2,⟨pre,⟨14,7,3,14,true⟩,0,7,0⟩),
  (18,⟨pre,⟨14,7,4,14,true⟩,0,6,0⟩),
  (1,⟨pre,⟨16,4,0,16,true⟩,1,4,0⟩),
  (14,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (19,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (20,⟨idle,⟨0,14,4,0,false⟩,0,0,14⟩),
  (22,⟨idle,⟨0,19,6,0,false⟩,0,0,16⟩),
  (3,⟨idle,⟨0,19,7,0,false⟩,0,0,14⟩),
  (150,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (79,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (1,⟨idle,⟨2,17,7,2,false⟩,0,0,16⟩),
  (51,⟨idle,⟨2,19,8,2,false⟩,0,0,17⟩),
  (6,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def ExcessSlack177Entries : Entries := [
  (⟨5,0,14,15⟩,⟨2,0,0,0⟩),
  (⟨72,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨78,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,1,13,14⟩,⟨0,0,0,0⟩),
  (⟨16,2,6,7⟩,⟨0,1,0,1⟩),
  (⟨24,2,7,6⟩,⟨0,1,0,1⟩),
  (⟨4,3,6,7⟩,⟨0,1,0,2⟩),
  (⟨4,4,7,8⟩,⟨0,1,1,0⟩),
  (⟨8,5,6,6⟩,⟨0,1,1,1⟩),
  (⟨20,3,6,6⟩,⟨0,1,1,2⟩)]

theorem excessSlackWitness177 : jointExcess 177 4 ExcessSlack177Hosts ExcessSlack177Entries true := by decide +kernel

theorem excessSlackData177 :
    let L := ExcessSlack177Hosts
    let U := ExcessSlack177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    report 4 L U = (80,96,0,20,272,96) ∧ clientScore L U = 172 ∧ linkScore L U = 272 ∧
    incidenceScore L U = 1600 ∧ excessScore L U = 248 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (8,48,24,4,8,20) ∧
    jointSeven L (tags U) = ⟨2,10,0,20,10⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8496:ℤ),(8496:ℤ),(62:ℤ),(94:ℤ)) := by decide +kernel

theorem excessSlackIntegralLive177 :
    (ExcessSlack177Entries.all fun u => u.2.onSet == 0 || u.1.count % 4 == 0) = true ∧
    (ExcessSlack177Hosts.filter fun u => u.2.role == last).map Prod.fst = [4] := by decide +kernel

#print axioms excessSlackWitness177
#print axioms excessSlackData177
#print axioms excessSlackIntegralLive177

def ExcessNext177Hosts : Profile := [
  (26,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (126,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (4,⟨stay,⟨17,4,1,16,true⟩,0,0,0⟩),
  (20,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (32,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (24,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (2,⟨pre,⟨8,13,2,8,true⟩,0,12,0⟩),
  (16,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (5,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (8,⟨pre,⟨8,13,5,8,true⟩,0,8,0⟩),
  (2,⟨pre,⟨8,13,5,8,true⟩,0,10,0⟩),
  (18,⟨pre,⟨8,13,5,8,true⟩,0,11,0⟩),
  (10,⟨pre,⟨8,13,5,8,true⟩,0,12,0⟩),
  (7,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (2,⟨pre,⟨11,10,3,11,true⟩,0,8,0⟩),
  (1,⟨pre,⟨11,10,4,11,true⟩,0,9,0⟩),
  (5,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (4,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (4,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (1,⟨pre,⟨13,8,3,13,true⟩,0,8,0⟩),
  (2,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (15,⟨pre,⟨14,7,2,14,true⟩,0,6,0⟩),
  (2,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,3,14,true⟩,6,7,0⟩),
  (16,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (19,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (5,⟨idle,⟨0,14,4,0,false⟩,0,0,14⟩),
  (1,⟨idle,⟨0,18,7,0,false⟩,0,0,12⟩),
  (1,⟨idle,⟨0,18,7,0,false⟩,0,0,18⟩),
  (29,⟨idle,⟨0,19,7,0,false⟩,0,0,15⟩),
  (21,⟨idle,⟨0,19,7,0,false⟩,0,0,19⟩),
  (1,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (90,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (140,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,20,6,0,false⟩,0,0,15⟩),
  (30,⟨idle,⟨2,19,8,2,false⟩,0,0,17⟩),
  (12,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩)]

def ExcessNext177Entries : Entries := [
  (⟨6,0,16,15⟩,⟨1,0,0,0⟩),
  (⟨20,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨98,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨28,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨4,2,8,8⟩,⟨1,1,0,0⟩),
  (⟨16,3,8,8⟩,⟨0,1,0,0⟩),
  (⟨24,4,7,6⟩,⟨0,1,0,1⟩),
  (⟨4,5,7,6⟩,⟨0,1,0,2⟩),
  (⟨4,3,8,7⟩,⟨0,1,1,0⟩),
  (⟨8,4,6,6⟩,⟨0,1,1,1⟩),
  (⟨20,5,6,6⟩,⟨0,1,1,2⟩)]

theorem excessNextWitness177 : jointExcess 177 4 ExcessNext177Hosts ExcessNext177Entries true := by decide +kernel

theorem excessNextData177 :
    let L := ExcessNext177Hosts
    let U := ExcessNext177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    report 4 L U = (84,80,0,20,244,100) ∧ clientScore L U = 180 ∧ linkScore L U = 284 ∧
    incidenceScore L U = 1648 ∧ excessScore L U = 240 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (28,32,24,4,8,20) ∧
    jointSeven L (tags U) = ⟨0,10,0,12,6⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8488:ℤ),(8500:ℤ),(150:ℤ),(6:ℤ)) := by decide +kernel

theorem excessNextIntegralLive177 :
    (ExcessNext177Entries.all fun u => u.2.onSet == 0 || u.1.count % 4 == 0) = true ∧
    (ExcessNext177Hosts.filter fun u => u.2.role == last).map Prod.fst = [4] := by decide +kernel

#print axioms excessNextWitness177
#print axioms excessNextData177
#print axioms excessNextIntegralLive177

def ExcessHigh177Hosts : Profile := [
  (5,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (142,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (9,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (32,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (44,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (16,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (3,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (16,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (4,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (2,⟨pre,⟨8,13,5,8,true⟩,0,10,0⟩),
  (5,⟨pre,⟨8,13,6,8,true⟩,0,12,0⟩),
  (1,⟨pre,⟨8,13,6,8,true⟩,0,13,0⟩),
  (8,⟨pre,⟨9,12,3,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨9,12,4,9,true⟩,0,9,0⟩),
  (3,⟨pre,⟨9,12,4,9,true⟩,1,10,0⟩),
  (2,⟨pre,⟨10,11,1,10,true⟩,0,10,0⟩),
  (4,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (13,⟨pre,⟨12,9,4,12,true⟩,1,6,0⟩),
  (2,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (2,⟨pre,⟨13,8,3,13,true⟩,0,8,0⟩),
  (2,⟨pre,⟨13,8,4,13,true⟩,1,4,0⟩),
  (4,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (1,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (10,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (2,⟨pre,⟨14,7,3,14,true⟩,0,7,0⟩),
  (8,⟨pre,⟨14,7,4,14,true⟩,0,6,0⟩),
  (16,⟨pre,⟨17,0,0,17,true⟩,2,0,0⟩),
  (15,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,14,5,0,false⟩,0,0,14⟩),
  (1,⟨idle,⟨0,16,7,0,false⟩,0,0,15⟩),
  (61,⟨idle,⟨0,19,7,0,false⟩,0,0,16⟩),
  (7,⟨idle,⟨0,19,8,0,false⟩,0,0,14⟩),
  (32,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (196,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,20,8,0,false⟩,0,0,16⟩),
  (1,⟨idle,⟨2,18,5,2,false⟩,0,0,19⟩),
  (1,⟨idle,⟨2,18,6,2,false⟩,0,0,19⟩),
  (2,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (13,⟨idle,⟨2,19,8,2,false⟩,0,0,17⟩),
  (2,⟨idle,⟨2,19,9,2,false⟩,0,0,15⟩),
  (1,⟨idle,⟨3,17,7,3,false⟩,0,0,16⟩),
  (1,⟨idle,⟨11,6,0,11,false⟩,0,0,11⟩),
  (3,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (9,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def ExcessHigh177Entries : Entries := [
  (⟨5,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨2,1,15,14⟩,⟨2,0,0,0⟩),
  (⟨2,1,15,15⟩,⟨2,0,0,0⟩),
  (⟨108,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨30,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨9,2,17,16⟩,⟨0,0,0,0⟩),
  (⟨24,3,7,6⟩,⟨0,1,0,1⟩),
  (⟨20,4,7,6⟩,⟨0,1,0,2⟩),
  (⟨8,3,6,6⟩,⟨0,1,1,1⟩),
  (⟨24,4,6,6⟩,⟨0,1,1,2⟩)]

theorem excessHighWitness177 : jointExcess 177 4 ExcessHigh177Hosts ExcessHigh177Entries true := by decide +kernel

theorem excessHighData177 :
    let L := ExcessHigh177Hosts
    let U := ExcessHigh177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    report 4 L U = (80,120,0,24,320,100) ∧ clientScore L U = 196 ∧ linkScore L U = 316 ∧
    incidenceScore L U = 1864 ∧ excessScore L U = 272 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (4,32,44,0,8,24) ∧
    jointSeven L (tags U) = ⟨0,8,0,14,8⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8488:ℤ),(8506:ℤ),(86:ℤ),(40:ℤ)) := by decide +kernel

theorem excessHighIntegralLive177 :
    (ExcessHigh177Entries.all fun u => u.2.onSet == 0 || u.1.count % 4 == 0) = true ∧
    (ExcessHigh177Hosts.filter fun u => u.2.role == last).map Prod.fst = [4] := by decide +kernel

#print axioms excessHighWitness177
#print axioms excessHighData177
#print axioms excessHighIntegralLive177

/-- Each assignment meeting the sharp incidence cut also funds
    the original rate at the same denominator. -/
theorem excessBoth177 {L : Profile} {U : Entries} (h : jointExcess 177 4 L U true)
    (sharp : Bool) : jointExcess 177 4 L U sharp := by
  refine ⟨⟨h.1.1, ?_⟩,h.2⟩
  have a : 1544 ≤ incidenceScore L U := h.1.2
  exact le_trans (by cases sharp <;> decide) a

#print axioms excessBoth177
end Erdos151.Cap21.Limit.LiveCell
