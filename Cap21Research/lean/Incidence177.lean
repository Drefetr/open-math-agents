import Link177
import IncidencePrices

/-! Compare the two targets at the same cell, with exactly the same
    reward. The second target also accounts for an edge between tens. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
open Erdos151.PriceCheck.Paired.Live.Incidence renaming cut → incidenceCut

def incidenceScore (L : Profile) (U : Entries) : ℤ :=
  tally L U (fun _ _ u => (incidenceCut true).row u) +
    ws L (fun y => if y.role = last then (incidenceCut true).last y.e else 0)

def jointIncidence (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) : Prop :=
  jointLink n D L U ∧ (incidenceCut sharp).target*D ≤ incidenceScore L U

instance (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) :
    Decidable (jointIncidence n D L U sharp) := by
  unfold jointIncidence
  infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rejectsLinks177 :
    incidenceScore Link177Hosts Link177Entries = 1488 ∧
    incidenceScore LinkSlack177Hosts LinkSlack177Entries = 1501 ∧
    ¬ jointIncidence 177 4 Link177Hosts Link177Entries false ∧
    ¬ jointIncidence 177 4 LinkSlack177Hosts LinkSlack177Entries false := by
  have a : incidenceScore Link177Hosts Link177Entries = 1488 := by decide +kernel
  have b : incidenceScore LinkSlack177Hosts LinkSlack177Entries = 1501 := by decide +kernel
  exact ⟨a,b,fun h => by have x : 1536 ≤ incidenceScore Link177Hosts Link177Entries := h.2; omega,
    fun h => by have x : 1536 ≤ incidenceScore LinkSlack177Hosts LinkSlack177Entries := h.2; omega⟩

def Incidence177Hosts : Profile := [
  (126,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (30,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (12,⟨stay,⟨18,3,2,16,true⟩,0,0,0⟩),
  (3,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (41,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (20,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (4,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (15,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (9,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (12,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (6,⟨pre,⟨8,13,6,8,true⟩,0,13,0⟩),
  (1,⟨pre,⟨9,12,2,9,true⟩,1,10,0⟩),
  (6,⟨pre,⟨9,12,4,9,true⟩,0,9,0⟩),
  (1,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (2,⟨pre,⟨9,12,4,9,true⟩,1,10,0⟩),
  (6,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (2,⟨pre,⟨11,10,4,11,true⟩,0,8,0⟩),
  (3,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (5,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (5,⟨pre,⟨12,9,2,12,true⟩,4,9,0⟩),
  (10,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (4,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (14,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (2,⟨pre,⟨14,7,3,14,true⟩,1,4,0⟩),
  (14,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (18,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (2,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (18,⟨idle,⟨0,14,5,0,false⟩,0,0,14⟩),
  (5,⟨idle,⟨0,15,5,0,false⟩,0,0,15⟩),
  (2,⟨idle,⟨0,16,5,0,false⟩,0,0,16⟩),
  (1,⟨idle,⟨0,17,6,0,false⟩,0,0,17⟩),
  (51,⟨idle,⟨0,19,7,0,false⟩,0,0,15⟩),
  (11,⟨idle,⟨0,19,7,0,false⟩,0,0,19⟩),
  (159,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (21,⟨idle,⟨0,20,7,0,false⟩,0,0,15⟩),
  (2,⟨idle,⟨2,19,7,2,false⟩,0,0,15⟩),
  (2,⟨idle,⟨2,19,8,2,false⟩,0,0,18⟩),
  (52,⟨idle,⟨2,19,9,2,false⟩,0,0,17⟩),
  (5,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Incidence177Entries : Entries := [
  (⟨4,0,15,14⟩,⟨2,0,0,0⟩),
  (⟨59,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨63,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨28,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨2,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨4,2,8,8⟩,⟨0,1,0,0⟩),
  (⟨3,3,8,8⟩,⟨0,1,0,0⟩),
  (⟨1,4,6,6⟩,⟨0,1,0,0⟩),
  (⟨27,4,6,7⟩,⟨0,1,0,1⟩),
  (⟨9,4,7,6⟩,⟨0,1,0,1⟩),
  (⟨8,2,7,8⟩,⟨0,1,1,0⟩),
  (⟨4,4,6,6⟩,⟨0,1,1,1⟩),
  (⟨20,5,6,6⟩,⟨0,1,1,2⟩)]

theorem incidenceWitness177 : jointIncidence 177 4 Incidence177Hosts Incidence177Entries false := by decide +kernel

theorem incidenceData177 :
    let L := Incidence177Hosts
    let U := Incidence177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    report 4 L U = (80,80,0,20,240,96) ∧ clientScore L U = 164 ∧ linkScore L U = 260 ∧
    incidenceScore L U = 1536 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (20,40,20,8,4,20) ∧
    jointSeven L (tags U) = ⟨0,8,0,16,8⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8496:ℤ),(8486:ℤ),(24:ℤ),(6:ℤ)) := by decide +kernel

def IncidenceSlack177Hosts : Profile := [
  (155,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (2,⟨stay,⟨17,4,1,16,true⟩,0,0,0⟩),
  (1,⟨stay,⟨17,4,3,16,true⟩,0,0,0⟩),
  (44,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (8,⟨stay,⟨18,3,2,16,true⟩,0,0,0⟩),
  (1,⟨stay,⟨19,2,2,17,true⟩,0,0,0⟩),
  (21,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (11,⟨pre,⟨8,13,2,8,true⟩,0,12,0⟩),
  (2,⟨pre,⟨8,13,2,8,true⟩,0,13,0⟩),
  (15,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (4,⟨pre,⟨8,13,7,8,true⟩,0,13,0⟩),
  (13,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (2,⟨pre,⟨9,12,4,9,true⟩,0,8,0⟩),
  (5,⟨pre,⟨9,12,4,9,true⟩,0,10,0⟩),
  (6,⟨pre,⟨9,12,6,9,true⟩,1,12,0⟩),
  (3,⟨pre,⟨10,11,2,10,true⟩,1,10,0⟩),
  (4,⟨pre,⟨10,11,4,10,true⟩,1,7,0⟩),
  (5,⟨pre,⟨11,10,6,11,true⟩,3,10,0⟩),
  (3,⟨pre,⟨12,9,3,12,true⟩,0,8,0⟩),
  (6,⟨pre,⟨12,9,5,12,true⟩,0,6,0⟩),
  (4,⟨pre,⟨12,9,5,12,true⟩,4,9,0⟩),
  (9,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (1,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (10,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (4,⟨pre,⟨14,7,3,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,3,14,true⟩,1,4,0⟩),
  (14,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (18,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (2,⟨last,⟨17,0,0,17,true⟩,0,0,0⟩),
  (2,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (173,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (113,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (10,⟨idle,⟨2,12,1,2,false⟩,0,0,13⟩),
  (1,⟨idle,⟨2,19,5,2,false⟩,0,0,15⟩),
  (19,⟨idle,⟨2,19,7,2,false⟩,0,0,15⟩),
  (5,⟨idle,⟨2,19,8,2,false⟩,0,0,14⟩),
  (1,⟨idle,⟨2,19,8,2,false⟩,0,0,20⟩),
  (2,⟨idle,⟨9,8,0,9,false⟩,0,0,12⟩),
  (6,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩),
  (2,⟨idle,⟨11,6,0,11,false⟩,0,0,11⟩)]

def IncidenceSlack177Entries : Entries := [
  (⟨57,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨98,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨2,1,8,8⟩,⟨1,1,0,0⟩),
  (⟨1,2,8,8⟩,⟨1,1,0,0⟩),
  (⟨6,3,6,6⟩,⟨0,1,0,0⟩),
  (⟨36,3,6,7⟩,⟨0,1,0,1⟩),
  (⟨8,4,8,7⟩,⟨0,1,1,0⟩),
  (⟨1,5,8,9⟩,⟨0,1,1,0⟩),
  (⟨2,3,6,6⟩,⟨0,1,1,1⟩),
  (⟨21,6,6,6⟩,⟨0,1,1,2⟩)]

theorem incidenceSlackWitness177 : jointIncidence 177 4 IncidenceSlack177Hosts IncidenceSlack177Entries true := by decide +kernel

theorem incidenceSlackData177 :
    let L := IncidenceSlack177Hosts
    let U := IncidenceSlack177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    report 4 L U = (81,80,0,21,241,98) ∧ clientScore L U = 166 ∧ linkScore L U = 264 ∧
    incidenceScore L U = 1564 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (22,38,21,9,2,21) ∧
    jointSeven L (tags U) = ⟨0,3,0,0,0⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8504:ℤ),(8492:ℤ),(10:ℤ),(62:ℤ)) := by decide +kernel

def IncidenceSix177Hosts : Profile := [
  (33,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (120,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨12,9,6,12,true⟩,0,0,0⟩),
  (1,⟨stay,⟨12,9,7,12,true⟩,0,0,0⟩),
  (8,⟨stay,⟨18,3,2,16,true⟩,0,0,0⟩),
  (36,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (24,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (8,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (8,⟨pre,⟨8,13,2,8,true⟩,0,12,0⟩),
  (15,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (4,⟨pre,⟨8,13,4,8,true⟩,0,10,0⟩),
  (3,⟨pre,⟨8,13,4,8,true⟩,0,11,0⟩),
  (5,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (5,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (2,⟨pre,⟨8,13,5,8,true⟩,0,8,0⟩),
  (13,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (7,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨10,11,5,10,true⟩,2,11,0⟩),
  (4,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (4,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (6,⟨pre,⟨13,8,3,13,true⟩,0,8,0⟩),
  (11,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (13,⟨pre,⟨14,7,2,14,true⟩,0,6,0⟩),
  (3,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,3,14,true⟩,6,7,0⟩),
  (2,⟨pre,⟨16,4,1,16,true⟩,1,4,0⟩),
  (14,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (19,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,18,7,0,false⟩,0,0,15⟩),
  (151,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (160,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (2,⟨idle,⟨0,20,5,0,false⟩,0,0,19⟩),
  (4,⟨idle,⟨2,19,7,2,false⟩,0,0,16⟩),
  (14,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def IncidenceSix177Entries : Entries := [
  (⟨1,0,16,16⟩,⟨1,0,0,0⟩),
  (⟨32,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨1,1,15,15⟩,⟨2,0,0,0⟩),
  (⟨66,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨53,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,2,16,17⟩,⟨0,0,0,0⟩),
  (⟨1,3,10,10⟩,⟨0,0,0,0⟩),
  (⟨1,4,13,13⟩,⟨0,0,0,0⟩),
  (⟨8,5,8,8⟩,⟨0,1,0,0⟩),
  (⟨4,6,6,6⟩,⟨0,1,0,0⟩),
  (⟨28,6,7,6⟩,⟨0,1,0,1⟩),
  (⟨4,7,7,6⟩,⟨0,1,0,2⟩),
  (⟨8,8,8,8⟩,⟨0,1,1,0⟩),
  (⟨4,6,6,6⟩,⟨0,1,1,1⟩),
  (⟨20,7,6,6⟩,⟨0,1,1,2⟩)]

theorem incidenceSixWitness177 : jointIncidence 177 4 IncidenceSix177Hosts IncidenceSix177Entries true := by decide +kernel

theorem incidenceSixData177 :
    let L := IncidenceSix177Hosts
    let U := IncidenceSix177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    report 4 L U = (80,80,0,20,240,96) ∧ clientScore L U = 168 ∧ linkScore L U = 268 ∧
    incidenceScore L U = 1584 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (24,32,24,8,4,20) ∧
    jointSeven L (tags U) = ⟨12,3,0,9,6⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8480:ℤ),(8494:ℤ),(62:ℤ),(144:ℤ)) := by decide +kernel

/-- Live survivor labels have integer multiplicity and the last host is unsplit. -/
theorem incidenceIntegralLive177 :
    (IncidenceSix177Entries.all fun u => u.2.onSet == 0 || u.1.count % 4 == 0) = true ∧
    (IncidenceSix177Hosts.filter fun u => u.2.role == last).map Prod.fst = [4] := by decide +kernel

theorem rejectsIncidence177 : ¬ jointIncidence 177 4 Incidence177Hosts Incidence177Entries true := by
  intro h
  have a : incidenceScore Incidence177Hosts Incidence177Entries = 1536 := incidenceData177.2.2.2.1
  have b : 1544 ≤ incidenceScore Incidence177Hosts Incidence177Entries := h.2
  omega

theorem incidenceBoth177 (sharp : Bool) :
    jointIncidence 177 4 IncidenceSix177Hosts IncidenceSix177Entries sharp := by
  refine ⟨incidenceSixWitness177.1, ?_⟩
  have a : incidenceScore IncidenceSix177Hosts IncidenceSix177Entries = 1584 :=
    incidenceSixData177.2.2.2.1
  rw [a]
  cases sharp <;> decide

#print axioms rejectsLinks177
#print axioms incidenceWitness177
#print axioms incidenceData177
#print axioms rejectsIncidence177
#print axioms incidenceSlackWitness177
#print axioms incidenceSlackData177
#print axioms incidenceSixWitness177
#print axioms incidenceSixData177
#print axioms incidenceIntegralLive177
#print axioms incidenceBoth177
end Erdos151.Cap21.Limit.LiveCell
