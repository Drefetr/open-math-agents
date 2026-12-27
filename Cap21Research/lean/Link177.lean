import Client177
import LinkPrices

/-! The target-65 cut excludes both effective-client profiles. Two other
    weighted assignments meet all constraints at the same cell. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role Erdos151.PriceCheck.Paired.Live

def linkScore (L : Profile) (U : Entries) : ℤ :=
  tally L U (fun _ _ u => Link.cut.row u) +
    ws L (fun y => if y.role = last then Link.cut.last y.e else 0)

def jointLink (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  jointClients n D L U ∧ 65*D ≤ linkScore L U

instance (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) : Decidable (jointLink n D L U) := by
  unfold jointLink
  infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rejectsClients177 :
    linkScore Client177Hosts Client177Entries = 256 ∧
    linkScore Slack177Hosts Slack177Entries = 258 ∧
    ¬ jointLink 177 4 Client177Hosts Client177Entries ∧
    ¬ jointLink 177 4 Slack177Hosts Slack177Entries := by
  have a : linkScore Client177Hosts Client177Entries = 256 := by decide +kernel
  have b : linkScore Slack177Hosts Slack177Entries = 258 := by decide +kernel
  exact ⟨a,b,fun h => by have := h.2; omega,fun h => by have := h.2; omega⟩


def Link177Hosts : Profile := [
  (2,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (150,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (3,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨14,7,7,14,true⟩,0,0,0⟩),
  (12,⟨stay,⟨19,2,1,17,true⟩,0,0,0⟩),
  (48,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (16,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (18,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (3,⟨pre,⟨8,13,4,8,true⟩,0,10,0⟩),
  (1,⟨pre,⟨8,13,4,8,true⟩,0,11,0⟩),
  (8,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (8,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (1,⟨pre,⟨8,13,5,8,true⟩,0,8,0⟩),
  (15,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (3,⟨pre,⟨9,12,3,9,true⟩,1,10,0⟩),
  (6,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (3,⟨pre,⟨10,11,5,10,true⟩,0,8,0⟩),
  (3,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (4,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (8,⟨pre,⟨12,9,3,12,true⟩,0,8,0⟩),
  (4,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (1,⟨pre,⟨13,8,3,13,true⟩,5,8,0⟩),
  (4,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (17,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (14,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (17,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,18,9,0,false⟩,0,0,15⟩),
  (204,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (1,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (90,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (13,⟨idle,⟨0,20,6,0,false⟩,0,0,16⟩),
  (1,⟨idle,⟨3,11,1,3,false⟩,0,0,12⟩),
  (11,⟨idle,⟨3,18,5,3,false⟩,0,0,17⟩),
  (3,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (8,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Link177Entries : Entries := [
  (⟨2,0,16,15⟩,⟨1,0,0,0⟩),
  (⟨1,1,14,15⟩,⟨2,0,0,0⟩),
  (⟨51,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨98,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,2,15,16⟩,⟨1,0,0,0⟩),
  (⟨1,2,16,16⟩,⟨1,0,0,0⟩),
  (⟨1,2,16,17⟩,⟨0,0,0,0⟩),
  (⟨1,3,9,9⟩,⟨0,0,0,0⟩),
  (⟨12,4,7,7⟩,⟨0,1,0,0⟩),
  (⟨32,5,6,7⟩,⟨0,1,0,1⟩),
  (⟨16,5,6,6⟩,⟨0,1,1,1⟩),
  (⟨16,6,6,6⟩,⟨0,1,1,2⟩)]

theorem linkWitness177 : jointLink 177 4 Link177Hosts Link177Entries := by decide +kernel

theorem linkData177 :
    let L := Link177Hosts
    let U := Link177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    report 4 L U = (80,80,0,16,240,92) ∧ clientScore L U = 168 ∧ linkScore L U = 260 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (16,48,16,0,16,16) ∧
    jointSeven L (tags U) = ⟨6,6,0,14,8⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8504:ℤ),(8490:ℤ),(142:ℤ),(64:ℤ)) := by decide +kernel

def LinkSlack177Hosts : Profile := [
  (26,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (120,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (7,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨9,12,2,9,true⟩,0,0,0⟩),
  (1,⟨stay,⟨13,8,8,13,true⟩,0,0,0⟩),
  (4,⟨stay,⟨17,4,1,16,true⟩,0,0,0⟩),
  (5,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (51,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (1,⟨stay,⟨20,0,0,18,true⟩,0,0,0⟩),
  (16,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (18,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (3,⟨pre,⟨8,13,4,8,true⟩,0,10,0⟩),
  (16,⟨pre,⟨8,13,4,8,true⟩,0,11,0⟩),
  (12,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (7,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (6,⟨pre,⟨9,12,4,9,true⟩,0,8,0⟩),
  (5,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (8,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (5,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (1,⟨pre,⟨12,9,3,12,true⟩,0,8,0⟩),
  (4,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (3,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,1,6,0⟩),
  (16,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (1,⟨pre,⟨14,7,3,14,true⟩,6,7,0⟩),
  (15,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (19,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (15,⟨idle,⟨0,16,5,0,false⟩,0,0,16⟩),
  (82,⟨idle,⟨0,19,7,0,false⟩,0,0,16⟩),
  (4,⟨idle,⟨0,19,7,0,false⟩,0,0,19⟩),
  (112,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (81,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨2,17,5,2,false⟩,0,0,15⟩),
  (1,⟨idle,⟨2,19,7,2,false⟩,0,0,15⟩),
  (27,⟨idle,⟨2,19,10,2,false⟩,0,0,19⟩),
  (3,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (6,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def LinkSlack177Entries : Entries := [
  (⟨26,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨49,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨71,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,2,16,16⟩,⟨1,0,0,0⟩),
  (⟨6,2,17,17⟩,⟨0,0,0,0⟩),
  (⟨1,3,15,16⟩,⟨0,0,0,0⟩),
  (⟨1,4,12,12⟩,⟨1,0,0,0⟩),
  (⟨1,5,8,8⟩,⟨0,0,0,0⟩),
  (⟨3,5,8,8⟩,⟨1,1,0,0⟩),
  (⟨5,6,8,8⟩,⟨0,1,0,0⟩),
  (⟨4,7,6,6⟩,⟨0,1,0,0⟩),
  (⟨32,7,6,7⟩,⟨0,1,0,1⟩),
  (⟨15,7,6,6⟩,⟨0,1,1,1⟩),
  (⟨1,8,5,6⟩,⟨0,1,1,2⟩),
  (⟨16,9,6,6⟩,⟨0,1,1,2⟩)]

theorem linkSlackWitness177 : jointLink 177 4 LinkSlack177Hosts LinkSlack177Entries := by decide +kernel

theorem linkSlackData177 :
    let L := LinkSlack177Hosts
    let U := LinkSlack177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    report 4 L U = (80,81,0,17,242,93) ∧ clientScore L U = 169 ∧ linkScore L U = 262 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (16,47,17,0,15,17) ∧
    jointSeven L (tags U) = ⟨0,5,0,1,1⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8502:ℤ),(8488:ℤ),(50:ℤ),(26:ℤ)) := by decide +kernel

/-- Every live survivor label in Link177 has integral multiplicity,
    and all copies of the last vertex use one host. -/
theorem integralLive177 :
    (Link177Entries.all fun u => u.2.onSet == 0 || u.1.count % 4 == 0) = true ∧
    (Link177Hosts.filter fun u => u.2.role == last).map Prod.fst = [4] := by decide +kernel

#print axioms rejectsClients177
#print axioms linkWitness177
#print axioms linkData177
#print axioms linkSlackWitness177
#print axioms linkSlackData177
#print axioms integralLive177
end Erdos151.Cap21.Limit.LiveCell
