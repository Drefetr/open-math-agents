import Intrinsic177
import ClientPrices

/-! Client scores are numerator sums. At denominator four the threshold is
    164. The first profile meets all three intrinsic bounds at equality,
    and the second strictly exceeds all three. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role Erdos151.PriceCheck.Paired.Live.Client

def clientScore (L : Profile) (U : Entries) : ℤ :=
  tally L U (fun _ _ u => weight u) +
    ws L (fun y => if y.role = last then lastWeight y.e else 0)

def jointClients (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  jointSharp n D L U ∧ 41*D ≤ clientScore L U

instance (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) : Decidable (jointClients n D L U) := by
  unfold jointClients
  infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rejectsSharp177 :
    clientScore Sharp177Hosts Sharp177Entries = 156 ∧
    clientScore Sharp177Hosts Sharp177Entries < 41*4 ∧
    ¬ jointClients 177 4 Sharp177Hosts Sharp177Entries := by
  have score : clientScore Sharp177Hosts Sharp177Entries = 156 := by decide +kernel
  have lt : clientScore Sharp177Hosts Sharp177Entries < 41*4 := by omega
  exact ⟨score,lt,fun h => (not_le_of_gt lt) h.2⟩

def Client177Hosts : Profile := [
  (154,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨12,9,6,12,true⟩,0,0,0⟩),
  (2,⟨stay,⟨17,4,1,16,true⟩,0,0,0⟩),
  (5,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (52,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (1,⟨stay,⟨18,3,2,16,true⟩,0,0,0⟩),
  (16,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (3,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (13,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (7,⟨pre,⟨8,13,3,8,true⟩,0,13,0⟩),
  (18,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (10,⟨pre,⟨8,13,4,8,true⟩,0,11,0⟩),
  (5,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (10,⟨pre,⟨9,12,5,9,true⟩,0,8,0⟩),
  (6,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (5,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (1,⟨pre,⟨12,9,3,12,true⟩,0,7,0⟩),
  (4,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (2,⟨pre,⟨13,8,3,13,true⟩,0,8,0⟩),
  (2,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (3,⟨pre,⟨14,7,2,14,true⟩,1,6,0⟩),
  (16,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (1,⟨pre,⟨14,7,3,14,true⟩,6,7,0⟩),
  (15,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (19,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (2,⟨last,⟨17,0,0,17,true⟩,0,0,0⟩),
  (2,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,14,3,0,false⟩,0,0,13⟩),
  (8,⟨idle,⟨0,14,4,0,false⟩,0,0,14⟩),
  (2,⟨idle,⟨0,15,5,0,false⟩,0,0,15⟩),
  (1,⟨idle,⟨0,16,5,0,false⟩,0,0,16⟩),
  (3,⟨idle,⟨0,17,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,18,6,0,false⟩,0,0,17⟩),
  (5,⟨idle,⟨0,19,7,0,false⟩,0,0,19⟩),
  (127,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (125,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (14,⟨idle,⟨0,20,8,0,false⟩,0,0,18⟩),
  (1,⟨idle,⟨2,12,2,2,false⟩,0,0,13⟩),
  (25,⟨idle,⟨2,19,6,2,false⟩,0,0,16⟩),
  (1,⟨idle,⟨2,19,11,2,false⟩,0,0,16⟩),
  (9,⟨idle,⟨2,19,11,2,false⟩,0,0,17⟩),
  (1,⟨idle,⟨3,17,7,3,false⟩,0,0,15⟩),
  (5,⟨idle,⟨11,7,0,11,false⟩,0,0,12⟩),
  (3,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩)]

def Client177Entries : Entries := [
  (⟨107,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨47,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,2,13,12⟩,⟨0,0,0,0⟩),
  (⟨2,3,8,8⟩,⟨1,1,0,0⟩),
  (⟨2,4,9,8⟩,⟨0,1,0,0⟩),
  (⟨4,5,6,6⟩,⟨0,1,0,0⟩),
  (⟨36,5,7,6⟩,⟨0,1,0,1⟩),
  (⟨1,6,8,7⟩,⟨0,1,1,0⟩),
  (⟨3,4,8,7⟩,⟨0,1,1,0⟩),
  (⟨12,5,6,6⟩,⟨0,1,1,1⟩),
  (⟨16,7,6,6⟩,⟨0,1,1,2⟩)]

theorem clientWitness177 : jointClients 177 4 Client177Hosts Client177Entries := by decide +kernel

theorem clientData177 :
    let L := Client177Hosts
    let U := Client177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    report 4 L U = (80,80,0,16,240,92) ∧ clientScore L U = 164 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (16,48,16,4,12,16) ∧
    jointSeven L (tags U) = ⟨0,2,0,0,0⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8484:ℤ),(8500:ℤ),(114:ℤ),(0:ℤ)) := by decide +kernel

def Slack177Hosts : Profile := [
  (25,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (120,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (2,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (9,⟨stay,⟨8,13,4,8,true⟩,0,0,0⟩),
  (11,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (48,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (1,⟨stay,⟨20,0,0,18,true⟩,0,0,0⟩),
  (16,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (4,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (12,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (7,⟨pre,⟨8,13,3,8,true⟩,0,13,0⟩),
  (14,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (4,⟨pre,⟨8,13,5,8,true⟩,0,11,0⟩),
  (10,⟨pre,⟨8,13,5,8,true⟩,0,12,0⟩),
  (1,⟨pre,⟨9,12,2,9,true⟩,1,10,0⟩),
  (8,⟨pre,⟨9,12,4,9,true⟩,0,8,0⟩),
  (6,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (3,⟨pre,⟨11,10,3,11,true⟩,0,9,0⟩),
  (1,⟨pre,⟨11,10,4,11,true⟩,0,6,0⟩),
  (4,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (5,⟨pre,⟨11,10,5,11,true⟩,3,10,0⟩),
  (4,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (4,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (2,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (15,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (16,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (19,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (2,⟨last,⟨17,0,0,17,true⟩,0,0,0⟩),
  (2,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,15,5,0,false⟩,0,0,15⟩),
  (7,⟨idle,⟨0,18,7,0,false⟩,0,0,12⟩),
  (1,⟨idle,⟨0,18,8,0,false⟩,0,0,15⟩),
  (1,⟨idle,⟨0,18,9,0,false⟩,0,0,15⟩),
  (85,⟨idle,⟨0,19,7,0,false⟩,0,0,16⟩),
  (208,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨2,18,7,2,false⟩,0,0,17⟩),
  (1,⟨idle,⟨2,19,9,2,false⟩,0,0,20⟩),
  (16,⟨idle,⟨2,19,10,2,false⟩,0,0,16⟩),
  (3,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (8,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Slack177Entries : Entries := [
  (⟨25,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,1,14,15⟩,⟨2,0,0,0⟩),
  (⟨119,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨1,2,13,14⟩,⟨3,0,0,0⟩),
  (⟨1,2,15,15⟩,⟨1,0,0,0⟩),
  (⟨9,3,17,16⟩,⟨0,0,0,0⟩),
  (⟨8,4,8,8⟩,⟨0,1,0,0⟩),
  (⟨36,5,7,6⟩,⟨0,1,0,1⟩),
  (⟨3,4,8,7⟩,⟨0,1,1,0⟩),
  (⟨1,5,5,6⟩,⟨0,1,1,0⟩),
  (⟨11,5,6,6⟩,⟨0,1,1,1⟩),
  (⟨1,6,6,5⟩,⟨0,1,1,2⟩),
  (⟨16,7,6,6⟩,⟨0,1,1,2⟩)]

theorem slackWitness177 : jointClients 177 4 Slack177Hosts Slack177Entries := by decide +kernel

theorem slackData177 :
    let L := Slack177Hosts
    let U := Slack177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    report 4 L U = (80,81,0,17,242,93) ∧ clientScore L U = 165 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (16,47,17,4,11,17) ∧
    jointSeven L (tags U) = ⟨2,6,0,13,7⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8484:ℤ),(8532:ℤ),(26:ℤ),(3608:ℤ)) := by decide +kernel

#print axioms rejectsSharp177
#print axioms clientWitness177
#print axioms clientData177
#print axioms slackWitness177
#print axioms slackData177
end Erdos151.Cap21.Limit.LiveCell
