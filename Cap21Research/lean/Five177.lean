import FiveProfiles

/-! Two simultaneous assignments over the archived host and label pool.
    All multiplicities are in numerator units with denominator four. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def Five177Hosts : Profile := [
  (2,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (142,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (12,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (50,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (20,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (6,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (16,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (3,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (13,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (15,⟨pre,⟨8,13,5,8,true⟩,0,9,0⟩),
  (6,⟨pre,⟨8,13,5,8,true⟩,0,13,0⟩),
  (1,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (2,⟨pre,⟨9,12,5,9,true⟩,0,7,0⟩),
  (6,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (2,⟨pre,⟨10,11,4,10,true⟩,0,8,0⟩),
  (4,⟨pre,⟨10,11,4,10,true⟩,1,7,0⟩),
  (5,⟨pre,⟨11,10,5,11,true⟩,3,10,0⟩),
  (4,⟨pre,⟨12,9,4,12,true⟩,0,8,0⟩),
  (2,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (10,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (17,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (1,⟨pre,⟨14,7,3,14,true⟩,6,7,0⟩),
  (16,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (17,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (2,⟨idle,⟨0,13,2,0,false⟩,0,0,13⟩),
  (1,⟨idle,⟨0,18,8,0,false⟩,0,0,18⟩),
  (2,⟨idle,⟨0,19,7,0,false⟩,0,0,16⟩),
  (31,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (134,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (135,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (14,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (12,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Five177Entries : Entries := [
  (⟨2,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨4,1,15,16⟩,⟨1,0,0,0⟩),
  (⟨12,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨86,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨40,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨12,2,15,16⟩,⟨0,0,0,0⟩),
  (⟨2,3,6,6⟩,⟨0,1,0,0⟩),
  (⟨38,3,6,7⟩,⟨0,1,0,1⟩),
  (⟨4,4,7,6⟩,⟨0,1,0,2⟩),
  (⟨6,5,7,8⟩,⟨0,1,1,0⟩),
  (⟨10,3,6,6⟩,⟨0,1,1,1⟩),
  (⟨16,4,6,6⟩,⟨0,1,1,2⟩)]

theorem fiveWitness177 : jointFive 177 4 Five177Hosts Five177Entries true := by decide +kernel

theorem fiveData177 :
    let L := Five177Hosts
    let U := Five177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    componentTotals L U = (144,104,84,0,0) ∧ componentBalance 14 L U = 11840 ∧
    linkBalance L U = 12 ∧ crossBalance 11 L U = 1056 ∧ crossBalance 14 L U = 1520 ∧
    report 4 L U = (80,88,0,16,256,92) ∧ clientScore L U = 166 ∧ linkScore L U = 262 ∧
    incidenceScore L U = 1544 ∧ excessScore L U = 240 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (12,48,20,6,10,16) ∧
    jointSeven L (tags U) = ⟨0,4,0,8,4⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8500:ℤ),(8484:ℤ),(20:ℤ),(132:ℤ)) := by decide +kernel

#print axioms fiveWitness177
#print axioms fiveData177

def FiveSix177Hosts : Profile := [
  (35,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (114,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (6,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (1,⟨stay,⟨14,7,5,14,true⟩,0,0,0⟩),
  (8,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (44,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (24,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (16,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (2,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (16,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (14,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (6,⟨pre,⟨8,13,5,8,true⟩,0,13,0⟩),
  (8,⟨pre,⟨9,12,4,9,true⟩,0,8,0⟩),
  (1,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (6,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (4,⟨pre,⟨11,10,5,11,true⟩,3,10,0⟩),
  (2,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (1,⟨pre,⟨13,8,1,13,true⟩,0,8,0⟩),
  (6,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (3,⟨pre,⟨14,7,1,14,true⟩,1,7,0⟩),
  (1,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (16,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (3,⟨pre,⟨14,7,3,14,true⟩,0,7,0⟩),
  (16,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (19,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (1,⟨idle,⟨0,19,7,0,false⟩,0,0,15⟩),
  (136,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (166,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,20,7,0,false⟩,0,0,15⟩),
  (4,⟨idle,⟨0,20,8,0,false⟩,0,0,16⟩),
  (1,⟨idle,⟨2,18,6,2,false⟩,0,0,19⟩),
  (9,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (3,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (10,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def FiveSix177Entries : Entries := [
  (⟨35,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨25,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨43,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨46,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨6,2,15,16⟩,⟨0,0,0,0⟩),
  (⟨1,3,8,9⟩,⟨2,0,0,0⟩),
  (⟨4,4,8,8⟩,⟨0,1,0,0⟩),
  (⟨4,5,6,6⟩,⟨0,1,0,0⟩),
  (⟨32,5,6,7⟩,⟨0,1,0,1⟩),
  (⟨4,6,7,6⟩,⟨0,1,0,2⟩),
  (⟨4,4,7,8⟩,⟨0,1,1,0⟩),
  (⟨8,5,6,6⟩,⟨0,1,1,1⟩),
  (⟨20,6,6,6⟩,⟨0,1,1,2⟩)]

theorem fiveSixWitness177 : jointFive 177 4 FiveSix177Hosts FiveSix177Entries true := by decide +kernel

theorem fiveSixData177 :
    let L := FiveSix177Hosts
    let U := FiveSix177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    componentTotals L U = (149,103,49,0,0) ∧ componentBalance 14 L U = 7118 ∧
    linkBalance L U = 16 ∧ crossBalance 11 L U = 294 ∧ crossBalance 14 L U = 548 ∧
    report 4 L U = (80,88,0,20,256,96) ∧ clientScore L U = 172 ∧ linkScore L U = 272 ∧
    incidenceScore L U = 1592 ∧ excessScore L U = 240 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (16,40,24,4,8,20) ∧
    jointSeven L (tags U) = ⟨0,2,0,4,2⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8500:ℤ),(8486:ℤ),(82:ℤ),(36:ℤ)) := by decide +kernel

theorem fiveSixIntegralLive177 :
    (FiveSix177Entries.all fun u => u.2.onSet == 0 || u.1.count % 4 == 0) = true ∧
    (FiveSix177Hosts.filter fun u => u.2.role == last).map Prod.fst = [4] := by decide +kernel

#print axioms fiveSixIntegralLive177

#print axioms fiveSixWitness177
#print axioms fiveSixData177

theorem fiveMinima177 :
    fiveTest Five177Hosts Five177Entries 520 949 ∧
    fiveTest FiveSix177Hosts FiveSix177Entries 515 564 ∧
    ∀ r, 2*429 ≤ fiveBalance r Five177Hosts Five177Entries ∧
         2*49 ≤ fiveBalance r FiveSix177Hosts FiveSix177Entries := by
  unfold fiveTest
  decide +kernel

#print axioms fiveMinima177

/-- Arithmetic sensitivity to changing just the crossing coefficient.
    This defines a test on rows, with no graph assertion for k > 5. -/
def trialSurplus (k : ℤ) (r : Erdos151.PriceCheck.Paired.Live.Initial.Threshold)
    (L : Profile) (U : Entries) : ℤ :=
  let F := tally L U Erdos151.PriceCheck.Paired.Live.Components.lost
  let B := tally L U Erdos151.PriceCheck.Paired.Live.Components.boundary
  let O := ws L fun y => if y.gone then max 0 (8+y.e-r.val) else 0
  2*((r.val:ℤ)*B+k*(O-F)) + ((r.val:ℤ)+k)*(jointSeven L (tags U)).slack2

theorem fiveSensitivity177 :
    (∀ r, 2*33 ≤ trialSurplus 9 r Five177Hosts Five177Entries) ∧
    trialSurplus 9 11 Five177Hosts Five177Entries = 2*33 ∧
    trialSurplus 10 11 Five177Hosts Five177Entries = -(2*66) ∧
    trialSurplus 6 11 FiveSix177Hosts FiveSix177Entries = -(2*49) ∧
    (∀ r, 0 ≤ trialSurplus 0 r Five177Hosts Five177Entries) := by decide +kernel

theorem throughNine177 (k : ℤ) (lo : 0 ≤ k) (hi : k ≤ 9)
    (r : Erdos151.PriceCheck.Paired.Live.Initial.Threshold) :
    0 ≤ trialSurplus k r Five177Hosts Five177Entries := by
  have top := fiveSensitivity177.1 r
  have bot := fiveSensitivity177.2.2.2.2 r
  have upper := mul_le_mul_of_nonneg_left top lo
  have lower := mul_le_mul_of_nonneg_left bot (sub_nonneg.mpr hi)
  unfold trialSurplus at upper lower ⊢
  linarith only [upper,lower,lo]

#print axioms fiveSensitivity177
#print axioms throughNine177
end Erdos151.Cap21.Limit.LiveCell
