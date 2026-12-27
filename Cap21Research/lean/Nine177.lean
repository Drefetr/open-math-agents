import NineProfiles

/-! Reweighted hosts and degree pairs at order 177. The denominator
    in each theorem applies to all entries including deletions. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

def Nine177Hosts : Profile := [
  (2,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (195,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (37,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (68,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (32,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (8,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (6,⟨stay,⟨19,2,2,17,true⟩,0,0,0⟩),
  (24,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (4,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (1,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (12,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (27,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (7,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (10,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (3,⟨pre,⟨9,12,4,9,true⟩,0,8,0⟩),
  (10,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (7,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (2,⟨pre,⟨12,9,4,12,true⟩,0,7,0⟩),
  (6,⟨pre,⟨12,9,4,12,true⟩,0,8,0⟩),
  (1,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (15,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (24,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (3,⟨pre,⟨14,7,3,14,true⟩,0,7,0⟩),
  (24,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (28,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (6,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (28,⟨idle,⟨0,19,7,0,false⟩,0,0,16⟩),
  (1,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (204,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (228,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (16,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (6,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (13,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Nine177Entries : Entries := [
  (⟨1,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨1,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨92,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨47,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨56,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨1,2,15,14⟩,⟨1,0,0,0⟩),
  (⟨36,2,15,16⟩,⟨0,0,0,0⟩),
  (⟨60,3,7,6⟩,⟨0,1,0,1⟩),
  (⟨1,3,8,7⟩,⟨0,1,0,1⟩),
  (⟨3,4,6,7⟩,⟨0,1,0,2⟩),
  (⟨2,4,8,7⟩,⟨0,1,0,2⟩),
  (⟨8,5,7,8⟩,⟨0,1,1,0⟩),
  (⟨6,6,7,6⟩,⟨0,1,1,0⟩),
  (⟨7,3,6,6⟩,⟨0,1,1,1⟩),
  (⟨27,4,7,7⟩,⟨0,1,1,2⟩)]

theorem nineWitness177 : jointNine 177 6 Nine177Hosts Nine177Entries true := by decide +kernel

theorem nineData177 :
    let L := Nine177Hosts
    let U := Nine177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    nineTotals L U = (215,60,37,3,0,0) ∧ nineBalance (false,6) L U = 14 ∧
    nineBalance (true,6) L U = 14 ∧
    tally L U (fun x d u => if u.onSet = 0 then
      Erdos151.PriceCheck.Paired.Live.Nine.boundary (false,6) x d u else 0) = 0 ∧
    componentTotals L U = (197,141,319,0,0) ∧ componentBalance 14 L U = 44818 ∧
    linkBalance L U = 232 ∧ crossBalance 11 L U = 5914 ∧ crossBalance 14 L U = 7804 ∧
    report 6 L U = (120,132,0,27,384,141) ∧ clientScore L U = 246 ∧ linkScore L U = 392 ∧
    incidenceScore L U = 2340 ∧ excessScore L U = 360 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (20,68,32,14,7,27) ∧
    jointSeven L (tags U) = ⟨0,1,0,2,1⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((12714:ℤ),(12736:ℤ),(64:ℤ),(4:ℤ)) := by decide +kernel

#print axioms nineWitness177
#print axioms nineData177

def NineSix177Hosts : Profile := [
  (40,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (144,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (50,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (18,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (60,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (36,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (1,⟨pre,⟨8,13,2,8,true⟩,0,12,0⟩),
  (23,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (19,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (25,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (6,⟨pre,⟨8,13,4,8,true⟩,0,10,0⟩),
  (8,⟨pre,⟨8,13,5,8,true⟩,0,8,0⟩),
  (8,⟨pre,⟨8,13,5,8,true⟩,0,13,0⟩),
  (13,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨11,10,2,11,true⟩,3,10,0⟩),
  (6,⟨pre,⟨11,10,5,11,true⟩,3,10,0⟩),
  (1,⟨pre,⟨12,9,4,12,true⟩,0,8,0⟩),
  (1,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (3,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (13,⟨pre,⟨14,7,2,14,true⟩,1,6,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (25,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (4,⟨pre,⟨14,7,3,14,true⟩,0,7,0⟩),
  (24,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (28,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (6,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (1,⟨idle,⟨0,18,9,0,false⟩,0,0,18⟩),
  (15,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (231,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (213,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (4,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (10,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (3,⟨idle,⟨2,19,9,2,false⟩,0,0,20⟩),
  (2,⟨idle,⟨11,7,0,11,false⟩,0,0,12⟩),
  (6,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (12,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def NineSix177Entries : Entries := [
  (⟨40,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨9,1,15,16⟩,⟨1,0,0,0⟩),
  (⟨117,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨18,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨1,2,15,14⟩,⟨1,0,0,0⟩),
  (⟨49,2,15,16⟩,⟨0,0,0,0⟩),
  (⟨12,3,8,8⟩,⟨0,1,0,0⟩),
  (⟨30,4,6,7⟩,⟨0,1,0,1⟩),
  (⟨18,4,7,6⟩,⟨0,1,0,1⟩),
  (⟨6,5,8,7⟩,⟨0,1,0,2⟩),
  (⟨6,3,7,8⟩,⟨0,1,1,0⟩),
  (⟨12,4,6,6⟩,⟨0,1,1,1⟩),
  (⟨30,5,7,7⟩,⟨0,1,1,2⟩)]

theorem nineSixWitness177 : jointNine 177 6 NineSix177Hosts NineSix177Entries true := by decide +kernel

theorem nineSixData177 :
    let L := NineSix177Hosts
    let U := NineSix177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    nineTotals L U = (266,72,50,4,0,0) ∧ nineBalance (false,6) L U = 64 ∧
    nineBalance (true,6) L U = 64 ∧
    tally L U (fun x d u => if u.onSet = 0 then
      Erdos151.PriceCheck.Paired.Live.Nine.boundary (false,6) x d u else 0) = 0 ∧
    componentTotals L U = (184,166,422,0,0) ∧ componentBalance 14 L U = 57924 ∧
    linkBalance L U = 32 ∧ crossBalance 11 L U = 7988 ∧ crossBalance 14 L U = 10488 ∧
    report 6 L U = (120,132,0,30,384,144) ∧ clientScore L U = 258 ∧ linkScore L U = 408 ∧
    incidenceScore L U = 2388 ∧ excessScore L U = 360 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (24,60,36,6,12,30) ∧
    jointSeven L (tags U) = ⟨0,10,0,20,10⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((12724:ℤ),(12716:ℤ),(0:ℤ),(2:ℤ)) := by decide +kernel

theorem nineSixIntegralLive177 :
    (NineSix177Entries.all fun u => u.2.onSet == 0 || u.1.count % 6 == 0) = true ∧
    (NineSix177Hosts.filter fun u => u.2.role == last).map Prod.fst = [6] := by decide +kernel

#print axioms nineSixIntegralLive177

#print axioms nineSixWitness177
#print axioms nineSixData177

def NineFifths177Hosts : Profile := [
  (176,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (6,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (13,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (5,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (60,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (30,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (20,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (3,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (17,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (7,⟨pre,⟨8,13,3,8,true⟩,0,13,0⟩),
  (24,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (1,⟨pre,⟨8,13,5,8,true⟩,0,13,0⟩),
  (8,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (6,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (1,⟨pre,⟨12,9,4,12,true⟩,0,8,0⟩),
  (9,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (10,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (20,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (4,⟨pre,⟨14,7,3,14,true⟩,0,7,0⟩),
  (20,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (24,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (5,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,19,7,0,false⟩,0,0,15⟩),
  (26,⟨idle,⟨0,19,7,0,false⟩,0,0,16⟩),
  (1,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (168,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (188,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (15,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (1,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩),
  (5,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (10,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def NineFifths177Entries : Entries := [
  (⟨6,0,15,16⟩,⟨1,0,0,0⟩),
  (⟨91,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨34,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨45,0,17,17⟩,⟨0,0,0,0⟩),
  (⟨6,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨13,2,15,16⟩,⟨0,0,0,0⟩),
  (⟨5,3,8,8⟩,⟨0,1,0,0⟩),
  (⟨5,4,6,6⟩,⟨0,1,0,0⟩),
  (⟨40,4,7,6⟩,⟨0,1,0,1⟩),
  (⟨5,5,7,6⟩,⟨0,1,0,2⟩),
  (⟨5,4,8,7⟩,⟨0,1,1,0⟩),
  (⟨10,4,8,8⟩,⟨0,1,1,1⟩),
  (⟨25,5,6,6⟩,⟨0,1,1,2⟩)]

theorem nineFifthsWitness177 : jointNine 177 5 NineFifths177Hosts NineFifths177Entries true := by decide +kernel

theorem nineFifthsData177 :
    let L := NineFifths177Hosts
    let U := NineFifths177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    nineTotals L U = (163,60,13,3,0,0) ∧ nineBalance (false,6) L U = 6 ∧
    nineBalance (true,6) L U = 6 ∧
    tally L U (fun x d u => if u.onSet = 0 then
      Erdos151.PriceCheck.Paired.Live.Nine.boundary (false,6) x d u else 0) = 0 ∧
    componentTotals L U = (182,137,151,0,0) ∧ componentBalance 14 L U = 21030 ∧
    linkBalance L U = 10 ∧ crossBalance 11 L U = 2250 ∧ crossBalance 14 L U = 3132 ∧
    report 5 L U = (100,110,0,25,320,120) ∧ clientScore L U = 215 ∧ linkScore L U = 340 ∧
    incidenceScore L U = 1990 ∧ excessScore L U = 300 ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (20,50,30,5,10,25) ∧
    jointSeven L (tags U) = ⟨0,6,0,12,6⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((10598:ℤ),(10618:ℤ),(124:ℤ),(198:ℤ)) := by decide +kernel

theorem nineFifthsIntegralLive177 :
    (NineFifths177Entries.all fun u => u.2.onSet == 0 || u.1.count % 5 == 0) = true ∧
    (NineFifths177Hosts.filter fun u => u.2.role == last).map Prod.fst = [5] := by decide +kernel

#print axioms nineFifthsIntegralLive177

#print axioms nineFifthsWitness177
#print axioms nineFifthsData177

/-- All 19 thresholds and both choices of survivors, in numerator units.
    The balance functions use twice the surplus. -/
theorem nineMinima177 : ∀ b, ∀ t : Fin 19,
    2*7 ≤ nineBalance (b,t) Nine177Hosts Nine177Entries ∧
    2*32 ≤ nineBalance (b,t) NineSix177Hosts NineSix177Entries ∧
    2*3 ≤ nineBalance (b,t) NineFifths177Hosts NineFifths177Entries := by decide +kernel

#print axioms nineMinima177
end Erdos151.Cap21.Limit.LiveCell
