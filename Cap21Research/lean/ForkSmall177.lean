import ForkProfiles

/-! Small assignments with integral live labels and integral support
    totals. Other host weights are allowed to be fractional. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

def Fringe177Hosts : Profile := [
  (594,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (27,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (1,⟨stay,⟨14,7,5,14,true⟩,0,0,0⟩),
  (226,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (80,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (10,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (67,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (49,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (76,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (30,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (4,⟨pre,⟨8,13,5,8,true⟩,0,12,0⟩),
  (1,⟨pre,⟨9,12,3,9,true⟩,1,11,0⟩),
  (20,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (22,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (12,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (52,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (10,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (69,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (64,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (72,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (16,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (2,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (129,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (609,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (482,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (53,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (3,⟨idle,⟨2,19,9,2,false⟩,0,0,20⟩),
  (1,⟨idle,⟨4,17,6,4,false⟩,0,0,15⟩),
  (16,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (32,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Fringe177Entries : Entries := [
  (⟨349,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨88,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨157,0,17,17⟩,⟨0,0,0,0⟩),
  (⟨14,1,16,15⟩,⟨1,0,0,0⟩),
  (⟨13,1,16,16⟩,⟨0,0,0,0⟩),
  (⟨1,2,8,9⟩,⟨2,0,0,0⟩),
  (⟨2,3,6,6⟩,⟨0,0,0,0⟩),
  (⟨176,3,7,6⟩,⟨0,1,0,1⟩),
  (⟨32,3,7,7⟩,⟨0,1,1,0⟩),
  (⟨16,3,6,6⟩,⟨0,1,1,1⟩),
  (⟨48,4,6,6⟩,⟨0,1,1,2⟩),
  (⟨32,4,7,7⟩,⟨0,1,1,2⟩)]

theorem fringeData177 :
    supportMass Fringe177Hosts Fringe177Entries = (16,0) ∧
    (Fringe177Entries.all fun u => u.2.onSet == 0 || u.1.count % 16 == 0) = true ∧
    (Fringe177Hosts.filter fun u => u.2.role == last).map Prod.fst = [16] ∧
    (ws Fringe177Hosts fun y => if y.gone ∧ 4 ≤ y.e then 1 else 0) = 1 := by
  decide +kernel

#print axioms fringeData177

theorem fringe34 :
    forkChecks ⟨3,4⟩ ⟨true,false⟩ 16 Fringe177Hosts Fringe177Entries := by
  decide +kernel

#print axioms fringe34

theorem fringe44 :
    forkChecks ⟨4,4⟩ ⟨true,false⟩ 16 Fringe177Hosts Fringe177Entries := by
  decide +kernel

#print axioms fringe44

def BareFork177Hosts : Profile := [
  (2309,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (187,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (896,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (320,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (26,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (38,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (242,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (214,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (296,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (112,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (8,⟨pre,⟨9,12,3,9,true⟩,1,11,0⟩),
  (87,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (8,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (81,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (109,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (154,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (38,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (263,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (256,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (307,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (64,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (431,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (2415,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (2075,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (194,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (60,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (137,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def BareFork177Entries : Entries := [
  (⟨1495,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨302,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨512,0,17,17⟩,⟨0,0,0,0⟩),
  (⟨187,1,16,15⟩,⟨1,0,0,0⟩),
  (⟨704,2,7,6⟩,⟨0,1,0,1⟩),
  (⟨128,2,7,7⟩,⟨0,1,1,0⟩),
  (⟨64,2,6,6⟩,⟨0,1,1,1⟩),
  (⟨192,3,6,6⟩,⟨0,1,1,2⟩),
  (⟨128,3,7,7⟩,⟨0,1,1,2⟩)]

theorem bareForkData177 :
    supportMass BareFork177Hosts BareFork177Entries = (0,0) ∧
    (BareFork177Entries.all fun u => u.2.onSet == 0 || u.1.count % 64 == 0) = true ∧
    (BareFork177Hosts.filter fun u => u.2.role == last).map Prod.fst = [64] ∧
    (ws BareFork177Hosts fun y => if y.gone ∧ 4 ≤ y.e then 1 else 0) = 1 := by
  decide +kernel

#print axioms bareForkData177

theorem bareFork33 :
    forkChecks ⟨3,3⟩ ⟨false,false⟩ 64 BareFork177Hosts BareFork177Entries := by
  decide +kernel

#print axioms bareFork33

theorem bareFork44 :
    forkChecks ⟨4,4⟩ ⟨false,false⟩ 64 BareFork177Hosts BareFork177Entries := by
  decide +kernel

#print axioms bareFork44

theorem bareFork55 :
    forkChecks ⟨5,5⟩ ⟨false,false⟩ 64 BareFork177Hosts BareFork177Entries := by
  decide +kernel

#print axioms bareFork55

end Erdos151.Cap21.Limit.LiveCell
