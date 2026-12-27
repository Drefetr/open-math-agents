import FirstProfiles

/-! Small replacements with exactly one full first type and one last
    deletion. Other host weights and live labels may be fractional. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
open Erdos151.PriceCheck.Paired.Live.First (root)
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

def FirstFringe177Hosts : Profile := [
  (299,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (13,⟨stay,⟨9,12,2,9,true⟩,0,0,0⟩),
  (46,⟨stay,⟨18,3,2,18,true⟩,0,0,0⟩),
  (78,⟨stay,⟨21,0,0,20,true⟩,0,0,0⟩),
  (2,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (12,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (14,⟨stay,⟨18,3,0,18,true⟩,0,0,0⟩),
  (9,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (28,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (20,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (4,⟨pre,⟨8,13,4,8,true⟩,0,11,0⟩),
  (4,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (28,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (2,⟨pre,⟨9,12,3,9,true⟩,1,11,0⟩),
  (22,⟨pre,⟨9,12,3,9,true⟩,1,12,0⟩),
  (13,⟨pre,⟨10,11,3,10,true⟩,0,9,0⟩),
  (4,⟨pre,⟨10,11,3,10,true⟩,1,8,0⟩),
  (2,⟨pre,⟨10,11,3,10,true⟩,2,11,0⟩),
  (4,⟨pre,⟨11,10,3,11,true⟩,3,10,0⟩),
  (11,⟨pre,⟨12,9,3,12,true⟩,4,9,0⟩),
  (2,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (24,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (11,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (20,⟨pre,⟨15,6,2,15,true⟩,0,6,0⟩),
  (8,⟨pre,⟨17,4,1,17,true⟩,1,4,0⟩),
  (4,⟨pre,⟨18,3,0,18,true⟩,2,3,0⟩),
  (8,⟨pre,⟨18,3,0,18,true⟩,10,3,0⟩),
  (3,⟨pre,⟨18,3,1,18,true⟩,1,3,0⟩),
  (7,⟨pre,⟨19,1,0,19,true⟩,2,1,0⟩),
  (19,⟨pre,⟨20,0,0,20,true⟩,2,0,0⟩),
  (23,⟨pre,⟨20,0,0,20,true⟩,3,0,0⟩),
  (8,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (10,⟨idle,⟨0,14,4,0,false⟩,0,0,14⟩),
  (7,⟨idle,⟨0,17,8,0,false⟩,0,0,17⟩),
  (4,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (61,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (267,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (289,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (17,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (7,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩)]

def FirstFringe177Entries : Entries := [
  (⟨116,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨94,0,17,17⟩,⟨0,0,0,0⟩),
  (⟨3,1,15,16⟩,⟨0,0,0,0⟩),
  (⟨32,2,7,7⟩,⟨0,1,0,0⟩),
  (⟨56,3,6,6⟩,⟨0,1,0,2⟩),
  (⟨14,2,7,7⟩,⟨0,1,1,0⟩),
  (⟨2,4,7,7⟩,⟨0,1,1,0⟩),
  (⟨12,5,6,6⟩,⟨0,1,1,2⟩),
  (⟨3,3,5,5⟩,⟨0,1,1,2⟩),
  (⟨19,3,7,7⟩,⟨0,1,1,2⟩),
  (⟨89,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨8,1,16,15⟩,⟨0,0,0,0⟩),
  (⟨2,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨14,6,7,6⟩,⟨0,1,1,0⟩)]

theorem firstFringe177 :
    firstChecks ⟨3,4⟩ ⟨true,false⟩ 8 FirstFringe177Hosts FirstFringe177Entries ∧
    firstMass FirstFringe177Hosts (root ⟨true,false⟩) = 8 ∧
    supportMass FirstFringe177Hosts FirstFringe177Entries = (11,0) ∧
    (FirstFringe177Hosts.filter fun u => u.2.role == last).map Prod.fst = [8] := by
  decide +kernel

#print axioms firstFringe177

def FirstBare177Hosts : Profile := [
  (622,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (75,⟨stay,⟨18,3,1,18,true⟩,0,0,0⟩),
  (1,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (176,⟨stay,⟨21,0,0,20,true⟩,0,0,0⟩),
  (52,⟨stay,⟨18,3,2,18,true⟩,0,0,0⟩),
  (2,⟨stay,⟨18,3,0,18,true⟩,0,0,0⟩),
  (22,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (8,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (45,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (3,⟨pre,⟨8,13,3,8,true⟩,0,13,0⟩),
  (48,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (8,⟨pre,⟨9,12,3,9,true⟩,1,11,0⟩),
  (33,⟨pre,⟨9,12,4,9,true⟩,0,8,0⟩),
  (30,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (44,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (51,⟨pre,⟨10,11,3,10,true⟩,0,9,0⟩),
  (7,⟨pre,⟨10,11,3,10,true⟩,2,11,0⟩),
  (3,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (30,⟨pre,⟨12,9,3,12,true⟩,4,9,0⟩),
  (25,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (25,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (8,⟨pre,⟨15,6,2,15,true⟩,0,6,0⟩),
  (9,⟨pre,⟨16,4,1,16,true⟩,1,4,0⟩),
  (1,⟨pre,⟨16,5,1,16,true⟩,0,5,0⟩),
  (12,⟨pre,⟨16,5,3,16,true⟩,0,5,0⟩),
  (37,⟨pre,⟨18,3,0,18,true⟩,2,3,0⟩),
  (16,⟨pre,⟨18,3,0,18,true⟩,10,3,0⟩),
  (10,⟨pre,⟨18,3,1,18,true⟩,1,2,0⟩),
  (9,⟨pre,⟨19,1,0,19,true⟩,2,1,0⟩),
  (30,⟨pre,⟨20,0,0,20,true⟩,2,0,0⟩),
  (45,⟨pre,⟨20,0,0,20,true⟩,3,0,0⟩),
  (16,⟨last,⟨20,0,0,20,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,13,2,0,false⟩,0,0,13⟩),
  (1,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (25,⟨idle,⟨0,14,4,0,false⟩,0,0,14⟩),
  (2,⟨idle,⟨0,17,8,0,false⟩,0,0,17⟩),
  (2,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (2,⟨idle,⟨0,19,7,0,false⟩,0,0,19⟩),
  (1,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (735,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (515,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (34,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (2,⟨idle,⟨10,5,0,10,false⟩,0,0,10⟩),
  (3,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩),
  (4,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (1,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def FirstBare177Entries : Entries := [
  (⟨223,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨178,0,17,17⟩,⟨0,0,0,0⟩),
  (⟨20,1,7,7⟩,⟨0,1,0,0⟩),
  (⟨44,1,8,8⟩,⟨0,1,0,0⟩),
  (⟨1,2,6,6⟩,⟨0,1,0,0⟩),
  (⟨113,3,6,6⟩,⟨0,1,0,2⟩),
  (⟨11,1,7,7⟩,⟨0,1,1,0⟩),
  (⟨52,4,7,7⟩,⟨0,1,1,0⟩),
  (⟨63,3,5,5⟩,⟨0,1,1,2⟩),
  (⟨221,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨2,5,7,6⟩,⟨0,1,1,0⟩)]

theorem firstBare177 :
    firstChecks ⟨3,3⟩ ⟨false,false⟩ 16 FirstBare177Hosts FirstBare177Entries ∧
    firstMass FirstBare177Hosts (root ⟨false,false⟩) = 16 ∧
    supportMass FirstBare177Hosts FirstBare177Entries = (0,0) ∧
    (FirstBare177Hosts.filter fun u => u.2.role == last).map Prod.fst = [16] := by
  decide +kernel

#print axioms firstBare177

def FirstLive177Hosts : Profile := [
  (7,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (2358,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (67,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (62,⟨stay,⟨9,12,2,9,true⟩,0,0,0⟩),
  (192,⟨stay,⟨18,3,1,18,true⟩,0,0,0⟩),
  (64,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (448,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (256,⟨stay,⟨18,3,2,18,true⟩,0,0,0⟩),
  (258,⟨stay,⟨21,0,0,20,true⟩,0,0,0⟩),
  (52,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (119,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (176,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (155,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (41,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (200,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (38,⟨pre,⟨9,12,3,9,true⟩,1,10,0⟩),
  (205,⟨pre,⟨9,12,3,9,true⟩,1,12,0⟩),
  (2,⟨pre,⟨10,11,4,10,true⟩,0,8,0⟩),
  (66,⟨pre,⟨10,11,4,10,true⟩,1,7,0⟩),
  (11,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (84,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (22,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (84,⟨pre,⟨12,9,3,12,true⟩,4,9,0⟩),
  (61,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (99,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (94,⟨pre,⟨15,6,1,15,true⟩,1,6,0⟩),
  (180,⟨pre,⟨15,6,2,15,true⟩,0,6,0⟩),
  (32,⟨pre,⟨16,5,2,16,true⟩,0,5,0⟩),
  (40,⟨pre,⟨17,4,1,17,true⟩,1,4,0⟩),
  (35,⟨pre,⟨17,4,2,17,true⟩,0,4,0⟩),
  (1,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (64,⟨pre,⟨18,3,0,18,true⟩,10,3,0⟩),
  (25,⟨pre,⟨18,3,2,18,true⟩,1,2,0⟩),
  (149,⟨pre,⟨20,0,0,20,true⟩,2,0,0⟩),
  (205,⟨pre,⟨20,0,0,20,true⟩,3,0,0⟩),
  (64,⟨last,⟨20,0,0,20,true⟩,0,0,0⟩),
  (23,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (90,⟨idle,⟨0,19,7,0,false⟩,0,0,19⟩),
  (2140,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (562,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (2142,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (239,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (70,⟨idle,⟨10,5,0,10,false⟩,0,0,10⟩),
  (46,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩)]

def FirstLive177Entries : Entries := [
  (⟨7,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨577,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨614,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨7,1,14,15⟩,⟨2,0,0,0⟩),
  (⟨1,2,15,16⟩,⟨0,0,0,0⟩),
  (⟨1,2,16,17⟩,⟨0,0,0,0⟩),
  (⟨62,3,16,16⟩,⟨0,0,0,0⟩),
  (⟨192,4,8,8⟩,⟨0,1,0,0⟩),
  (⟨64,5,6,6⟩,⟨0,1,0,0⟩),
  (⟨448,6,6,7⟩,⟨0,1,0,2⟩),
  (⟨256,7,7,7⟩,⟨0,1,1,0⟩),
  (⟨256,8,5,5⟩,⟨0,1,1,2⟩),
  (⟨1160,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨65,2,17,16⟩,⟨0,0,0,0⟩),
  (⟨2,8,5,4⟩,⟨0,0,0,0⟩)]

theorem firstLive177 :
    firstChecks ⟨3,4⟩ ⟨true,false⟩ 64 FirstLive177Hosts FirstLive177Entries ∧
    firstMass FirstLive177Hosts (root ⟨true,false⟩) = 64 ∧
    supportMass FirstLive177Hosts FirstLive177Entries = (65,0) ∧
    (FirstLive177Hosts.filter fun u => u.2.role == last).map Prod.fst = [64] := by
  decide +kernel

#print axioms firstLive177

theorem firstLiveLabels177 :
    (FirstLive177Entries.all fun u => u.2.onSet == 0 || u.1.count % 64 == 0) = true ∧
    tally FirstLive177Hosts FirstLive177Entries (fun _ _ u => u.onSet) = 19*64 ∧
    tally FirstLive177Hosts FirstLive177Entries (fun _ _ u => u.extra) = 22*64 := by
  decide +kernel

#print axioms firstLiveLabels177

/-- Two half-copies at a tied score only combine for the identical host. -/
theorem firstTie177 :
    let x : Sample := ⟨pre,⟨18,3,0,18,true⟩,10,3,0⟩
    let y : Sample := ⟨pre,⟨18,3,1,18,true⟩,10,3,0⟩
    firstTest 2 [(1,x),(1,y)] = false ∧ firstTest 2 [(1,x),(1,x)] = true := by
  decide +kernel

#print axioms firstTie177
end Erdos151.Cap21.Limit.LiveCell
