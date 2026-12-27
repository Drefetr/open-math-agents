import LiveProfiles
import Seven177

/-! At (94,35,−20) the old profile fails for every assignment of live labels.
    The replacement uses new hosts. Each entry pairs the original tag
    with (bare loss, live indicator, final marked link, live excess). -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role Erdos151.Adaptive.Trial

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem pinnedCounts :
    project Seven177Hosts Seven177Tags = ⟨69,64,12,7,7,0,0⟩ ∧
    (project Seven177Hosts Seven177Tags).bounds 4 = (69,64,44) := by decide +kernel

/-- Even preserving just the seven projected sums rules out relabelling. -/
theorem pinnedFails {L : Profile} {U : Entries}
    (eq : project L (tags U) = project Seven177Hosts Seven177Tags) :
    ¬ certificates 177 4 L U := by
  intro h
  have small := (necessary h).2.2
  rw [eq,pinnedCounts.2] at small
  exact (by decide : ¬ (19:ℤ)*4 ≤ 44) small

def Live177Hosts : Profile := [
  (71,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (83,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (1,⟨stay,⟨13,8,7,13,true⟩,0,0,0⟩),
  (1,⟨stay,⟨14,7,5,14,true⟩,0,0,0⟩),
  (58,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (7,⟨stay,⟨18,3,2,16,true⟩,0,0,0⟩),
  (1,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (10,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (15,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (6,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (18,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (1,⟨pre,⟨8,13,5,8,true⟩,0,8,0⟩),
  (2,⟨pre,⟨8,13,5,8,true⟩,0,10,0⟩),
  (3,⟨pre,⟨8,13,6,8,true⟩,0,12,0⟩),
  (6,⟨pre,⟨8,13,7,8,true⟩,0,13,0⟩),
  (2,⟨pre,⟨9,12,3,9,true⟩,1,10,0⟩),
  (1,⟨pre,⟨9,12,3,9,true⟩,1,12,0⟩),
  (4,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (6,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (6,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (3,⟨pre,⟨12,9,4,12,true⟩,0,8,0⟩),
  (3,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (12,⟨pre,⟨12,9,6,12,true⟩,0,6,0⟩),
  (8,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (3,⟨pre,⟨14,7,2,14,true⟩,0,6,0⟩),
  (3,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (2,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (2,⟨pre,⟨14,7,3,14,true⟩,1,4,0⟩),
  (1,⟨pre,⟨14,7,3,14,true⟩,6,7,0⟩),
  (1,⟨pre,⟨14,7,4,14,true⟩,0,6,0⟩),
  (15,⟨pre,⟨17,0,0,17,true⟩,2,0,0⟩),
  (17,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (1,⟨last,⟨17,0,0,17,true⟩,0,0,0⟩),
  (3,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (1,⟨idle,⟨0,14,5,0,false⟩,0,0,14⟩),
  (1,⟨idle,⟨0,16,6,0,false⟩,0,0,15⟩),
  (1,⟨idle,⟨0,18,7,0,false⟩,0,0,16⟩),
  (1,⟨idle,⟨0,18,9,0,false⟩,0,0,15⟩),
  (23,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (47,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (235,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (8,⟨idle,⟨0,20,6,0,false⟩,0,0,16⟩),
  (1,⟨idle,⟨2,19,9,2,false⟩,0,0,16⟩),
  (8,⟨idle,⟨11,7,0,11,false⟩,0,0,12⟩),
  (6,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩)]

def Live177Entries : Entries := [
  (⟨1,0,16,15⟩,⟨0,0,0,0⟩),
  (⟨6,0,16,15⟩,⟨1,0,0,0⟩),
  (⟨64,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨33,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨50,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,2,12,11⟩,⟨0,0,0,0⟩),
  (⟨1,3,11,10⟩,⟨0,0,0,0⟩),
  (⟨44,4,6,7⟩,⟨0,1,0,1⟩),
  (⟨7,5,7,8⟩,⟨0,1,1,0⟩),
  (⟨1,6,8,7⟩,⟨0,1,1,0⟩),
  (⟨14,4,5,6⟩,⟨0,1,1,0⟩),
  (⟨10,7,6,6⟩,⟨0,1,1,2⟩)]

theorem witness177 : jointLive 177 4 Live177Hosts Live177Entries := by decide +kernel

theorem data177 :
    let L := Live177Hosts
    let U := Live177Entries
    let side := terminalSide L (tags U)
    jointSeven L (tags U) = ⟨4,6,0,14,7⟩ ∧
    (tally L U (fun _ _ l => l.loss),tally L U (fun x d l => PriceCheck.Paired.Live.gap x d l.loss),
      tally L U (fun _ _ l => l.onSet),tally L U (fun _ _ l => l.link),
      tally L U (fun _ _ l => l.extra),lastExtra L) = (6,2,76,32,64,0) ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8510:ℤ),(8484:ℤ),(0:ℤ),(4:ℤ)) := by decide +kernel

#print axioms pinnedCounts
#print axioms pinnedFails
#print axioms witness177
#print axioms data177
end Erdos151.Cap21.Limit.LiveCell
