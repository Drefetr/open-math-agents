import EightDiagnostics177

/-! Move three units of host mass at denominator 64. Keep every
    terminal histogram, idle host and live entry. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch)
open Role
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

def Whole177Hosts : Profile := [
  (7,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (2361,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (64,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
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
  (100,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (93,⟨pre,⟨15,6,1,15,true⟩,1,6,0⟩),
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

def Whole177Entries : Entries := [
  (⟨7,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨578,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨614,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨7,1,14,15⟩,⟨2,0,0,0⟩),
  (⟨1,1,15,16⟩,⟨1,0,0,0⟩),
  (⟨62,3,16,16⟩,⟨0,0,0,0⟩),
  (⟨192,4,8,8⟩,⟨0,1,0,0⟩),
  (⟨64,5,6,6⟩,⟨0,1,0,0⟩),
  (⟨448,6,6,7⟩,⟨0,1,0,2⟩),
  (⟨256,7,7,7⟩,⟨0,1,1,0⟩),
  (⟨256,8,5,5⟩,⟨0,1,1,2⟩),
  (⟨1161,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨64,2,17,16⟩,⟨0,0,0,0⟩),
  (⟨2,8,5,4⟩,⟨0,0,0,0⟩)]

theorem wholeSides177 : ∀ i, ∀ d : Fin 22,
    sideMass Whole177Entries i d = sideMass Swap177Entries i d := by
  decide +kernel

theorem wholeLive177 :
    (Whole177Entries.filter fun u => u.2.onSet == 1) =
      (Swap177Entries.filter fun u => u.2.onSet == 1) ∧
    (Whole177Hosts.filter fun u => decide (u.2.role = idle ∨ u.2.role = last)) =
      (FirstLive177Hosts.filter fun u => decide (u.2.role = idle ∨ u.2.role = last)) :=
  ⟨rfl,rfl⟩

theorem wholeChecks177 :
    eightChecks ⟨⟨true,false⟩,1,swapPoints⟩ 37 64 Whole177Hosts Whole177Entries := by
  decide +kernel

theorem wholeProfile177 {b : Branch} (hb : b ∈ swapPoints) :
    firstUnit 64 Whole177Hosts (First.root ⟨true,false⟩) ∧
    ∀ sharp, jointEight b ⟨true,false⟩ 1 37 177 64 Whole177Hosts Whole177Entries sharp :=
  wholeChecks177.profile hb

#print axioms wholeSides177
#print axioms wholeLive177
#print axioms wholeChecks177
#print axioms wholeProfile177
end Erdos151.Cap21.Limit.LiveCell
