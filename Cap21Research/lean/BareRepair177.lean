import BareProfiles
import EightRepair177

/-! Whole177 has a fractional crossing entirely determined by its
    deletion rows. Dry177 keeps all ordered degree-pair frequencies
    and live entries, changing some of the hosts and loss labels. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch)
open Fork (Support)
open Role
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

theorem wholeCrossing177 :
    bareMass Whole177Hosts Whole177Entries = 15 ∧
      tally Whole177Hosts Whole177Entries (fun _ _ u => u.loss) = 15 := by
  decide +kernel

theorem whole_rejects (b : Branch) (f : Support) (h a X : ℕ) (U : Entries) (sharp : Bool) :
    ¬ jointBare b f h a X 177 64 Whole177Hosts U sharp := by
  intro ok
  have bad := ok.2
  rw [sameBareMass _ U Whole177Entries,wholeCrossing177.1] at bad
  omega

def Dry177Hosts : Profile := [
  (14,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (60,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (2354,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (61,⟨stay,⟨9,12,2,9,true⟩,0,0,0⟩),
  (192,⟨stay,⟨18,3,1,18,true⟩,0,0,0⟩),
  (64,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (448,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (256,⟨stay,⟨18,3,2,18,true⟩,0,0,0⟩),
  (258,⟨stay,⟨21,0,0,20,true⟩,0,0,0⟩),
  (1,⟨stay,⟨10,11,1,10,true⟩,0,0,0⟩),
  (1,⟨stay,⟨11,10,0,11,true⟩,0,0,0⟩),
  (3,⟨stay,⟨11,10,1,11,true⟩,0,0,0⟩),
  (52,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (119,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (176,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (155,⟨pre,⟨8,13,4,8,true⟩,0,12,0⟩),
  (41,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (201,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (38,⟨pre,⟨9,12,3,9,true⟩,1,10,0⟩),
  (203,⟨pre,⟨9,12,3,9,true⟩,1,12,0⟩),
  (2,⟨pre,⟨10,11,4,10,true⟩,0,8,0⟩),
  (66,⟨pre,⟨10,11,4,10,true⟩,1,7,0⟩),
  (11,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (84,⟨pre,⟨11,10,4,11,true⟩,1,6,0⟩),
  (22,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (84,⟨pre,⟨12,9,3,12,true⟩,4,9,0⟩),
  (61,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (99,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (93,⟨pre,⟨15,6,1,15,true⟩,1,6,0⟩),
  (180,⟨pre,⟨15,6,2,15,true⟩,0,6,0⟩),
  (31,⟨pre,⟨16,5,2,16,true⟩,0,5,0⟩),
  (40,⟨pre,⟨17,4,1,17,true⟩,1,4,0⟩),
  (35,⟨pre,⟨17,4,2,17,true⟩,0,4,0⟩),
  (1,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (64,⟨pre,⟨18,3,0,18,true⟩,10,3,0⟩),
  (25,⟨pre,⟨18,3,2,18,true⟩,1,2,0⟩),
  (149,⟨pre,⟨20,0,0,20,true⟩,2,0,0⟩),
  (205,⟨pre,⟨20,0,0,20,true⟩,3,0,0⟩),
  (1,⟨pre,⟨8,13,5,8,true⟩,0,12,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,0,5,0⟩),
  (1,⟨pre,⟨14,7,3,14,true⟩,0,4,0⟩),
  (64,⟨last,⟨20,0,0,20,true⟩,0,0,0⟩),
  (23,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (90,⟨idle,⟨0,19,7,0,false⟩,0,0,19⟩),
  (2140,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (562,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (2142,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (239,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (70,⟨idle,⟨10,5,0,10,false⟩,0,0,10⟩),
  (46,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩)]

def Dry177Entries : Entries := [
  (⟨7,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨2,0,14,15⟩,⟨0,0,0,0⟩),
  (⟨60,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,0,15,16⟩,⟨0,0,0,0⟩),
  (⟨4,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨578,2,16,17⟩,⟨0,0,0,0⟩),
  (⟨614,2,17,17⟩,⟨0,0,0,0⟩),
  (⟨1161,2,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,2,16,16⟩,⟨0,0,0,0⟩),
  (⟨61,3,16,16⟩,⟨0,0,0,0⟩),
  (⟨192,4,8,8⟩,⟨0,1,0,0⟩),
  (⟨64,5,6,6⟩,⟨0,1,0,0⟩),
  (⟨448,6,6,7⟩,⟨0,1,0,2⟩),
  (⟨256,7,7,7⟩,⟨0,1,1,0⟩),
  (⟨256,8,5,5⟩,⟨0,1,1,2⟩),
  (⟨2,8,5,4⟩,⟨0,0,0,0⟩),
  (⟨1,9,14,15⟩,⟨0,0,0,0⟩),
  (⟨1,10,14,15⟩,⟨0,0,0,0⟩),
  (⟨3,11,14,15⟩,⟨0,0,0,0⟩)]

def pairMass (U : Entries) (i j : ℕ) :=
  (U.map fun u => if u.1.left = i ∧ u.1.right = j then u.1.count else 0).sum

theorem dryPairs177 : ∀ i j : Fin 22,
    pairMass Dry177Entries i j = pairMass Whole177Entries i j := by
  decide +kernel

def liveRows (L : Profile) (U : Entries) :=
  (U.filter fun u => u.2.onSet == 1).map fun u => (u, (stayRows L)[u.1.index]?)

theorem dryLive177 :
    liveRows Dry177Hosts Dry177Entries = liveRows Whole177Hosts Whole177Entries ∧
    (Dry177Hosts.filter fun u => decide (u.2.role = idle ∨ u.2.role = last)) =
      (Whole177Hosts.filter fun u => decide (u.2.role = idle ∨ u.2.role = last)) :=
  ⟨rfl,rfl⟩

theorem dryChecks177 :
    eightChecks ⟨⟨true,false⟩,1,swapPoints⟩ 37 64 Dry177Hosts Dry177Entries ∧
    bareMass Dry177Hosts Dry177Entries = 0 ∧
    (Dry177Entries.all fun u => u.2.loss == 0) = true := by
  decide +kernel

theorem dryProfile177 {b : Branch} (hb : b ∈ swapPoints) :
    firstUnit 64 Dry177Hosts (First.root ⟨true,false⟩) ∧
    ∀ sharp, jointBare b ⟨true,false⟩ 1 37 0 177 64 Dry177Hosts Dry177Entries sharp := by
  obtain ⟨unit,all⟩ := dryChecks177.1.profile hb
  exact ⟨unit,fun sharp => ⟨all sharp,by simpa using dryChecks177.2.1⟩⟩

#print axioms wholeCrossing177
#print axioms whole_rejects
#print axioms dryPairs177
#print axioms dryLive177
#print axioms dryChecks177
#print axioms dryProfile177
end Erdos151.Cap21.Limit.LiveCell
