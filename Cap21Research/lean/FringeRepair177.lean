import FringeDiagnostics177

/-! Exchange the left degrees of two nonlive numerator units. The
    hosts, live entries and each side's degree histogram stay fixed. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch)

set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

def Swap177Entries : Entries := [
  (⟨7,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨578,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨613,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨7,1,14,15⟩,⟨2,0,0,0⟩),
  (⟨1,2,15,16⟩,⟨0,0,0,0⟩),
  (⟨1,2,16,17⟩,⟨0,0,0,0⟩),
  (⟨61,3,16,16⟩,⟨0,0,0,0⟩),
  (⟨192,4,8,8⟩,⟨0,1,0,0⟩),
  (⟨64,5,6,6⟩,⟨0,1,0,0⟩),
  (⟨448,6,6,7⟩,⟨0,1,0,2⟩),
  (⟨256,7,7,7⟩,⟨0,1,1,0⟩),
  (⟨256,8,5,5⟩,⟨0,1,1,2⟩),
  (⟨1160,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨65,2,17,16⟩,⟨0,0,0,0⟩),
  (⟨2,8,5,4⟩,⟨0,0,0,0⟩),
  (⟨1,3,17,16⟩,⟨0,0,0,0⟩)]

def swapPoints : List Branch := [⟨2,2⟩,⟨2,3⟩,⟨3,3⟩,⟨3,4⟩,⟨4,4⟩]

def sideMass (U : Entries) (side : Bool) (d : ℕ) :=
  (U.map fun u => if u.1.degree side = d then u.1.count else 0).sum

theorem swapSides177 : ∀ i, ∀ d : Fin 22,
    sideMass Swap177Entries i d = sideMass FirstLive177Entries i d := by
  decide +kernel

theorem swapLive177 :
    (Swap177Entries.filter fun u => u.2.onSet == 1) =
      (FirstLive177Entries.filter fun u => u.2.onSet == 1) := by
  rfl

theorem swapChecks177 :
    fringeChecks ⟨⟨true,false⟩,1,swapPoints⟩ 64 FirstLive177Hosts Swap177Entries := by
  decide +kernel

theorem swapProfile177 {b : Branch} (hb : b ∈ swapPoints) (sharp : Bool) :
    jointFringe b ⟨true,false⟩ 1 177 64 FirstLive177Hosts Swap177Entries sharp := by
  have ok := of_decide_eq_true (List.all_eq_true.mp swapChecks177.2 b hb)
  exact ⟨ok.all sharp,swapChecks177.1⟩

#print axioms swapSides177
#print axioms swapLive177
#print axioms swapChecks177
#print axioms swapProfile177
end Erdos151.Cap21.Limit.LiveCell
