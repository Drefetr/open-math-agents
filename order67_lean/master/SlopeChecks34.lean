import order67_lean.master.SlopeCheck34
import order67_lean.master.Slope34
import order67_lean.master.SpendWindow34
import order67_lean.master.Slope18_1354
import order67_lean.master.Slope18_1358
import order67_lean.master.Slope18_1362
import order67_lean.master.Slope20_1360
import order67_lean.master.Slope20_1364
import order67_lean.master.Slope20_1368
import order67_lean.master.Slope22_1366
import order67_lean.master.Slope22_1370
import order67_lean.master.Slope22_1374

/-! Apply the second deletion prices at all three excess levels.
The entire excess 22 interval is excluded. -/
namespace Erdos151.Order67.Master.Spend34.Sloped
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

def remaining (e w : Int) : Prop :=
  (w - e) % 4 = 0 ∧ ((e = 18 ∧ 1366 ≤ w ∧ w ≤ 1382) ∨
    (e = 20 ∧ 1372 ≤ w ∧ w ≤ 1376))

set_option maxHeartbeats 2000000 in
theorem window (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 34)
    (sz : supportSize G = 33) (hp : cell G ∈ Prices34.points)
    (c : crossing G = 0) : remaining (exc (J G)) (Selection.width G) := by
  have p := exterior f stop done sz hp c
  obtain ⟨residue,lev⟩ := Spend34.window a l f stop done h sz hp c
  have hi : exc (J G) ≤ 22 := by omega
  have paid := root a l f p hi
  have bound : Bound G := slope l f done p hi
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have cut {e i : Int} (cert : Accepts e i i) (level : exc (J G) = e) :
      Selection.width G ≠ i := by
    intro eq
    exact exclude f stop done h p src.pure paid bound level (by omega) (by omega) cert
  refine ⟨residue,?_⟩
  rcases lev with ⟨e,_,_⟩ | ⟨e,_,_⟩ | ⟨e,_,_⟩
  · have := cut check18_1354 e
    have := cut check18_1358 e
    have := cut check18_1362 e
    omega
  · have := cut check20_1360 e
    have := cut check20_1364 e
    have := cut check20_1368 e
    omega
  · have := cut check22_1366 e
    have := cut check22_1370 e
    have := cut check22_1374 e
    omega

end Erdos151.Order67.Master.Spend34.Sloped
