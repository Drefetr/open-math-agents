import order67_lean.master.SpendBounds34
import order67_lean.master.Spend18_1342
import order67_lean.master.Spend18_1346
import order67_lean.master.Spend18_1350
import order67_lean.master.Spend18_1386
import order67_lean.master.Spend20_1340
import order67_lean.master.Spend20_1348
import order67_lean.master.Spend20_1352
import order67_lean.master.Spend20_1356
import order67_lean.master.Spend20_1380
import order67_lean.master.Spend22_1342
import order67_lean.master.Spend22_1350
import order67_lean.master.Spend22_1354
import order67_lean.master.Spend22_1358
import order67_lean.master.Spend22_1362
import order67_lean.master.Spend22_1378

/-! Combine the edge prices with the exact residue of the width. -/
namespace Erdos151.Order67.Master.Spend34
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

private theorem ranges {e d u w : Int} (lev : levels e d u) (lb : 1340 ≤ w) (ub : w ≤ u)
    (residue : (w - e) % 4 = 0)
    (cut : ∀ {t i j : Int}, Accepts t false i j → e = t → w < i ∨ j < w) : remaining e w := by
  refine ⟨residue,?_⟩
  unfold levels at lev
  rcases lev with ⟨e,_,_,_⟩ | ⟨e,_,_,_⟩ | ⟨e,_,_⟩
  · have := cut check18_1342 e
    have := cut check18_1346 e
    have := cut check18_1350 e
    have := cut check18_1386 e
    omega
  · have := cut check20_1340 e
    have := cut check20_1348 e
    have := cut check20_1352 e
    have := cut check20_1356 e
    have := cut check20_1380 e
    omega
  · have := cut check22_1342 e
    have := cut check22_1350 e
    have := cut check22_1354 e
    have := cut check22_1358 e
    have := cut check22_1362 e
    have := cut check22_1378 e
    omega

/-- Use the actual width rather than just the rounded upper bound. -/
theorem window (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 34)
    (sz : supportSize G = 33) (hp : cell G ∈ Prices34.points)
    (c : crossing G = 0) : remaining (exc (J G)) (Selection.width G) := by
  have p := exterior f stop done sz hp c
  have lev := levels_of_cell hp c
  have lb := width_floor f stop p lev l.nine l.ten
  have ub := cell_width f.free f.cap stop sz hp
  have paid := root a l f p (by unfold levels at lev; omega)
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have residue : (Selection.width G - exc (J G)) % 4 = 0 := by
    have := ambient_width G
    have := marked_cut_size f.free stop (by omega)
    have := twice_edges G
    have := twice_edges (marked G)
    omega
  have cut {e i j : Int} (cert : Accepts e false i j) (level : exc (J G) = e) :
      Selection.width G < i ∨ j < Selection.width G := by
    apply Classical.byContradiction
    intro no
    exact exclude f stop done h p src.pure e level false paid (lo := i) (hi := j) (by omega) (by omega) cert
  exact ranges lev lb ub residue cut

end Erdos151.Order67.Master.Spend34
