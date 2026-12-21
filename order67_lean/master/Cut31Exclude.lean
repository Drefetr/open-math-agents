import order67_lean.master.Cut31Window
import order67_lean.master.Cut31GainCheck
import order67_lean.master.Cut31Band1376

/-! Finish the 31-low mixed case at internal excess 22. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
open Cut31.Gain
variable {G : Host}

private theorem exact_band {M w : Int} (b : Band M w w) : Accepts M w w := by
  obtain ⟨P,k,cells,ok,pairs⟩ := b
  simp only [cellsOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨lp,_⟩,dom⟩,rows⟩,_⟩ := ok
  refine ⟨tilt P k w,cells,?_⟩
  unfold pairOk at pairs
  unfold valid
  rw [rows,pairs,dom]
  change (decide (0 < pos M P k w) && true && true && true) = true
  rw [decide_eq_true lp]
  rfl

theorem exclude_cut31_22 (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (done : Complete G) (h : Reduction.highCount G = 36)
    (sz : supportSize G = 31) (e : exc (J G) = 22) (five : 5 ≤ crossing G)
    (few : crossing G ≤ 7) : False := by
  obtain ⟨cross,w⟩ := cut31_window f l tables stop done h sz e five few
  obtain ⟨_,one,_⟩ := (small_cut_bounds f.free f.cap stop done few).resolve_left
    (fun q => by omega)
  have data := (Cut31.geometry (M := 275) tables f stop h sz
    (by omega) (by omega) five few one).1
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have h := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  exact Cut31.Gain.exclude l f stop done data h.pure tables cross (by omega) (by omega)
    (exact_band Band1376.check)

end Erdos151.Order67.Master
