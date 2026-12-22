import order67_lean.master.Cut31Band1368
import order67_lean.master.Cut31Band1372
import order67_lean.master.Cut31Band1384
import order67_lean.master.Cut31Band1464
import order67_lean.master.Cut31Linear
import order67_lean.master.Cut31Check

/-! At internal excess 22 on all 31 lows, the only positive small cut
which survives the interval checks has five edges and width 1376. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
variable {G : Host}

theorem cut31_window (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (done : Complete G) (h : Reduction.highCount G = 36)
    (sz : supportSize G = 31) (e : exc (J G) = 22) (five : 5 ≤ crossing G)
    (few : crossing G ≤ 7) : crossing G = 5 ∧ Selection.width G = 1376 := by
  obtain ⟨_,one,_⟩ := (small_cut_bounds f.free f.cap stop done few).resolve_left
    (fun q => by omega)
  obtain ⟨p,lo,hi,_⟩ := Cut31.geometry (M := 275) tables f stop h sz
    (by omega) (by omega) five few one
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have pr := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have avoid := Cut31.Sloped.exclude l f stop done p pr.pure tables (Int.le_refl _) (Int.le_refl _)
  have lower : 1372 < Selection.width G := by
    apply Int.lt_of_not_ge
    intro le
    apply avoid
    rcases Int.le_total (Selection.width G) 1368 with left|right
    · exact Cut31.Sloped.Band1368.check.at_width lo left
    exact Cut31.Sloped.Band1372.check.at_width right le
  have upper : Selection.width G < 1380 := by
    apply Int.lt_of_not_ge
    intro le
    exact avoid (Cut31.Sloped.Band1464.check.at_width le hi)
  by_cases more : 6 ≤ crossing G
  · have data := (Cut31.geometry (M := 276) tables f stop h sz
      (by omega) (by omega) five few one).1
    exact (Cut31.Sloped.exclude l f stop done data pr.pure tables (Int.le_refl _) (Int.le_refl _)
      (Cut31.Sloped.Band1384.check.at_width (by omega) (by omega))).elim
  have := ambient_width G
  have := marked_cut_size f.free stop few
  have := twice_edges G
  have := twice_edges (marked G)
  omega

end Erdos151.Order67.Master
