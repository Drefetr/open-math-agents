import order67_lean.master.Five36Band1372
import order67_lean.master.Five36Band1464
import order67_lean.master.Five36Linear
import order67_lean.master.Five36Check

/-! The positive small cut with 31 active vertices. The price changes
once, at width 1372. No bound on the active debt is needed. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
variable {G : Host}

theorem exclude_mixed36 (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (done : Complete G) (h : Reduction.highCount G = 36)
    (sz : supportSize G = 31) (e : exc (J G) ≤ 26) (five : 5 ≤ crossing G)
    (few : crossing G ≤ 7) (excess : 29 ≤ exc (J G) + crossing G) : False := by
  obtain ⟨_,one,_⟩ := (small_cut_bounds f.free f.cap stop done few).resolve_left
    (fun q => by omega)
  obtain ⟨p,lo,hi,_⟩ := Five36.geometry tables f stop h sz e excess five few one
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have pr := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  apply Five36.Sloped.exclude l f stop done p pr.pure tables (Int.le_refl _) (Int.le_refl _)
  rcases Int.le_total (Selection.width G) 1372 with left|right
  · exact Five36.Sloped.Band1372.check.at_width lo left
  exact Five36.Sloped.Band1464.check.at_width right hi

end Erdos151.Order67.Master
