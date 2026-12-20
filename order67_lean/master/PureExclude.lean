import order67_lean.master.PureClose
import order67_lean.master.PureChecks

/-! Exclude the all-pure exterior in the reduced 33-high branch. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33

theorem exclude_pure33 {G : Host} (a : Local) (l : Lower) (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (h : Reduction.highCount G = 33) (p : Pure33 G) : False := by
  obtain ⟨e,lo,hi,md⟩ := pure_range l f stop p
  obtain ⟨u,v,x,y,chk⟩ := PurePrices.all_prices _ _ e lo hi md
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have pr := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  exact PurePrices.exclude f stop done h p pr.pure _ rfl _ (price_roots a l f stop done h p) x y chk

end Erdos151.Order67.Master
