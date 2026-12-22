import order67_lean.master.PairCounts
import order67_lean.master.PrivChecks
import order67_lean.master.OrbitRun
import order67_lean.master.PrivFour
import order67_lean.master.PathWindow
import order67_lean.master.SmallScreenDensity
import order67_lean.master.SmallScreenTenOrbit
import order67_lean.master.SmallScreenJoint
import order67_lean.master.PrivOne
import order67_lean.master.PrivLay
import order67_lean.master.SmallScreenEndpoint
import order67_lean.master.PrivDensity
import order67_lean.master.PathShort
import order67_lean.review.Order67Review

/-! Share the ordinary link tests and pivot placements across all counts. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Private41 PathRank

structure Local where
  positions : Failure.PositionCensus
  stars : Failure.StarCoverage
  rows : R13.Certificate R13.filteredRows
  words : ∀ Q, K4Free Q → Minimal Q → PairRemainder Q
  pivots : LargePivots

def Local.early (a : Local) : Review.Early :=
  ⟨privateChecks,a.positions,a.stars,a.rows⟩

theorem Local.paths (a : Local) : ShortTables :=
  shortOfLarge path_census (fun Q k m => (a.words Q k m).test k m) a.pivots

theorem Local.density (a : Local) : ShortDensity :=
  ⟨a.paths.words, fun _ k m => ten_branch_screens k m⟩

theorem Local.rank (a : Local) {G : Host} (k : K4Free G) (c : Cap G) : Lower33.RankBound G :=
  rankOfShort k c path_census a.paths (fun _ h m => (a.density.tests h m).2)

end Erdos151.Order67.Master
