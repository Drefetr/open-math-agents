import order67_lean.master.SmallCensusTen
import order67_lean.master.SmallScreenTenTest
import order67_lean.lowerdensity.Main

/-! Share the word test and use the reduced price branches. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerDensity

structure ShortDensity : Prop where
  words : ∀ Q, K4Free Q → Minimal Q → PathRank.WordTest Q
  screens : ∀ Q, K4Free Q → Minimal Q → BranchScreens Q

theorem ShortDensity.small (_ : ShortDensity) : Small.Census := small_census

theorem ShortDensity.tests (s : ShortDensity) {Q : Host} (k : K4Free Q) (m : Minimal Q) :
    PriceTests Q :=
  ⟨Small.nineLocal k m small_census (small_screen (s.words Q k m)),
    branch_ten_test k m ten_census (s.screens Q k m)⟩

theorem ShortDensity.localTests (s : ShortDensity) {G : Host} (k : K4Free G) : LocalTests G :=
  fun _ w => s.tests (k.mono (w.1.trans (marked_sub G))) w.2

end Erdos151.Order67.Master
