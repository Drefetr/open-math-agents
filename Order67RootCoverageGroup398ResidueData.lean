import Order67PackedRawScreen
import Order67ZeroMarkGlobalRank

/-! The topology-398 label with four old attachments to the exceptional
outside vertex and one old attachment to a degree-four outside vertex. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset

def residueMask (i : Fin 14) : Nat :=
  #[8224, 8224, 8224, 8224, 9216, 4111, 7168, 7168, 7168, 7168, 976, 960, 992, 31][i.val]!

def residueUpper : DegreeSixLabel where
  mask := residueMask
  spokes i := #[7, 7, 7, 7, 7, 5, 6, 6, 6, 6, 5, 5, 5, 5][i.val]!

def residueReduced : DegreeSixLabel where
  mask := residueMask
  spokes i := #[7, 7, 7, 7, 7, 5, 6, 6, 6, 6, 5, 5, 4, 5][i.val]!

theorem residue_cap_matches : ∀ i : Fin 14, (residueUpper.neighbors i).card ≤ 5 ∧
    zeroMarkDegreeFiveSpokeCap (residueUpper.neighbors i).card = residueUpper.spokes i := by
  decide +kernel

theorem residue_reduction_matches : ∀ i : Fin 14,
    residueReduced.spokes i = (if i = 12 then 4 else residueUpper.spokes i) := by
  decide +kernel

theorem residue_A7_degree : (residueUpper.neighbors 12).card = 5 := by decide +kernel

end Erdos151.Order67.RootCoverageGroup398
