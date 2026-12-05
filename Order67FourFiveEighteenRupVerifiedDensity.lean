import Order67FourFiveEighteenCertifiedDensity
import Order67FourFiveEighteenRup0_0Projection
import Order67FourFiveEighteenRup0_1Projection
import Order67FourFiveEighteenRup0_2Projection
import Order67FourFiveEighteenRup1_0Projection
import Order67FourFiveEighteenRup1_1Projection
import Order67FourFiveEighteenRup1_2Projection
import Order67FourFiveEighteenRup2_0Projection
import Order67FourFiveEighteenRup2_1Projection
import Order67FourFiveEighteenRup2_2Projection
import Order67FourFiveEighteenRup3_0Projection
import Order67FourFiveEighteenRup3_1Projection
import Order67FourFiveEighteenRup3_2Projection
import Order67FourFiveEighteenRup4_0Projection
import Order67FourFiveEighteenRup4_1Projection
import Order67FourFiveEighteenRup4_2Projection
import Order67FourFiveEighteenRup5_0Projection
import Order67FourFiveEighteenRup5_1Projection
import Order67FourFiveEighteenRup5_2Projection
import Order67FourFiveEighteenRup6_0Projection
import Order67FourFiveEighteenRup6_1Projection
import Order67FourFiveEighteenRup6_2Projection
import Order67FourFiveEighteenRup7_0Projection
import Order67FourFiveEighteenRup7_1Projection
import Order67FourFiveEighteenRup7_2Projection

/-! The kernel-checked 49-edge floor on eighteen vertices. -/
namespace Erdos151.Order67

open SimpleGraph

theorem eighteen_cut_family_unsat :
    ∀ far ∈ residualTwelveExactAtlasRows, ∀ widths ∈ eighteenCutWidths, (eighteenCutFormula far widths).Unsat := by
  intro far hFar widths hWidths
  simp only [residualTwelveExactAtlasRows, eighteenCutWidths, List.mem_cons, List.not_mem_nil, or_false] at hFar hWidths
  rcases hFar with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hWidths with rfl | rfl | rfl
    · exact Order67FourFiveEighteenRup0_0.projection_unsat
    · exact Order67FourFiveEighteenRup0_1.projection_unsat
    · exact Order67FourFiveEighteenRup0_2.projection_unsat
  · rcases hWidths with rfl | rfl | rfl
    · exact Order67FourFiveEighteenRup1_0.projection_unsat
    · exact Order67FourFiveEighteenRup1_1.projection_unsat
    · exact Order67FourFiveEighteenRup1_2.projection_unsat
  · rcases hWidths with rfl | rfl | rfl
    · exact Order67FourFiveEighteenRup2_0.projection_unsat
    · exact Order67FourFiveEighteenRup2_1.projection_unsat
    · exact Order67FourFiveEighteenRup2_2.projection_unsat
  · rcases hWidths with rfl | rfl | rfl
    · exact Order67FourFiveEighteenRup3_0.projection_unsat
    · exact Order67FourFiveEighteenRup3_1.projection_unsat
    · exact Order67FourFiveEighteenRup3_2.projection_unsat
  · rcases hWidths with rfl | rfl | rfl
    · exact Order67FourFiveEighteenRup4_0.projection_unsat
    · exact Order67FourFiveEighteenRup4_1.projection_unsat
    · exact Order67FourFiveEighteenRup4_2.projection_unsat
  · rcases hWidths with rfl | rfl | rfl
    · exact Order67FourFiveEighteenRup5_0.projection_unsat
    · exact Order67FourFiveEighteenRup5_1.projection_unsat
    · exact Order67FourFiveEighteenRup5_2.projection_unsat
  · rcases hWidths with rfl | rfl | rfl
    · exact Order67FourFiveEighteenRup6_0.projection_unsat
    · exact Order67FourFiveEighteenRup6_1.projection_unsat
    · exact Order67FourFiveEighteenRup6_2.projection_unsat
  · rcases hWidths with rfl | rfl | rfl
    · exact Order67FourFiveEighteenRup7_0.projection_unsat
    · exact Order67FourFiveEighteenRup7_1.projection_unsat
    · exact Order67FourFiveEighteenRup7_2.projection_unsat

theorem residual_eighteen_edges_ge_49 {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 49 ≤ G.edgeFinset.card :=
  residual_eighteen_edges_ge_49_of_unsat_cuts hG hGc eighteen_cut_family_unsat

end Erdos151.Order67
