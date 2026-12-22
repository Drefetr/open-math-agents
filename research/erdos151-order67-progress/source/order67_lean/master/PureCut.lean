import order67_lean.master.Band33

/-! With at most four units left in the debt, the signing and the
minimum nonzero marked degree together rule out every marked edge
incident with the exterior. Completion makes every exterior vertex high. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
variable {G : Host}

theorem pure_cut (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (small : debt G ≤ exc (J G) + 4) :
    ∀ v, ¬ active G v → degree G v = Reduction.bareDegree G v := by
  have := crossing_identity k
  have := full_le_debt k cap
  intro v off
  have b := Selection.crossing_degree k cap v
  simp only [Selection.g,off,if_false,keep,Selection.deficit,Selection.E] at b
  rw [seven_degree k stop (by omega) v off] at b
  have := degree_split G v
  exact heavy_pure k stop (by omega)

theorem pure_no_mark (pure : ∀ v, ¬ active G v → degree G v = Reduction.bareDegree G v)
    {u v : V} (adj : (marked G).adj u v) : active G u := by
  apply Classical.byContradiction
  intro off
  have := degree_split G u
  have := pure u off
  have pos : 0 < degree (marked G) u := WitnessCore.support_iff_degree_pos.mp ⟨v,adj⟩
  omega

theorem pure_partition (k : K4Free G) (cap : Cap G) (done : Complete G)
    (pure : ∀ v, ¬ active G v → degree G v = Reduction.bareDegree G v) :
    supportSize G + Reduction.highCount G = 67 ∧ crossing G = 0 ∧ J G = marked G := by
  have z : count (Selection.inactive G) = 0 := by
    apply count_empty
    intro v h
    apply h.2
    change 6 ≤ Reduction.bareDegree G v
    rw [← pure v h.1]
    exact degree_ge k cap done v
  have := Across.inactive_count k cap
  refine ⟨by omega,?_,Graph.ext (cut_sub ..) (fun _ _ e =>
    ⟨e,pure_no_mark pure e,pure_no_mark pure ((marked G).symm e)⟩)⟩
  have zero (v : V) : crossingAt G v = 0 :=
    count_empty fun _ h => h.2 (pure_no_mark pure ((marked G).symm h.1))
  unfold crossing
  simp only [zero,Int.natCast_zero,keep,ite_self,total_zero]

end Erdos151.Order67.Master
