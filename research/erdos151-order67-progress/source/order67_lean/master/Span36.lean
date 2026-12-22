import order67_lean.master.Spend36

/-! For a support of size 31, count the edges to an omitted set twice,
using the degree floor and the available excess. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 Lower33 LowerPrices LowerDensity
open scoped Classical
variable {G Q : Host}

theorem omitted36 (f : Facts G) (p : Exterior G) (w : Witness G Q) :
    let b : Int := 31 - order Q
    b*(9-b) ≤ exc (J G) - exc Q := by
  let B := fun v => active G v ∧ ¬ support Q v
  have sz : count B + order Q = 31 := by
    rw [← p.size]
    refine Nat.le_antisymm (count_disjoint_le (fun _ h => h.1)
      (fun _ h => WitnessCore.support_sub_active w h) (fun _ h q => h.2 q)) (count_cover_le ?_)
    intro v a
    by_cases s : support Q v
    · exact .inr s
    exact .inl ⟨a,s⟩
  have charge := crossingCharge (H := J G) (R := J G)
    (fun v ⟨_,e⟩ => minJ f.free v e.2.1) (inside w) (fun _ _ e => e)
  rw [mass_symm] at charge
  dsimp
  apply Int.le_trans _ charge
  rw [show 31 - (order Q : Int) = (count B : Int) by omega,← total_keep]
  apply Exterior41.total_le
  intro v
  by_cases b : B v
  · have adj : into (J G) B v < count B :=
      count_lt (S := fun u => B u ∧ (J G).adj v u) (fun _ h => h.1) b
        (fun h => (J G).loopless _ h.2)
    have split : degree (J G) v ≤ into (J G) B v + into (J G) (support Q) v := by
      apply count_cover_le
      intro u e
      by_cases a : support Q u
      · exact .inr ⟨a,e⟩
      exact .inl ⟨⟨e.2.2,a⟩,e⟩
    have := minJ f.free v b.1
    simp only [keep,if_pos b,if_pos (show complement (support Q) v from b.2)]
    omega
  simp only [keep,if_neg b]
  split <;> omega

end Erdos151.Order67.Master.Spend36
