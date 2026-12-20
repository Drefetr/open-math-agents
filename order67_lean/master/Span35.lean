import order67_lean.master.Spend35

/-! For a support of size 32, count the edges to an omitted set twice,
using the degree floor and the available excess. At excess 26 a singleton
omission would give a forbidden order-31 witness of excess 18. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices LowerDensity
open scoped Classical
variable {G Q : Host}

theorem omitted35 (f : Facts G) (p : Exterior G) (w : Witness G Q) :
    let b : Int := 32 - order Q
    b*(9-b) ≤ exc (J G) - exc Q := by
  let B := fun v => active G v ∧ ¬ support Q v
  have sz : count B + order Q = 32 := by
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
  rw [show 32 - (order Q : Int) = (count B : Int) by omega,← total_keep]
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

theorem span26 (f : Facts G) (p : Exterior G) (hi : exc (J G) ≤ 26) :
    ∀ Q, Witness G Q → order Q = supportSize G := by
  intro Q w
  have lo : 27 ≤ order Q := f.floor Q w
  have up : order Q ≤ supportSize G := WitnessCore.order_le_supportSize w
  have size := p.size
  have level := f.individual Q w
  by_contra no
  have bound := omitted35 f p w
  dsimp at bound
  have options : order Q = 27 ∨ order Q = 28 ∨ order Q = 29 ∨
      order Q = 30 ∨ order Q = 31 := by omega
  have small : exc Q ≤ 18 ∧ order Q = 31 := by
    rcases options with h|h|h|h|h <;> rw [h] at bound <;> omega
  have := f.rank Q w (by omega) (by omega) small.1
  omega

end Erdos151.Order67.Master.Spend35
