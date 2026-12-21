import order67_lean.master.End128
import order67_lean.master.Exterior38

/-! For a support of size 29, count the edges to an omitted set twice,
using the degree floor and the available excess. -/
namespace Erdos151.Order67.Master.Spend38
open Reduction Exterior41 Lower33 LowerPrices LowerDensity
open scoped Classical
variable {G Q : Host}

theorem omitted38 (f : Facts G) (p : supportSize G = 29) (w : Witness G Q) :
    let b : Int := 29 - order Q
    b*(9-b) ≤ exc (J G) - exc Q := by
  let B := fun v => active G v ∧ ¬ support Q v
  have sz : count B + order Q = 29 := by
    rw [← p]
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
  rw [show 29 - (order Q : Int) = (count B : Int) by omega,← total_keep]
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

/-- One missing vertex costs eight units in addition to the excess
of the witness. Below 34 this excludes an order-28 witness outright. -/
theorem span38 (f : Facts G) (p : supportSize G = 29)
    (fl : WitnessCore.OrderFloor G 28) (hi : exc (J G) ≤ 33)
    (price : ∀ Q, Witness G Q → order Q = 28 → 26 ≤ exc Q) :
    ∀ Q, Witness G Q → order Q = supportSize G := by
  intro Q w
  have low := fl Q w
  change 28 ≤ order Q at low
  have top := WitnessCore.order_le_supportSize w
  change order Q ≤ supportSize G at top
  by_cases n : order Q = 28
  · have cost := omitted38 f p w
    rw [n] at cost
    have := price Q w n
    change (1 : Int)*(9-1) ≤ exc (J G) - exc Q at cost
    omega
  omega

end Erdos151.Order67.Master.Spend38

namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33

theorem order29_edges129 {G Q : Host} (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 29) : 129 ≤ edges Q := by
  have := floor129 a f w n
  rw [exc,twice_edges,n] at this
  omega

theorem late_support {G : Host} (a : Local) (f : Facts G)
    (fl : WitnessCore.OrderFloor G 28) (top : supportSize G ≤ 29)
    (price : ∀ Q, Witness G Q → order Q = 28 → 26 ≤ exc Q) :
    26 ≤ exc (J G) := by
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have lo := fl Q w
  change 28 ≤ order Q at lo
  have hi := WitnessCore.order_le_supportSize w
  change order Q ≤ supportSize G at hi
  apply Int.le_trans _ (exc_le f.free w)
  by_cases n : order Q = 28
  · exact price Q w n
  exact floor129 a f w (by omega)

end Erdos151.Order67.Master
