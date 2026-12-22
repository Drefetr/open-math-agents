import order67_lean.master.LocalSupply35

/-! Two marked neighbours of the root can both be charged when
they form a triangle with the root. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
variable {G : Host}

theorem triangle_supply_total35 (f : Facts G) (x : V) :
    (contacts (degree G x) (Reduction.bareDegree G x) : Int) + linkPairs (marked G) x ≤
      17 * (degree (marked G) x : Int) + 8 * ((Reduction.bareDegree G x : Int) - highBare G x)
      + 24 * highBare G x -
      neighbours (marked G) (fun y => 18 - (degree G y : Int) - Reduction.bareDegree G y) x := by
  have := local_supply_exact35 f x
  have := (Pay.incoming_bounds f.free f.cap x).1
  omega

private theorem point (w : V) (v : Int) :
    Exterior41.total (fun i => keep (i = w) v) = v := by
  rw [total_keep,count_singleton]; simp

theorem triangle_supply35 (f : Facts G) (p : Spend35.Exterior G) {x y z : V}
    (tri : Reduction.Tri G x y z) :
    (contacts (degree G x) (Reduction.bareDegree G x) : Int) + linkPairs (marked G) x ≤
      17 * (degree (marked G) x : Int) + 8 * ((Reduction.bareDegree G x : Int) - highBare G x)
      + 24 * highBare G x - (18 - (degree G y : Int) - Reduction.bareDegree G y)
      - (18 - (degree G z : Int) - Reduction.bareDegree G z) := by
  let cost := fun i => 18 - (degree G i : Int) - Reduction.bareDegree G i
  have one : cost y + cost z ≤ neighbours (marked G) cost x := by
    rw [← point y (cost y),← point z (cost z),← total_add]
    apply Exterior41.total_le
    intro i
    have ne : y ≠ z := fun h => G.loopless _ (h ▸ tri.2.1)
    by_cases iy : i = y
    · subst i
      simp [keep,ne,tri.mark]
    by_cases iz : i = z
    · subst i
      simp [keep,ne.symm,(marked G).symm tri.marked_tri.2.2]
    simp only [keep,if_neg iy,if_neg iz]
    split
    · next h =>
      have inside : (J G).adj x i := by rw [p.exactMarks]; exact h
      have := WitnessCore.active_low f.free f.cap inside.2.2
      have := degree_le f.free f.cap i
      unfold cost
      omega
    omega
  apply Int.le_trans (triangle_supply_total35 f x)
  have adjust (a b c d : Int) (h : b + c ≤ d) : a - d ≤ a - b - c := by omega
  exact adjust _ _ _ _ one

#print axioms triangle_supply35
end Erdos151.Order67.Master
