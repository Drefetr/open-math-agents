import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-! Arithmetic projections for one isolate and two paired-leaf choices. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- Four signature classes form two complementary pairs `(a,b)` and
`(c,d)`. Every occurring class has at least two vertices in its
complement. With between one and seven `T` vertices, exactly one
complementary pair occurs, and each of its two classes has size at least two.
The graph bridge supplies the class counts and the complement conditions
from directed row choices and the overlap bound. -/
theorem one_isolate_two_pairs_signature_census {a b c d : Nat}
    (hNonempty : 0 < a + b + c + d) (hTotal : a + b + c + d ≤ 7)
    (hab : 0 < a → 2 ≤ b) (hba : 0 < b → 2 ≤ a)
    (hcd : 0 < c → 2 ≤ d) (hdc : 0 < d → 2 ≤ c) :
    (2 ≤ a ∧ 2 ≤ b ∧ c = 0 ∧ d = 0) ∨
    (a = 0 ∧ b = 0 ∧ 2 ≤ c ∧ 2 ≤ d) := by
  by_cases ha : 0 < a <;> by_cases hb : 0 < b <;>
    by_cases hc : 0 < c <;> by_cases hd : 0 < d <;>
    simp_all; omega

/-- In the `3+3` census, each side has degree two or three into the
other. If `leftDef` and `rightDef` count the degree-two vertices, the two
edge counts are `6 + (3-leftDef)` and `6 + (3-rightDef)`. Equality of
those edge counts forces equal deficiencies. -/
theorem three_by_three_equal_deficiency {leftDef rightDef edges : Nat}
    (hLeft : leftDef ≤ 3) (hRight : rightDef ≤ 3)
    (hCountLeft : edges = 6 + (3 - leftDef))
    (hCountRight : edges = 6 + (3 - rightDef)) : leftDef = rightDef := by
  omega

/-- If a common neighbor bars all cross edges between the deficient sides,
then a deficient vertex has at most `3-m` opposite-side neighbors. Its
required degree at least two forces `m ≤ 1`. The implication `hBlocked` is
the graph-to-arithmetic input from triangle-freeness. -/
theorem three_by_three_blocked_deficiency {m : Nat} (hSize : m ≤ 3)
    (hBlocked : 0 < m → 2 ≤ 3 - m) : m ≤ 1 := by
  by_cases h : 0 < m
  · have hh := hBlocked h
    omega
  · omega

open Classical in
/-- A common neighbor of both deficient sides bars all cross edges between
them. If the opposite side has three vertices and each deficient vertex
needs two neighbors there, the equal-size deficient sides have size at most
one. This proves the triangle-free graph input to the preceding count. -/
theorem three_by_three_common_neighbor_deficiency {n : Nat} {G : SimpleGraph (Fin n)}
    (hTriangleFree : G.CliqueFree 3) (Adef Bdef B : Finset (Fin n)) (z : Fin n)
    (hB : B.card = 3) (hBsub : Bdef ⊆ B) (hEqual : Adef.card = Bdef.card)
    (hZA : ∀ x ∈ Adef, G.Adj z x) (hZB : ∀ y ∈ Bdef, G.Adj z y)
    (hDegree : ∀ x ∈ Adef, 2 ≤ (B.filter (G.Adj x)).card) : Adef.card ≤ 1 := by
  by_contra hGoal
  have hPos : 0 < Adef.card := by omega
  obtain ⟨x, hx⟩ := card_pos.mp hPos
  have hIndependent := G.isIndepSet_neighborSet_of_triangleFree hTriangleFree z
  have hSub : B.filter (G.Adj x) ⊆ B \ Bdef := by
    intro y hy
    obtain ⟨hyB, hxy⟩ := mem_filter.mp hy
    apply mem_sdiff.mpr
    refine ⟨hyB, ?_⟩
    intro hyDef
    exact hIndependent (hZA x hx) (hZB y hyDef) hxy.ne hxy
  have hCount := card_le_card hSub
  have hSplit := card_sdiff_add_card_eq_card hBsub
  have hNeed := hDegree x hx
  omega

/-- The remaining `m=1` lane is incompatible with a required high degree
of four once the graph bridge supplies the upper bound `degree ≤ 2+m`. -/
theorem three_by_three_one_deficient_degree_contradiction {m degree : Nat}
    (hm : m = 1) (hRequired : 4 ≤ degree) (hUpper : degree ≤ 2 + m) : False := by
  omega

/-- The `m=0` lane is incompatible with the remaining packing allowance
if the graph bridge proves that the two omitted vertices contribute at
least three shortage units while their total allowance is one. -/
theorem three_by_three_zero_deficient_shortage_contradiction
    {shortageW shortageZ : Nat}
    (hLower : 3 ≤ shortageW + shortageZ)
    (hAllowance : shortageW + shortageZ ≤ 1) : False := by
  omega

end Erdos151.Order67
