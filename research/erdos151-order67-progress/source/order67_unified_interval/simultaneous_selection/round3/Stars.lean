import Std

/-! The local-to-global slack sum in Stars.md. The graph, link
    catalogue and integer price checks are external. -/
namespace Erdos151.Order67.Selection.Stars

structure Vertex where
  nine : Bool
  slack : Int
  corners : Int

def bit (v : Vertex) : Int := if v.nine then 1 else 0

def priced (v : Vertex) : Prop :=
  (if v.nine then -51649 else 106647) + v.corners ≤ 1000 * v.slack

theorem sumPrices (vs : List Vertex) (checked : ∀ v ∈ vs, priced v) :
    106647 * (vs.length : Int) - 158296 * (vs.map bit).sum +
      (vs.map Vertex.corners).sum ≤ 1000 * (vs.map Vertex.slack).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have rest := ih (fun u hu => checked u (List.mem_cons_of_mem _ hu))
    have first := checked v (by simp)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    cases h : v.nine <;> simp [priced, bit, h] at first ⊢ <;> omega

/-- With all degrees eight or nine the vertex prices and nonnegative
    triangle sums contradict the mixed slack budget. -/
theorem exclusion (vs : List Vertex)
    (order : vs.length = 31) (excess : (vs.map bit).sum = 16)
    (budget : (vs.map Vertex.slack).sum ≤ 1524 * 16 - 760 * 31 - 312)
    (triangles : 0 ≤ (vs.map Vertex.corners).sum)
    (localPrice : ∀ v ∈ vs, priced v) : False := by
  have total := sumPrices vs localPrice
  omega

end Erdos151.Order67.Selection.Stars

#print axioms Erdos151.Order67.Selection.Stars.sumPrices
#print axioms Erdos151.Order67.Selection.Stars.exclusion
