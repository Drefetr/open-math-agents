import order67_lean.master.Floor30Strong
import order67_lean.master.Spend37

/-! At equality in both the witness floor and the debt bound, the
whole marked graph is critical and every active vertex is full. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G Q F : Host}

theorem equal_of_twice (sub : Sub Q F) (le : twice F ≤ twice Q) : Q = F := by
  have deg (i : V) := degree_mono sub i
  have same : Exterior41.total (fun i => (degree F i : Int) - degree Q i) = 0 := by
    rw [total_sub,sum_degree,sum_degree]
    have := twice_mono sub
    omega
  have eq (i : V) := Weighted27.Ramsey.pointwise_zero
    (f := fun j => (degree F j : Int) - degree Q j) (fun j => by have := deg j; omega) same i
  refine Reduction.Graph.ext sub ?_
  intro i j e
  apply Classical.byContradiction
  intro n
  have lt : degree Q i < degree F i := count_lt (fun _ h => sub h) (v := j) e n
  have := eq i
  omega

theorem fullWitness37 (a : Local) (f : Facts G) (p : Spend37.Exterior G)
    (e : exc (J G) = 24) (d : debt G = 24) :
    Witness G (marked G) ∧ ∀ v, active G v → degree G v = 13 := by
  constructor
  · obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
    have size := p.size
    have nq := (f.span (by omega) Q w).trans size
    have lo := floor30_strong a f w nq
    have same : Q = marked G := by
      apply equal_of_twice w.1
      unfold exc at e lo
      rw [orderJ f.free,p.exactMarks] at e
      omega
    exact same ▸ w
  have bal := debt_identity G
  rw [crossing_identity f.free,p.noCross] at bal
  have sf : shortfall G (active G) = 0 := by omega
  intro v hv
  have zero := Weighted27.Ramsey.pointwise_zero (f := fun u => keep (active G u)
    (13 - (degree G u : Int))) (by
      intro i
      have := degree_le f.free f.cap i
      unfold keep; split <;> omega) sf v
  rw [keep,if_pos hv] at zero
  omega

end Erdos151.Order67.Master
