import order67_lean.master.LateReversals
import order67_lean.lower33.Lower33

/-! Strict triangle rank for small excess. In a square assignment,
the switch and drop budgets give two opposite bounds on the number
of stars with two cycles. Eliminating this count gives 69 n ≤ 62 E. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 Floor125 Floor125.Switch
variable {Q : Host}

theorem rank_equality_budget (k : K4Free Q) (m : Minimal Q)
    (top : ∀ x, degree Q x ≤ 12) (eq : triangles Q = edges Q) :
    69 * (order Q : Int) ≤ 62 * exc Q := by
  obtain ⟨start,fit⟩ := assignment m eq
  have odd : ∀ a, Fits Q a → OddCycles Q a := fun _ f =>
    odd_cycles (no_alternation m f.1 f.2.1 f.2.2)
  obtain ⟨two,stars⟩ := reversals k top odd
  obtain ⟨a,fa,least⟩ := minimise (fun d => count (two d)) (Fits Q) start fit
  obtain ⟨c,h⟩ := stars a fa least
  have lo : MinEight Q := fun _ hv => WitnessCore.minimum_degree k m hv
  have b₁ := total_le fun x => (budget h k odd fa lo top x).1
  have b₂ := total_le fun x => (budget h k odd fa lo top x).2.1
  have b₃ := total_le fun x => (budget h k odd fa lo top x).2.2.1
  have b₄ := total_le fun x => (budget h k odd fa lo top x).2.2.2
  have eta (R : Coordinates) : total (fun x => row R x) = massOf R := rfl
  simp only [heavy,total_add,total_sub,total_mul,eta,bit,indicator,sum_weight,
    twice_edges] at b₁ b₂ b₃ b₄
  have ch := charges h
  have dr := drops_le_gains h least
  unfold exc
  rw [twice_edges]
  unfold order at *
  omega

theorem strict_rank_of_excess (k : K4Free Q) (m : Minimal Q)
    (top : ∀ x, degree Q x ≤ 12) (small : 62 * exc Q < 69 * (order Q : Int)) :
    3 * twice Q + 6 ≤ sixT Q := by
  have le := (rank_iff Q).mp (triangle_rank m)
  have ne : triangles Q ≠ edges Q := fun eq =>
    Int.not_lt_of_ge (rank_equality_budget k m top eq) small
  rw [twice_edges,triangle_count]
  omega

theorem strict_rank38 (k : K4Free Q) (m : Minimal Q) (top : ∀ x, degree Q x ≤ 12)
    (n : 28 ≤ order Q) (e : exc Q ≤ 30) : 3 * twice Q + 6 ≤ sixT Q :=
  strict_rank_of_excess k m top (by omega)

#print axioms strict_rank38
end Erdos151.Order67.Master
