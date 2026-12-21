import order67_lean.master.ClosedStar28
import order67_lean.master.StarRemainder20
import order67_lean.master.LinkLower

/-! Charge the edges outside a light star together with all contacts
of its eight starts. The eight spokes and the ten or more edges of
the link are unavailable for this charge. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open scoped Classical
open private neighbour_count remainder_edges from order67_lean.master.StarRemainder20
open private small_sizes from order67_lean.master.OmitLoss
variable {Q : Host} {x : V}

theorem star_budget (Q : Host) (x : V) :
    2 * (edges (cut Q (PathRank.residual Q x)) + mass Q (Q.adj x) (PathRank.residual Q x))
      + linkPairs Q x + 2*(degree Q x : Int) = twice Q := by
  have eq : neighbours Q (fun y => degree Q y) x = (degree Q x : Int) + linkPairs Q x +
      mass Q (Q.adj x) (PathRank.residual Q x) := by
    rw [link_into]
    unfold neighbours mass degree
    rw [← indicator (Q.adj x),← total_add,← total_add]
    apply total_congr
    intro i
    by_cases e : Q.adj x i
    · have paid := neighbour_count Q x i e
      have c : joint Q x i (fun _ => True) = into Q (Q.adj x) i := by
        simp only [joint,into,and_true]
      rw [c] at paid
      simp only [keep,if_pos e]
      unfold degree at paid
      omega
    simp [keep,e]
  have := remainder_edges Q x
  omega

theorem presc_size12 (m : Minimal Q) (top : ∀ i, degree Q i ≤ 12)
    (i : V) (e : Q.adj x i) : count (prescribed Q x i) ≤ 9 := by
  obtain ⟨a,b,ne,xa,ia,xb,ib⟩ := m.two_triangles e
  let R := fun y => Q.adj i y ∧ Q.adj x y
  let U := fun y => y = x ∨ R y
  have two := count_disjoint_le (U := R) (S := fun j => j = a) (T := fun j => j = b)
    (fun _ h => h.symm ▸ (show R a from ⟨ia,xa⟩)) (fun _ h => h.symm ▸ (show R b from ⟨ib,xb⟩))
    (fun _ h q => ne (h.symm.trans q))
  have three := count_disjoint_le (U := U) (S := fun j => j = x) (T := R)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun _ h q => Q.loopless x (h ▸ q.2))
  have rest := count_disjoint_le (U := Q.adj i) (S := prescribed Q x i) (T := U)
    (fun _ h => h.1) (fun _ h => h.elim (fun j => j.symm ▸ Q.symm e) (fun q => q.1))
    (fun _ h q => q.elim h.2.1 (fun p => h.2.2 p.2))
  rw [count_singleton,count_singleton] at two
  rw [count_singleton] at three
  have := top i
  unfold degree at this
  omega

theorem eight_balance (cov : CatalogueCover Q) (d : degree Q x = 8) (hi : edges Q ≤ 126) :
    edges (cut Q (PathRank.residual Q x)) + mass Q (Q.adj x) (PathRank.residual Q x) ≤ 108 := by
  have sx : support Q x := WitnessCore.support_iff_degree_pos.mpr (by omega)
  obtain ⟨g,hg,_,_,c,_⟩ := cov x sx (by omega)
  have low := List.all_eq_true.mp small_sizes g hg
  rw [omitTest,Bool.and_eq_true,decide_eq_true_eq,c.ordered_transfer] at low
  have pay := star_budget Q x
  rw [twice_edges] at pay
  omega

end Erdos151.Order67.Master.SmallStar
