import order67_lean.master.MixedBound

/-! A single width descent. Each vertex is charged against a deletion
bound and a private-contact bound, using nonnegative multipliers. The
oriented edge terms have nonpositive total by the two-way check. -/
namespace Erdos151.Order67.Master.MixedPrice
open Reduction Exterior41 LowerPrices
open scoped Classical
noncomputable section
variable {G : Host} {q : Price}

theorem local_step (m : Model G) (a : Assignment G q)
    (ub : Selection.width G ≤ q.top) (v : V) (hv : valid q (a.row v)) :
    q.scale * weight G v ≤ rhs q (a.row v) +
      neighbours (Selection.bareNet G) (fun y => arc (a.row v) (a.row y)) v := by
  obtain ⟨sh,clip,small,small',bill⟩ := hv
  have h : (a.row v).sh * (2 * neighbours (Selection.bareNet G) (weight G) v) ≤
      (a.row v).sh * (q.top - floor (degree G v) (low G v)) := by
    by_cases y : high G v
    · exact Int.mul_le_mul_of_nonneg_left (by have := m.root v y; omega) sh
    rw [small (by rw [a.bare]; unfold high at y; omega),Int.zero_mul,Int.zero_mul]
  have c : (a.row v).clip * demand (Reduction.bareDegree G v) (low G v) ≤
      (a.row v).clip * neighbours (Selection.bareNet G)
        (fun u => charge (Reduction.bareDegree G v) (low G u)) v := by
    by_cases big : 11 ≤ Reduction.bareDegree G v
    · exact Int.mul_le_mul_of_nonneg_left (m.privateRow v big) clip
    rw [small' (by rw [a.bare]; omega),Int.zero_mul,Int.zero_mul]
  rw [arc_total]
  unfold cost at bill
  rw [a.deg,a.bare,a.ltH] at bill
  change q.scale * ((degree G v : Int) + Reduction.bareDegree G v) ≤ _
  omega

theorem rhs_sum (m : Model G) (a : Assignment G q) :
    Exterior41.total (fun v => rhs q (a.row v)) =
      q.high * 34 + q.live * 32 + q.lone + q.debt * 23 := by
  have e (v : V) : rhs q (a.row v) = keep (high G v) q.high + keep (active G v) q.live +
      keep (Selection.inactive G v) q.lone +
      q.debt * keep (active G v) (5 - (Reduction.bareDegree G v : Int)) := by
    simp only [rhs,a.bare,a.deg,Selection.inactive,m.live,high,keep]
    by_cases y : 6 ≤ Reduction.bareDegree G v <;>
      by_cases d : degree G v = 13 <;> simp [y,d]
  have hi : count (high G) = 34 := m.hi
  have sz : count (active G) = 32 := m.size
  rw [total_congr e,total_add,total_add,total_add,total_mul,← debt_eq,
      total_keep,total_keep,total_keep,hi,sz,m.card,m.debt]
  omega

theorem step (m : Model G) (q : Price) (ok : check q = true) (md : q.goal % 4 = 0)
    (ub : Selection.width G ≤ q.top) : Selection.width G ≤ q.goal := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨cov,verts⟩,edges⟩,sc,gap⟩ := ok
  let a := assign m cov
  have bill := Exterior41.total_le (fun v => local_step m a ub v (verts _ (a.mem v)))
  rw [total_mul,total_add,rhs_sum m a] at bill
  change q.scale * Selection.width G ≤ _ at bill
  have := arcs a edges
  apply Classical.byContradiction
  intro no
  have md' := m.mod4
  have := Int.mul_le_mul_of_nonneg_left (show q.goal + 4 ≤ Selection.width G by omega)
    (Int.le_of_lt sc)
  omega

end
end Erdos151.Order67.Master.MixedPrice
