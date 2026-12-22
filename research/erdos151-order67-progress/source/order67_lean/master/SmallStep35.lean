import order67_lean.master.SmallBound35

/-! A single width descent. Each vertex is charged against a deletion
bound and a private-contact bound, using nonnegative multipliers. The
oriented edge terms have nonpositive total by the two-way check. -/
namespace Erdos151.Order67.Master.Small35
open Reduction Exterior41 LowerPrices
open scoped Classical
noncomputable section
variable {k : Nat} {G : Host} {q : Price}

theorem local_step (m : Model G k) (a : Assignment G q)
    (ub : Selection.width G ≤ q.top) (v : V) (hv : valid k q (a.row v)) :
    q.scale * weight G v ≤ rhs q (a.row v) +
      neighbours (Selection.bareNet G) (fun y => arc (a.row v) (a.row y)) v := by
  obtain ⟨sh,clip,small,small',slope,bill⟩ := hv
  have h : (a.row v).sh * (2 * neighbours (Selection.bareNet G) (weight G) v) ≤
      (a.row v).sh * (q.top - floor k (degree G v) (low G v)) := by
    by_cases y : high G v
    · exact Int.mul_le_mul_of_nonneg_left (by have := m.root v y; omega) sh
    rw [(small (by rw [a.bare]; unfold high at y; omega)).1,Int.zero_mul,Int.zero_mul]
  have c : (a.row v).clip * demand (Reduction.bareDegree G v) (low G v) ≤
      (a.row v).clip * neighbours (Selection.bareNet G)
        (fun u => charge (Reduction.bareDegree G v) (low G u)) v := by
    by_cases big : 11 ≤ Reduction.bareDegree G v
    · exact Int.mul_le_mul_of_nonneg_left (m.privateRow v big) clip
    rw [small' (by rw [a.bare]; omega),Int.zero_mul,Int.zero_mul]
  have z : (a.row v).slope * (76 * neighbours (Selection.bareNet G) (weight G) v +
      24 * neighbours (Selection.bareNet G) (debit G) v) ≤
      (a.row v).slope * delta q.top (low G v) := by
    rcases slope with zero|⟨nn,at12,hit⟩
    · rw [zero,Int.zero_mul,Int.zero_mul]
    rw [a.bare] at at12
    rw [a.ltH] at hit
    have := m.slope v at12 hit
    apply Int.mul_le_mul_of_nonneg_left _ nn
    unfold delta at this ⊢
    omega
  rw [arc_total]
  unfold cost at bill
  rw [a.deg,a.bare,a.ltH] at bill
  change q.scale * ((degree G v : Int) + Reduction.bareDegree G v) ≤ _
  omega

theorem rhs_sum (m : Model G k) (a : Assignment G q) (qd : q.debt ≤ 0) (ql : q.lone ≤ 0) :
    Exterior41.total (fun v => rhs q (a.row v)) ≤
      q.high * 35 + q.live * 32 + q.lone + q.debt * minDebt k := by
  have e (v : V) : rhs q (a.row v) = keep (high G v) (q.high-q.live) + q.live +
      q.debt * missingBare G v + q.lone * missingDegree G v := by
    simp only [rhs,a.bare,a.deg,missingBare,missingDegree,high,keep]
    by_cases y : 6 ≤ Reduction.bareDegree G v <;> simp [y]
  have hi : count (high G) = 35 := m.hi
  have base : Exterior41.total (fun _ => q.live) = 67 * q.live := by
    simpa [keep,count_all] using total_keep (fun _ => True) q.live
  have d := Int.mul_le_mul_of_nonneg_left m.debt (show 0 ≤ -q.debt by omega)
  have l := Int.mul_le_mul_of_nonneg_left m.drop (show 0 ≤ -q.lone by omega)
  rw [Int.neg_mul,Int.neg_mul] at d l
  rw [total_congr e,total_add,total_add,total_add,total_mul,total_mul,total_keep,hi,base]
  omega

theorem step (m : Model G k) (q : Price) (ok : check k q = true) (md : q.goal % 2 = 0)
    (ub : Selection.width G ≤ q.top) : Selection.width G ≤ q.goal := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ok
  obtain ⟨⟨⟨cov,verts⟩,half⟩,sc,qd,ql,gap⟩ := ok
  let a := assign m cov
  have edges (v : Row) (vok : v ∈ q.rows) (u : Row) (uok : u ∈ q.rows) :
      arc v u + arc u v ≤ 0 := by
    by_cases vlow : v.b < 6
    · by_cases ulow : u.b < 6
      · obtain ⟨_,_,sv,cv,zv,_⟩ := verts v vok
        obtain ⟨_,_,su,cu,zu,_⟩ := verts u uok
        simp [arc,zv.resolve_right (by omega),zu.resolve_right (by omega),(sv vlow).1,(sv vlow).2,(su ulow).1,(su ulow).2,
          cv (by omega),cu (by omega),Nat.not_le_of_lt vlow,Nat.not_le_of_lt ulow]
      rw [Int.add_comm]
      exact (half u uok).resolve_left ulow v vok
    exact (half v vok).resolve_left vlow u uok
  have bill := Exterior41.total_le (fun v => local_step m a ub v (verts _ (a.mem v)))
  rw [total_mul,total_add] at bill
  change q.scale * Selection.width G ≤ _ at bill
  have := arcs a edges
  have := rhs_sum m a qd ql
  apply Classical.byContradiction
  intro no
  have md' := (Selection.width_even G).2
  have := Int.mul_le_mul_of_nonneg_left (show q.goal + 2 ≤ Selection.width G by omega)
    (Int.le_of_lt sc)
  omega

end
end Erdos151.Order67.Master.Small35
