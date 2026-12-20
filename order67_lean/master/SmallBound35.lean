import order67_lean.master.SmallGeometry35

/-! Convert each checked price into a descent in the ambient width.
Every bare edge contributes to its two endpoints in the same assignment. -/
namespace Erdos151.Order67.Master.Small35
open Reduction Exterior41 LowerPrices
open scoped Classical
noncomputable section

variable {k : Nat} {G : Host} {q : Price}

theorem find_row (h : covers q = true) {d b p : Nat} (s : shape d b p) :
    ∃ v ∈ q.rows, v.d = d ∧ v.b = b ∧ v.p = p := by
  obtain ⟨le,top,kind⟩ := s
  have e := List.all_eq_true.mp (List.all_eq_true.mp h b
    (List.mem_range.mpr (by omega))) p (List.mem_range.mpr (by omega))
  have got : hasRow q d b p = true := by
    split at kind
    · rename_i small
      rw [if_pos small] at e
      have here := List.all_eq_true.mp e (d-6) (List.mem_range.mpr (by omega))
      rwa [show 6+(d-6) = d by omega] at here
    · rename_i large
      rw [if_neg large,Bool.or_eq_true] at e
      rcases kind with ⟨rfl,bound⟩
      exact e.resolve_left (by simp only [decide_eq_true_eq]; omega)
  obtain ⟨v,mem,eq⟩ := List.any_eq_true.mp got
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  exact ⟨v,mem,eq.1.1,eq.1.2,eq.2⟩

structure Assignment (G : Host) (q : Price) where
  row : V → Row
  mem : ∀ x, row x ∈ q.rows
  deg : ∀ x, (row x).d = degree G x
  bare : ∀ x, (row x).b = Reduction.bareDegree G x
  ltH : ∀ x, (row x).p = low G x

def assign (m : Model G k) (h : covers q = true) : Assignment G q :=
  let f := fun v => find_row h (m.typeOf v)
  ⟨fun v => (f v).choose,fun v => (f v).choose_spec.1,
    fun v => (f v).choose_spec.2.1,fun v => (f v).choose_spec.2.2.1,
    fun v => (f v).choose_spec.2.2.2⟩

theorem toll (G : Host) (v : V) (hy lo : Int) :
    neighbours (Selection.bareNet G) (fun u => if 6 ≤ Reduction.bareDegree G u then hy else lo) v =
      ((Reduction.bareDegree G v : Int) - low G v) * hy + (low G v : Int) * lo := by
  let B := Selection.bareNet G
  have split := partition_degree B (high G) v
  change Selection.t G v + into B (complement (high G)) v = Reduction.bareDegree G v at split
  have e : neighbours B (fun u => if 6 ≤ Reduction.bareDegree G u then hy else lo) v =
      Exterior41.total (fun u => keep (high G u ∧ B.adj v u) hy +
        keep (complement (high G) u ∧ B.adj v u) lo) := by
    apply total_congr
    intro u
    unfold complement high keep
    by_cases h : 6 ≤ Reduction.bareDegree G u <;> by_cases t : B.adj v u <;> simp [h,t]
  rw [e,total_add,total_keep,total_keep]
  change (Selection.t G v : Int) * hy + (into B (complement (high G)) v : Int) * lo = _
  unfold low
  rw [show Reduction.bareDegree G v - Selection.t G v = into B (complement (high G)) v by omega,
      show (Reduction.bareDegree G v : Int) - into B (complement (high G)) v = Selection.t G v by omega]

theorem arc_total (a : Assignment G q) (x : V) :
    neighbours (Selection.bareNet G) (fun y => arc (a.row x) (a.row y)) x =
    (a.row x).clip * neighbours (Selection.bareNet G) (fun y => charge (Reduction.bareDegree G x) (low G y)) x -
      (a.row x).sh * (2 * neighbours (Selection.bareNet G) (weight G) x) -
      (((Reduction.bareDegree G x : Int) - low G x) * (a.row x).toY + (low G x : Int) * (a.row x).toL) -
        (a.row x).slope * (76 * neighbours (Selection.bareNet G) (weight G) x +
          24 * neighbours (Selection.bareNet G) (debit G) x) := by
  rw [← toll,← neighbours_mul,← neighbours_mul,← neighbours_mul,
    ← neighbours_mul,← neighbours_mul,← neighbours_add,← neighbours_mul]
  simp only [arc,a.ltH,a.bare,a.deg]
  unfold neighbours
  rw [← total_sub,← total_sub,← total_sub]
  apply total_congr
  intro y
  unfold weight debit keep
  split <;> simp

theorem arcs (a : Assignment G q)
    (edges : ∀ u ∈ q.rows, ∀ v ∈ q.rows, arc u v + arc v u ≤ 0) :
    Exterior41.total (fun x =>
      neighbours (Selection.bareNet G) (fun y => arc (a.row x) (a.row y)) x) ≤ 0 := by
  let B := Selection.bareNet G
  let z := fun x y => keep (B.adj x y) (arc (a.row x) (a.row y))
  have e : Exterior41.total (fun x => Exterior41.total (z x)) +
      Exterior41.total (fun y => Exterior41.total (fun x => z x y)) ≤ 0 := by
    rw [← total_add,← total_zero]
    apply Exterior41.total_le
    intro i
    rw [← total_add,← total_zero]
    apply Exterior41.total_le
    intro j
    have eq : B.adj j i ↔ B.adj i j := ⟨fun t => B.symm t, fun t => B.symm t⟩
    simp only [z,eq,keep]
    split
    all_goals first | exact edges _ (a.mem i) _ (a.mem j) | omega
  rw [← transpose z] at e
  change Exterior41.total (fun x => Exterior41.total (z x)) ≤ 0
  omega

end
end Erdos151.Order67.Master.Small35
