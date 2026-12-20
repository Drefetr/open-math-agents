import order67_lean.master.OmitLoss
import order67_lean.master.Spend34

/-! Bounds on the number of edges after removing a pure high root and
its neighbours. For every discarded active vertex of marked degree h,
the link surplus is at most both 24 and 4h − 27. Summing these two
inequalities controls the remaining edge count. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33 LiveDeletion
open scoped Classical
local notation "sumV" => Exterior41.total
variable {G : Host} {x : V}

theorem ksum (G : Host) :
    sumV (fun v => linkEdges (marked G) v - degree (marked G) v) =
      edges (marked G) + 3 * (triangles (marked G) - edges (marked G)) := by
  have link (v : V) : linkPairs (marked G) v = 2 * linkEdges (marked G) v := twice_edges _
  have total := triangle_count (marked G)
  rw [sixT,total_congr link,total_mul] at total
  rw [total_sub,sum_degree,twice_edges]
  omega

/-- Each lost edge has a unique discarded endpoint. -/
theorem omit_edge_drop34 (allMarks : J G = marked G) (root : ¬ active G x) :
    edges (inherited G (highExterior G x)) +
      sumV (fun v => keep (active G v ∧ Reduction.Bare G x v)
        (degree (marked G) v : Int)) = edges (marked G) := by
  have off (v : V) : ¬ (marked G).adj x v := by
    rw [← allMarks]
    exact fun h => root h.2.1
  have touch {v : V} (out : ¬ highExterior G x v) (a : active G v) : Reduction.Bare G x v := by
    have vx : v ≠ x := fun h => root (h ▸ a)
    have e : G.adj x v := Classical.byContradiction fun n => out ⟨trivial,vx,n⟩
    exact ⟨e,fun h => off v ⟨e,h⟩⟩
  have ind : ∀ i j, ¬ highExterior G x i → ¬ highExterior G x j → ¬ (J G).adj i j := by
    intro i j u v e
    exact (touch u e.2.1).2 ⟨j,G.symm (touch v e.2.2).1,G.symm e.1.1⟩
  have eq : inherited G (highExterior G x) = cut (J G) (highExterior G x) := by
    rw [allMarks]
    rfl
  rw [eq,← allMarks]
  refine Eq.trans ?_ (independent_edge_loss ind)
  apply congrArg (edges (cut (J G) (highExterior G x)) + ·)
  apply total_congr
  intro v
  by_cases a : active G v
  · have iff : ¬ highExterior G x v ↔ active G v ∧ Reduction.Bare G x v :=
      ⟨fun n => ⟨a,touch n a⟩, fun t n => n.2.2 t.2.1⟩
    rw [iff]
  · have ds : ¬ support (J G) v := fun ⟨_,h⟩ => a h.2.1
    simp [keep,isolated ds]

theorem omit_triangle_drop34 (allMarks : J G = marked G) (root : ¬ active G x) :
    triangles (inherited G (highExterior G x)) +
      sumV (fun v => keep (active G v ∧ Reduction.Bare G x v)
        (linkEdges (marked G) v)) = triangles (marked G) := by
  have diff := omit_loss allMarks root
  have edge := omit_edge_drop34 allMarks root
  have eq : sumV (fun v => keep (active G v ∧ Reduction.Bare G x v)
      (linkEdges (marked G) v - degree (marked G) v)) =
      sumV (fun v => keep (active G v ∧ Reduction.Bare G x v) (linkEdges (marked G) v)) -
      sumV (fun v => keep (active G v ∧ Reduction.Bare G x v)
        (degree (marked G) v : Int)) := by
    rw [← total_sub]
    apply total_congr
    intro v
    by_cases a : active G v ∧ Reduction.Bare G x v <;> simp [keep,a]
  rw [allMarks,eq] at diff
  omega

private theorem link_affine {h : Nat} (lo : 8 ≤ h) (hi : h ≤ 13) {l : Int}
    (lim : l ≤ ((h : Int) - 1)^2 / 4 + 1) :
    l - h ≤ 24 ∧ l - h ≤ 4 * (h : Int) - 27 := by
  have test : (List.range 6).all (fun i =>
      let d : Int := 8 + (i : Int)
      let c := (d-1)^2 / 4 + 1 - d
      decide (c ≤ 24 ∧ c ≤ 4*d-27)) = true := by decide +kernel
  have b := of_decide_eq_true (List.all_eq_true.mp test (h-8) (List.mem_range.mpr (by omega)))
  rw [show 8 + ((h-8 : Nat) : Int) = h by omega] at b
  omega


theorem omit_k (f : Facts G) (p : Spend34.Exterior G) (hx : high G x) :
    edges (inherited G (highExterior G x)) - triangles (inherited G (highExterior G x)) =
      neighbours (Selection.bareNet G)
        (fun y => linkEdges (marked G) y - (degree (marked G) y : Int)) x -
      (triangles (marked G) - edges (marked G)) := by
  have off : ¬ active G x := fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hx
  have eq := omit_loss p.exactMarks off
  rw [p.exactMarks] at eq
  have same : neighbours (Selection.bareNet G)
        (fun y => linkEdges (marked G) y - (degree (marked G) y : Int)) x =
      sumV (fun v => keep (active G v ∧ Reduction.Bare G x v)
        (linkEdges (marked G) v - degree (marked G) v)) := by
    apply total_congr
    intro v
    by_cases a : active G v
    · simp only [a,true_and,Selection.bareNet]
    have ds : ¬ support (marked G) v := by
      rw [← p.exactMarks]
      exact fun ⟨_,h⟩ => a h.2.1
    have ts : linkEdges (marked G) v = 0 := by
      unfold linkEdges
      rw [edge_total,← total_zero]
      apply total_congr
      intro i
      rw [← total_zero]
      apply total_congr
      intro j
      have n : ¬ (cut (marked G) ((marked G).adj v)).adj i j := fun h => ds ⟨i,h.2.1⟩
      simp [keep,n]
    simp [keep,ts,isolated ds]
  omega

theorem omit_edge_caps (f : Facts G) (p : Spend34.Exterior G) (he : exc (J G) ≤ 20)
    (hx : high G x) (hr : 0 < Selection.r G x)
    (rho : 0 ≤ triangles (marked G) - edges (marked G))
    (K : ∀ v, active G v → linkEdges (marked G) v ≤
      ((degree (marked G) v : Int) - 1)^2 / 4 + 1) :
    let H := inherited G (highExterior G x)
    let M := edges H
    let n := M - triangles H
    M ≤ 134 ∧ (29 ≤ n → M ≤ 125) ∧ (37 ≤ n → M ≤ 120) := by
  let A := fun v => active G v ∧ Reduction.Bare G x v
  let h := fun v => (degree (marked G) v : Int)
  let k := fun v => linkEdges (marked G) v - h v
  have minD (v : V) (a : active G v) : 8 ≤ degree (marked G) v := by
    rw [← p.exactMarks]
    exact minJ f.free v a
  have localBound (v : V) (a : active G v) :
      k v ≤ 24 ∧ k v ≤ 4 * h v - 27 :=
    link_affine (minD v a)
      (Nat.le_trans (degree_mono (marked_sub G) v) (degree_le f.free f.cap v)) (K v a)
  have base : 8 * (count A : Int) ≤ sumV (fun v => keep (A v) (h v)) := by
    rw [← indicator,← total_mul]
    apply Exterior41.total_le
    intro v
    by_cases a : A v
    · have := minD v a.1
      simp only [keep,if_pos a,h]
      omega
    simp [keep,a]
  have linear : sumV (fun v => keep (A v) (k v)) ≤
      4 * sumV (fun v => keep (A v) (h v)) - 27 * (count A : Int) := by
    rw [← indicator,← total_mul,← total_mul,← total_sub]
    apply Exterior41.total_le
    intro v
    by_cases a : A v
    · simpa only [keep,if_pos a,Int.mul_one] using (localBound v a.1).2
    simp [keep,a]
  have crude : sumV (fun v => keep (A v) (k v)) ≤ 24 * (count A : Int) := by
    rw [← indicator,← total_mul]
    apply Exterior41.total_le
    intro v
    by_cases a : A v
    · simpa only [keep,if_pos a,Int.mul_one] using (localBound v a.1).1
    simp [keep,a]
  have top : edges (marked G) ≤ 142 := by
    unfold exc at he
    rw [orderJ f.free,p.size,p.exactMarks,twice_edges] at he
    omega
  have off : ¬ active G x := fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hx
  have edge := omit_edge_drop34 p.exactMarks off
  have diff := omit_loss p.exactMarks off
  rw [p.exactMarks] at diff
  change 0 < count A at hr
  dsimp only
  dsimp only [A,k,h] at base linear crude hr
  exact ⟨by omega,by omega,by omega⟩

end Erdos151.Order67.Master
