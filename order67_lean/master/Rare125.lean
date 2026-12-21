import order67_lean.master.Accept124
import order67_lean.master.Span125
import order67_lean.master.Start22
import order67_lean.master.Thirteen29

/-! Deleting the first vertex of the exceptional nine-link leaves a
bipartite graph. Its two sides are encoded by the low nine bits of 30.
Every other neighbour then drops after losing one link neighbour. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 PathRank Lower33
open scoped Classical
open private remainder_edges from order67_lean.master.StarRemainder20
open private full add_safe from order67_lean.master.Start20
open private NineStart.eliminate from order67_lean.master.Start22
open private Price124.one_false from order67_lean.master.Accept124
variable {G Q : Host} {x : V} {g : Group} {m : Nat}

private def sample : Group := ⟨[216,480,480,289,289,30,7,7,30],[],[]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked :
    sample.ordered = 32 ∧ ∃ i : Fin sample.rows.length,
      NineStart.weak sample i 30 = true ∧ NineStart.close sample 0 (0 ||| (2 ^ i.val)) 9 = true := by
  refine ⟨?_,⟨0,by decide⟩,?_⟩ <;> decide +kernel

private theorem matches_sample (rows : g.rows = sample.rows) :
    g.ordered = 32 ∧ ∃ i : Fin g.rows.length,
      NineStart.weak g i 30 = true ∧ NineStart.close g 0 (0 ||| (2 ^ i.val)) 9 = true := by
  rcases g with ⟨r,p,h⟩
  change r = sample.rows at rows
  subst r
  exact checked

theorem rare_false (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28)
    (e : exc Q ≤ 26) (c : Chart Q x g m) (u : Price124.Vec g)
    (hi : ∀ i, degree Q (c.f i) ≤ 8+u i) (ok : rare g m u = true) : False := by
  simp only [rare,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_finRange,
    forall_const,decide_eq_true_eq] at ok
  obtain ⟨⟨rows,rfl⟩,small⟩ := ok
  obtain ⟨pay,i,weak,run⟩ := matches_sample (g := g) rows
  have d : degree Q x = 9 := c.size.symm.trans (by rw [rows]; rfl)
  have k := f.free.mono (w.1.trans (marked_sub G))
  have ceil (j : Fin g.rows.length) :
      degree Q (c.f j) ≤ 9 + (Nat.testBit 0 j.val).toNat := by
    have := hi j
    have := small j
    omega
  have fail : ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x (c.f i)) := by
    apply NineStart.forced k w.2 (c.adj i)
    · intro H sub p sx
      exact p.strong (v := x) ⟨sx,fun h => h.2.1 rfl⟩ (NineStart.split_after d c weak sub)
    intro S sub big
    apply NineStart.eliminate d c ceil S (fun y sy => (sub y sy).1) big _ _ _ run
    apply add_safe _ i (fun h => (sub _ h).2.1 rfl)
    intro j h
    simp at h
  have cost : (degree Q x : Int)*9 ≤ neighbours Q (fun y => degree Q y) x := by
    unfold degree neighbours
    rw [← total_keep]
    apply Exterior41.total_le
    intro y
    by_cases xy : Q.adj x y
    · obtain ⟨j,rfl⟩ := c.onto _ xy
      have t := (c.heavy j).mp (full d c j)
      unfold degree at t
      simp only [keep,if_pos xy]
      omega
    simp [keep,xy]
  have top := twelve28 a f w n (by omega)
  apply Price124.one_false a k w.2 (c.adj i) top fail
  rw [c.ordered_transfer] at pay
  have := remainder_edges Q x
  unfold exc at e
  omega

end Erdos151.Order67.Master.Price125
