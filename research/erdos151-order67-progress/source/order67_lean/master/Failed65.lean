import order67_lean.master.Local

/-! A single failed start with at most ten neighbours already forces
sixty-five edges in the whole remainder outside the closed star. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
variable {Q : Host}

theorem failed65 (a : Local) (k : K4Free Q) (m : Minimal Q) {x v : V}
    (e : Q.adj x v) (top : degree Q v ≤ 10)
    (fail : ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x v)) :
    65 ≤ edges (cut Q (PathRank.residual Q x)) := by
  have sub : Sub (cut Q (PathRank.residual Q x)) (minus Q v) :=
    fun _ _ h => ⟨h.1,fun b => h.2.1.2.2 (b.symm ▸ e),fun b => h.2.2.2.2 (b.symm ▸ e)⟩
  have tf : NoTriangle (cut Q (PathRank.residual Q x)) (prescribed Q x v) :=
    fun i j l b c t tri => k v i j l b.1 c.1 t.1 (tri.mono (cut_sub ..))
  have nine : count (prescribed Q x v) ≤ 9 := by
    have b : count (prescribed Q x v) + count (fun i => i = x) ≤ degree Q v :=
      count_disjoint_le (fun _ h => h.1) (fun _ eq => eq.symm ▸ Q.symm e)
        (fun _ h => h.2.1)
    rw [count_singleton] at b
    omega
  have p := Failure.prescription a.positions a.stars (k.mono (cut_sub ..))
    ((unrestricted m e).mono sub) tf nine fail
  rw [twice_edges] at p
  omega

end Erdos151.Order67.Master.SmallStar
