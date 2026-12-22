import order67_lean.master.Test124
import order67_lean.master.StarBalance28
import order67_lean.master.ClosedStar28

/-! Translate a successful closed-star leaf of the order-28 test to the
corresponding obstruction on the original vertex set. -/
namespace Erdos151.Order67.Master.Price124
open Reduction Exterior41 PathRank
open scoped Classical
open private remainder_edges transport_le from order67_lean.master.StarRemainder20
open private out_sub from order67_lean.master.StarCore20
open SmallStar
variable {Q : Host} {x : V} {g : Group} {m : Nat}

private theorem remaining (c : Chart Q x g m) (M : edges Q ≤ 124) (l : Vec g)
    (lo : ∀ i, 8+l i ≤ degree Q (c.f i)) :
    2*edges (cut Q (PathRank.residual Q x)) ≤ rem2 g l := by
  have le := transport_le c (fun i => 8+(l i:Int)) (fun y => degree Q y)
    (fun i => by have := lo i; omega)
  have eq := remainder_edges Q x
  rw [twice_edges] at eq
  unfold rem2
  rw [c.ordered_transfer]
  omega

private theorem one_false (a : Local) (k : K4Free Q) (mi : Minimal Q) {y : V}
    (e : Q.adj x y) (top : ∀ i, degree Q i ≤ 12)
    (fail : ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x y))
    (cap : 2*edges (cut Q (PathRank.residual Q x)) ≤ 128) : False := by
  have tf : NoTriangle (cut Q (PathRank.residual Q x)) (prescribed Q x y) :=
    fun b c u h j q t => k y b c u h.1 j.1 q.1 (t.mono (cut_sub ..))
  obtain ⟨K,s,r⟩ := Failure.minimise_fixed (k.mono (cut_sub Q (PathRank.residual Q x)))
    ((unrestricted mi e).mono (out_sub e)) tf fail
  have p := Failure.prescription a.positions a.stars r.four r.colour r.triangle
    (presc_size12 mi top y e) r.bad
  rw [twice_edges] at p
  have := le_edges s
  omega

set_option maxHeartbeats 800000 in
theorem accept_false (a : Local) (k : K4Free Q) (mi : Minimal Q) (n : order Q = 28)
    (M : edges Q ≤ 124) (top : ∀ i, degree Q i ≤ 12) (cov : CatalogueCover Q)
    (_d0 : 8 ≤ degree Q x) (c : Chart Q x g m) (_d : degree Q x ≤ 9) (l u : Vec g)
    (lo : ∀ i, 8+l i ≤ degree Q (c.f i)) (_hi : ∀ i, degree Q (c.f i) ≤ 8+u i)
    (fail : ∀ i, start g m u i = true → ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x (c.f i)))
    (ok : accept g m l u = true) : False := by

  simp only [accept,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.all_eq_true,List.mem_finRange,true_and,forall_const,beq_iff_eq] at ok
  rcases ok with ⟨cap,i,h⟩ | ⟨small,all⟩
  · have := remaining c M l lo
    exact one_false a k mi (c.adj i) top (fail i h) (by omega)
  have eight : degree Q x = 8 := c.size.symm.trans small
  have bound : edges Q ≤ 126 := by omega
  refine SmallStar.closed_star28 a k mi (by omega) eight (SmallStar.presc_size12 mi top)
    ?_ (SmallStar.budget_eight k mi cov eight bound) (SmallStar.eight_balance cov eight bound)
  intro y e
  obtain ⟨i,rfl⟩ := c.onto y e
  exact fail i (all i)

end Erdos151.Order67.Master.Price124
