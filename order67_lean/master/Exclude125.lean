import order67_lean.master.Near125
import order67_lean.master.StarLarge125
import order67_lean.master.StrictRank38
import order67_lean.master.Thirteen29

/-! The strict triangle surplus pays the final price at order 28.
The two orientations of an edge have opposite charges and the
triangle term occurs six times per triangle. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
variable {G Q : Host}

namespace Price125

private theorem swap (Q : Host) (x y : V) : rate Q x y + rate Q y x = 0 := by
  unfold rate
  rw [joint_swap Q y x,joint_swap Q y x,joint_swap Q y x]
  unfold bill
  (repeat' split) <;> omega

theorem cancel (Q : Host) : total (fun x => neighbours Q (rate Q x) x) = 0 := by
  let t (x y : V) := keep (Q.adj x y) (rate Q x y)
  have zero : total (fun x => total (t x)) + total (fun y => total fun x => t x y) = 0 := by
    rw [← total_add,← total_zero]
    apply total_congr
    intro v
    rw [← total_add,← total_zero]
    apply total_congr
    intro w
    by_cases e : Q.adj v w
    · simpa [t,keep,e,Q.symm e] using swap Q v w
    have n : ¬ Q.adj w v := fun f => e (Q.symm f)
    simp [t,keep,e,n]
  rw [← transpose t] at zero
  change total (fun x => total (t x)) = 0
  omega

theorem exclude (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 28) (e : exc Q ≤ 26)
    (small : ∀ x, support Q x → degree Q x ≤ 9 →
      A - B*((degree Q x : Int)-8) ≤ neighbours Q (rate Q x) x +
        tri*(linkPairs Q x - 3*(degree Q x:Int))) : False := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have top := twelve28 a f w n (by omega)
  have M : edges Q ≤ 125 := by
    unfold exc at e
    rw [twice_edges] at e
    omega
  have localBound (x : V) : keep (support Q x) A - B*weight Q x ≤
      neighbours Q (rate Q x) x + tri*(linkPairs Q x - 3*(degree Q x:Int)) := by
    by_cases sx : support Q x
    · rw [weight,keep,if_pos sx,keep,if_pos sx]
      by_cases d : degree Q x ≤ 9
      · simpa using small x sx d
      have dx : 10 ≤ degree Q x := by omega
      have big := paid dx (top x) (count_degree k w.2 top x)
        (profile a k w.2 M top dx) (near_le a k w.2 M top dx)
      simpa using le_trans big (large k w.2 x top dx)
    have no (y) : ¬ Q.adj x y := fun b => sx ⟨y,b⟩
    rw [link_into]
    simp [keep,sx,weight,isolated sx,neighbours,no]
  have sum := total_le localBound
  rw [total_sub,total_keep,total_mul,sum_weight,total_add,cancel,total_mul,total_sub,
    total_mul,sum_degree] at sum
  change (order Q : Int)*A - B*exc Q ≤ 0 + tri*(sixT Q - 3*twice Q) at sum
  have := strict_rank38 k w.2 top (by omega) (by omega)
  unfold A B tri at sum
  omega

end Price125
end Erdos151.Order67.Master
