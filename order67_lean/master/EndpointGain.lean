import order67_lean.master.PathShort
import Batteries.Tactic.OpenPrivate

/-! At a path endpoint the prescribed spoke is in a triangle and
pays no free-spoke fee. A linear upper bound on the fee therefore
saves at least 66 units at link sizes six and seven. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank LowerDensity
open scoped Classical
open private joint_same cost bill flow path_gain outside_estimate nonneg_cost
  from order67_lean.master.PathTransfer
variable {Q H M : Host} {v x y z w : V}

def rebate (d : Int) : Int := if d = 6 ∨ d = 7 then 66 else 0

private theorem triangle_at {v' : V} (p : PathCore Q H v x y z) (hw : pathSet x y z w)
    (ht : pathSet x y z v') (e : H.adj w v') : 1 ≤ into H (H.adj w) v' := by
  have h : Common H w v' := by
    obtain ⟨⟨a,u,t⟩,⟨b,i,j⟩⟩ := p.triangles
    rcases hw with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl
    all_goals first | exact ⟨a,u,t⟩ | exact ⟨a,t,u⟩ | exact ⟨b,i,j⟩ | exact ⟨b,j,i⟩ |
      exact (H.loopless _ e).elim | exact (p.xz e).elim | exact (p.xz (H.symm e)).elim
  obtain ⟨t,a,b⟩ := h
  rw [← count_singleton t]
  exact count_mono fun j h => h.symm ▸ ⟨H.symm a,H.symm b⟩

private theorem path_line (p : PathCore Q H v x y z)
    (s : PathExtension H M (pathSet x y z)) (hw : pathSet x y z w) :
    78 * (degree (cut H (pathSet x y z)) w : Int) - 12 * degree H w -
      66 * linkPairs H w ≤ bill H M (pathSet x y z) w := by
  let X := pathSet x y z
  have sum : neighbours H (fun i => keep (X i) 78) w =
      (degree (cut H X) w : Int) * 78 := by
    unfold neighbours degree
    rw [← total_keep]
    apply total_congr
    intro i
    change keep (H.adj w i) (keep (X i) 78) = keep (H.adj w i ∧ X w ∧ X i) 78
    by_cases h : H.adj w i <;> simp [keep,h,show X w from hw]
  have bd : neighbours H (fun i => keep (X i) 78 + (-12) + (-66) * (into H (H.adj w) i : Int)) w ≤ bill H M X w := by
    apply neighbours_le
    intro t e
    by_cases xt : X t
    · have := triangle_at p hw xt e
      simp [flow,keep,show X w from hw,xt]
      omega
    have fee : tenFee M (fun _ => False) w t ≤ 12 + 66 * (into H (H.adj w) t : Int) := by
      unfold tenFee
      rw [joint_same (i := w) (j := t) s ⟨_,e⟩ ⟨_,H.symm e⟩ (.inr xt)]
      unfold tenPrice
      split <;> omega
    have pos := (tenFee_bounds M (fun _ => False) w t).1
    by_cases a : outsideLight M (fun _ => False) w <;>
      by_cases b : outsideLight M (fun _ => False) t <;>
        simp [flow,keep,xt,tenSigned,a,b] <;> omega
  rw [neighbours_add,neighbours_add,neighbours_const,sum,neighbours_mul,← link_into] at bd
  unfold X at bd
  omega

def sharpGain (d i : Int) : Int := gain d i - if i = 1 then rebate d else 0

private theorem path_sharp (p : PathCore Q H v x y z) (k : K4Free H)
    (q : K4Free Q) (s : PathExtension H M (pathSet x y z)) (hw : pathSet x y z w) :
    cost H M (pathSet x y z) w ≤ sharpGain (degree H w) (degree (cut H (pathSet x y z)) w) := by
  have old := path_gain p k q s hw
  unfold sharpGain rebate
  split
  · rename_i i
    split
    · rename_i d
      have b := path_line p s hw
      have m := link_mantel k w
      rw [i] at b ⊢
      unfold cost gain
      rcases d with h | h <;> rw [h] at m b ⊢ <;> rw [i] <;> simp only [Int.reduceEq,if_false,false_and] <;> omega
    omega
  omega
theorem extension_sharp (p : PathCore Q H v x y z) (k : K4Free Q)
    (s : PathExtension H M (pathSet x y z)) (tests : PriceTests M)
    (cap : ∀ i, degree H i ≤ 13) :
    1524 * outsideExcess H (pathSet x y z) ≥
      760 * (count (outsideSet H (pathSet x y z)) : Int) -
        (sharpGain (degree H x) 1 + sharpGain (degree H y) 2 + sharpGain (degree H z) 1) := by
  let X := pathSet x y z
  have low : 0 ≤ Exterior41.total (cost H M X) := nonneg_cost M p
  have upper : Exterior41.total (cost H M X) ≤ Exterior41.total (fun i =>
      1524 * keep (¬ X i) (weight H i) - 760 * keep (outsideSet H X i) 1 +
        keep (X i) (sharpGain (degree H i) (degree (cut H X) i))) := by
    apply total_le
    intro i
    by_cases h : X i
    · simpa [keep,outsideSet,h] using path_sharp p (k.mono p.subQ) k s h
    by_cases hi : support H i
    · simpa [keep,outsideSet,h,hi] using outside_estimate s tests hi h (cap i)
    have nil (j) : ¬ H.adj i j := fun e => hi ⟨_,e⟩
    have nil' (j) : degree (cut H (H.adj i)) j = 0 := count_empty fun _ e => nil j e.2.1
    have nil'' : degree (cut H X) i = 0 := count_empty fun j e => nil j e.1
    simp [cost,linkPairs,← sum_degree,nil',nil'',outsideSet,weight,bill,neighbours,keep,nil,h,hi,isolated hi]
  rw [total_add,total_sub,total_mul,total_mul,indicator] at upper
  unfold X at upper low
  obtain ⟨a,b,c⟩ := p.cut_degrees
  rw [p.total_path,a,b,c] at upper
  unfold outsideExcess
  simp only [show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl] at upper
  omega

end Erdos151.Order67.Master
