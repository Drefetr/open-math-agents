import order67_lean.master.StarCommon125
import order67_lean.master.StarFlow125
import order67_lean.master.StarArcs125

/-! The bill of a large vertex is bounded in terms of its degree
profile and the number of common contacts with large neighbours. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 PathRank
open scoped Classical
variable {Q : Host}

private theorem cancellation (Q : Host) (x : V) :
    neighbours Q (fun y => keep (degree Q y = 8) (joint Q x y (fun i => degree Q i = 9))) x =
      neighbours Q (fun y => keep (degree Q y = 9) (joint Q x y (fun i => degree Q i = 8))) x :=
  directed_symm Q x _ _

private theorem arc_sum (k : K4Free Q) (m : Minimal Q)
    (x : V) (top : ∀ i, degree Q i ≤ 12) (d : 10 ≤ degree Q x) :
    (-1)*neighbours Q (rate Q x) x + (-tri)*linkPairs Q x ≤
      (counts Q x 8:Int)*eight (degree Q x) + (counts Q x 9:Int)*nine (degree Q x) +
      (counts Q x 10:Int)*(-bill (degree Q x) 10 0 0 0) +
      (counts Q x 11:Int)*(-bill (degree Q x) 11 0 0 0) +
      (counts Q x 12:Int)*(-bill (degree Q x) 12 0 0 0) +
      v (degree Q x)*near Q x + (-tri)*near Q x +
      (if degree Q x = 10 then 501 else 0) * neighbours Q (fun y => keep (degree Q y = 8)
        (lf (joint Q x y (fun i => degree Q i = 8)) (joint Q x y (fun i => 9 ≤ degree Q i)))) x +
      bump (degree Q x) * neighbours Q (fun y => keep (degree Q y = 8)
        (lf (joint Q x y (fun i => degree Q i = 8)) (joint Q x y (fun i => 10 ≤ degree Q i)))) x +
      (if degree Q x = 10 then 1276 else 0) *
        directed Q x (fun i => degree Q i = 9) (fun i => degree Q i = 9) := by
  have pt (y : V) (e : Q.adj x y) :
      (-1)*rate Q x y + (-tri)*(joint Q x y (fun _ => True):Int) ≤
        arc (degree Q x) (degree Q y) (joint Q x y (fun i => degree Q i = 8))
          (joint Q x y (fun i => degree Q i = 9)) (joint Q x y (fun i => 10 ≤ degree Q i))
          (joint Q x y (fun i => 9 ≤ degree Q i)) (joint Q x y (fun _ => True)) := by
    obtain ⟨full,other⟩ := joint_partition k m x y
    rw [full,other]
    exact arc_bound d (top x) (WitnessCore.minimum_degree k m ⟨x,Q.symm e⟩) (top y)
  have h := neighbours_le pt
  simp only [arc,neighbours_add,neighbours_mul,term_count,near_rev,joint_link,cancellation] at h
  have eq (a b c : Int) : a + b*c + -b*c = a := by
    rw [Int.neg_mul]
    omega
  rw [eq] at h
  exact h

set_option maxHeartbeats 2000000 in
theorem large (k : K4Free Q) (m : Minimal Q) (x : V)
    (top : ∀ i, degree Q i ≤ 12) (d : 10 ≤ degree Q x) :
    -bigCost (degree Q x) (counts Q x 8) (counts Q x 9) (counts Q x 10)
        (counts Q x 11) (counts Q x 12) (near Q x) ≤
      neighbours Q (rate Q x) x + tri*(linkPairs Q x - 3*(degree Q x:Int)) := by
  have h := arc_sum k m x top d
  have h9 := SmallStar.light_common k m x (fun i => 9 ≤ degree Q i) (by intros;omega)
  have h10 := SmallStar.light_common k m x (fun i => 10 ≤ degree Q i) (by intros;omega)
  obtain ⟨e9,e10⟩ := count_partition k m x
  rw [e9] at h9
  rw [e10] at h10
  have diag := diagonal_nine k x
  change neighbours Q (fun y => keep (degree Q y = 8)
    (lf (joint Q x y (fun i => degree Q i = 8)) (joint Q x y (fun i => 9 ≤ degree Q i)))) x ≤
    (if 4 ≤ degree Q x - counts Q x 8 then 2*(counts Q x 8:Int) else 0) at h9
  change neighbours Q (fun y => keep (degree Q y = 8)
    (lf (joint Q x y (fun i => degree Q i = 8)) (joint Q x y (fun i => 10 ≤ degree Q i)))) x ≤
    (if 4 ≤ degree Q x - counts Q x 8 - counts Q x 9 then 2*(counts Q x 8:Int) else 0) at h10
  have hi := top x
  rcases (show degree Q x = 10 ∨ degree Q x = 11 ∨ degree Q x = 12 by omega) with eq|eq|eq <;>
    simp [bigCost,eq,tri,eight,nine,v,bill,forward,bump] at h h9 h10 diag ⊢ <;>
    (repeat' split) <;> (repeat' split at h9) <;> (repeat' split at h10) <;> omega

end Erdos151.Order67.Master.Price125
