import order67_lean.master.Folded22
import order67_lean.master.PathBill20

/-! The extra rank unit contributes 312 to the path price, preserving
the end and middle estimates used at excess twenty. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank LowerDensity
open scoped Classical
open private cost bill cancel_bill outside_estimate from order67_lean.master.PathTransfer
open private bill20 from order67_lean.master.PathBill20
variable {Q H M : Host} {v x y z : V}

private theorem credit22 (M : Host) (p : PathCore Q H v x y z) (k : K4Free Q) :
    312 ≤ Exterior41.total (cost H M (pathSet x y z)) := by
  have b := folded22 p k
  have fixed := p.edges_cut
  unfold cost
  rw [total_sub,total_sub,total_mul,total_mul,total_sub,sum_degree,sum_degree,cancel_bill,
    twice_edges,twice_edges]
  have tri : Exterior41.total (linkPairs H) = 6 * triangles H := triangle_count _
  omega

theorem rank22 (p : PathCore Q H v x y z) (k : K4Free Q)
    (s : PathExtension H M (pathSet x y z)) (tests : PriceTests M)
    (cap : ∀ i, degree H i ≤ 13) :
    1524 * outsideExcess H (pathSet x y z) ≥
      312 + 760 * (count (outsideSet H (pathSet x y z)) : Int) -
        (end20 (degree H x) + mid20 (degree H y) + end20 (degree H z)) := by
  let X := pathSet x y z
  have low : 312 ≤ Exterior41.total (cost H M X) := credit22 M p k
  have upper : Exterior41.total (cost H M X) ≤ Exterior41.total (fun i =>
      1524 * keep (¬ X i) (weight H i) - 760 * keep (outsideSet H X i) 1 +
        keep (X i) (cost H M X i)) := by
    apply total_le
    intro i
    by_cases h : X i
    · simp [keep,outsideSet,h]
    by_cases hi : support H i
    · simpa [keep,outsideSet,h,hi] using outside_estimate s tests hi h (cap i)
    have nil (j) : ¬ H.adj i j := fun e => hi ⟨_,e⟩
    have nil' (j) : degree (cut H (H.adj i)) j = 0 := count_empty fun _ e => nil j e.2.1
    have nil'' : degree (cut H X) i = 0 := count_empty fun j e => nil j e.1
    simp [cost,linkPairs,← sum_degree,nil',nil'',outsideSet,weight,bill,neighbours,keep,nil,h,hi,isolated hi]
  rw [total_add,total_sub,total_mul,total_mul,indicator] at upper
  unfold X at upper low
  rw [p.total_path] at upper
  have bd := bill20 p (k.mono p.subQ) s
  unfold outsideExcess
  omega

end Erdos151.Order67.Master
