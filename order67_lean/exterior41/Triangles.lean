import order67_lean.exterior41.Scores
import order67_lean.exterior41.Edges

/-! Convert ordered link sizes into the count of increasing triangles. -/

namespace Erdos151.Order67.Exterior41
open Reduction

noncomputable def triple (f : V → V → V → Int) :=
  total fun x => total fun y => total fun z => f x y z

noncomputable def increasing (Q : Host) (x y z : V) :=
  keep (x.val < y.val ∧ y.val < z.val ∧ Tri Q x y z) 1

noncomputable def triangles (Q : Host) := triple (increasing Q)

theorem shift (f : V → V → V → Int) :
    triple (fun x y z => f y x z) = triple f ∧
    triple (fun x y z => f y z x) = triple f := by
  unfold triple
  constructor
  · exact (transpose (fun x y => total (f x y))).symm
  · rw [transpose (fun x y => total fun z => f y z x)]
    exact total_congr fun y => transpose (fun x z => f y z x)

theorem link_partition (Q : Host) (x y z : V) :
    keep ((cut Q (Q.adj x)).adj y z ∧ y < z) 1 =
      increasing Q x y z + increasing Q y x z + increasing Q y z x := by
  have swap (i j) : Q.adj i j ↔ Q.adj j i := ⟨fun h => Q.symm h,fun h => Q.symm h⟩
  change keep ((Q.adj y z ∧ Q.adj x y ∧ Q.adj x z) ∧ y.val < z.val) 1 = _
  by_cases e : Q.adj x y
  · by_cases k : Q.adj x z
    · by_cases l : Q.adj y z
      · have xy : x.val ≠ y.val := fun h => Q.loopless y (Fin.ext h ▸ e)
        have xz : x.val ≠ z.val := fun h => Q.loopless z (Fin.ext h ▸ k)
        simp only [increasing,Tri,keep,e,k,l,Q.symm e,Q.symm k,Q.symm l,true_and,and_true]
        (repeat' split) <;> omega
      · simp [increasing,Tri,keep,l,mt (swap z y).mp l]
    · simp [increasing,Tri,keep,k,mt (swap z x).mp k]
  · simp [increasing,Tri,keep,e,mt (swap y x).mp e]

theorem triangle_count (Q : Host) : sixT Q = 6 * triangles Q := by
  have link (x : V) : linkPairs Q x = 2 *
      (total (fun y => total (increasing Q x y)) +
       total (fun y => total (increasing Q y x)) +
       total (fun y => total fun z => increasing Q y z x)) := by
    unfold linkPairs
    rw [twice_edges,edge_total]
    simp only [link_partition,total_add]
  unfold sixT
  rw [total_congr link,total_mul,total_add,total_add]
  change 2 * (triangles Q + triple (fun x y z => increasing Q y x z) +
    triple (fun x y z => increasing Q y z x)) = 6 * triangles Q
  rw [(shift (increasing Q)).1,(shift (increasing Q)).2]
  unfold triangles
  omega

theorem round13_total {Q : Host} {p : Offers} (ok : Reciprocal Q p) :
    7426554 * (order Q : Int) + 6*27834010*(triangles Q - edges Q) ≤ total (score Q p) :=
  aggregate_counts ok (twice_edges Q) (triangle_count Q)

theorem rank_iff (Q : Host) : Rank Q ↔ edges Q ≤ triangles Q := by
  unfold Rank
  rw [twice_edges,triangle_count]
  omega

end Erdos151.Order67.Exterior41
