import order67_lean.master.PathShort
import order67_lean.comparisonfloors.Erase
import Batteries.Tactic.OpenPrivate

/-! An omitted path centre sees all three prescribed vertices outside
the omitted set. Removing it lowers the deletion bound by at most two. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private degree_partition from order67_lean.pathrank.Accounting
variable {Q H : Host} {v x y z : V}

noncomputable def removal (Q : Host) (T : Set67) : Int :=
  Exterior41.total (fun i => keep (T i) (2*(degree Q i:Int)-8)) - 2*edges (cut Q T)

theorem removal_loss (Q H : Host) : removal Q (omitted Q H) = loss Q H := by
  unfold removal loss omittedExcess omittedEdges
  have eq : 8*(count (omitted Q H):Int) =
      Exterior41.total (fun i => keep (omitted Q H i) 8) := by rw [total_keep,Int.mul_comm]
  rw [eq,← total_mul,← total_add]
  apply congrArg (fun a : Int => a - 2*edges (cut Q (omitted Q H)))
  apply total_congr
  intro i
  by_cases hi : omitted Q H i
  · simp only [weight,keep,if_pos hi,if_pos hi.1]
    omega
  simp [keep,hi]

private theorem diagonal (Q : Host) (T : Set67) : mass Q T T = 2 * edges (cut Q T) := by
  rw [← twice_edges,← sum_degree]
  apply total_congr
  intro i
  by_cases hi : T i
  · rw [inside_degree hi]
    simp [keep,hi]
  have off : degree (cut Q T) i = 0 := count_empty (fun _ e => hi e.2.1)
  simp [keep,hi,off]

theorem centre_drop (p : PathCore Q H v x y z) :
    removal Q (ComparisonFloors.without (omitted Q H) v) ≤ loss Q H + 2 := by
  let T := omitted Q H
  have tv : T v := ⟨⟨x,p.path.vx⟩,p.centre⟩
  have inc : count (pathSet x y z) ≤ into Q (support H) v := by
    apply count_mono
    rintro i (rfl|rfl|rfl)
    · exact ⟨⟨_,p.xy⟩,p.path.vx⟩
    · exact ⟨⟨_,p.yz⟩,p.path.vy⟩
    · exact ⟨⟨_,H.symm p.yz⟩,p.path.vz⟩
  rw [p.count_path] at inc
  have partition := degree_partition Q H v
  have del := (ComparisonFloors.erase_identity tv Q).2
  rw [diagonal,diagonal] at del
  have eq : Exterior41.total (fun i => keep (T i) (2*(degree Q i:Int)-8)) =
      Exterior41.total (fun i => keep (ComparisonFloors.without T v i) (2*(degree Q i:Int)-8)) +
      (2*(degree Q v:Int)-8) := by
    have sing := total_keep (fun i => i = v) (2*(degree Q v:Int)-8)
    rw [count_singleton] at sing
    change _ = 1 * _ at sing
    rw [Int.one_mul] at sing
    conv => rhs; rhs; rw [← sing]
    rw [← total_add]
    apply total_congr
    intro i
    by_cases h : i = v
    · subst i; simp [keep,tv,ComparisonFloors.without]
    simp [keep,h,ComparisonFloors.without]
  rw [← removal_loss]
  unfold removal
  dsimp only [T] at *
  omega

end Erdos151.Order67.Master
