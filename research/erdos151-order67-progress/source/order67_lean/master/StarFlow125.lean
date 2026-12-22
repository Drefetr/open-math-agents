import order67_lean.master.Fee125

/-! Opposite counts of marked triangles, and the diagonal bound for
the class of neighbours of degree nine. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 PathRank
open scoped Classical
open private partition_mantel from order67_lean.pathrank.Accounting
variable {Q : Host} {x : V}

noncomputable def directed (Q : Host) (x : V) (S T : Set67) : Int :=
  neighbours Q (fun y => keep (S y) (joint Q x y T)) x

private theorem directed_mass (Q : Host) (x : V) (S T : Set67) :
    directed Q x S T =
      mass Q (fun y => Q.adj x y ∧ S y) (fun y => Q.adj x y ∧ T y) := by
  unfold directed neighbours mass
  apply total_congr
  intro y
  have eq : joint Q x y T = into Q (fun z => Q.adj x z ∧ T z) y :=
    Nat.le_antisymm (count_mono (fun _ h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩))
      (count_mono (fun _ h => ⟨h.1.1,h.2,h.1.2⟩))
  by_cases e : Q.adj x y <;> simp [keep,e,eq]

theorem directed_symm (Q : Host) (x : V) (S T : Set67) :
    directed Q x S T = directed Q x T S := by
  rw [directed_mass,directed_mass,mass_symm]

theorem diagonal_nine (k : K4Free Q) (x : V) :
    directed Q x (fun y => degree Q y = 9) (fun y => degree Q y = 9) ≤
      2 * (((counts Q x 9 * counts Q x 9 / 4 : Nat) : Int)) := by
  let S := fun y => Q.adj x y ∧ degree Q y = 9
  have lim := partition_mantel (Q := Q) (A := S) (v := x) k (fun _ h => h.1)
  rw [directed_mass]
  change mass Q S S ≤ 2 * (((count S * count S / 4 : Nat) : Int))
  rw [mass_eq] at lim ⊢
  rw [← Int.natCast_mul] at lim
  omega

theorem joint_partition (k : K4Free Q) (m : Minimal Q) (x y : V) :
    joint Q x y (fun _ => True) =
        joint Q x y (fun z => degree Q z = 8) + joint Q x y (fun z => 9 ≤ degree Q z) ∧
    joint Q x y (fun z => 9 ≤ degree Q z) =
        joint Q x y (fun z => degree Q z = 9) + joint Q x y (fun z => 10 ≤ degree Q z) := by
  constructor
  · refine Nat.le_antisymm (count_cover_le ?_) (count_disjoint_le
      (fun _ h => ⟨h.1,h.2.1,trivial⟩) (fun _ h => ⟨h.1,h.2.1,trivial⟩)
      (fun z p q => by have := p.2.2;have := q.2.2;omega))
    intro z h
    have lo := WitnessCore.minimum_degree k m (show support Q z from ⟨_,Q.symm h.1⟩)
    by_cases e : degree Q z = 8
    · exact .inl ⟨h.1,h.2.1,e⟩
    exact .inr ⟨h.1,h.2.1,by omega⟩
  refine Nat.le_antisymm (count_cover_le ?_) (count_disjoint_le
    (fun _ h => ⟨h.1,h.2.1,by have := h.2.2;omega⟩)
    (fun _ h => ⟨h.1,h.2.1,by have := h.2.2;omega⟩)
    (fun z p q => by have := p.2.2;have := q.2.2;omega))
  intro z h
  by_cases e : degree Q z = 9
  · exact .inl ⟨h.1,h.2.1,e⟩
  exact .inr ⟨h.1,h.2.1,by have := h.2.2;omega⟩

theorem count_partition (k : K4Free Q) (m : Minimal Q) (x : V) :
    count (fun y => Q.adj x y ∧ 9 ≤ degree Q y) = degree Q x - counts Q x 8 ∧
    count (fun y => Q.adj x y ∧ 10 ≤ degree Q y) = degree Q x - counts Q x 8 - counts Q x 9 := by
  have h := joint_partition k m x x
  simp only [joint,and_true,and_self,and_self_left] at h
  have eq : degree Q x - counts Q x 8 = count (fun y => Q.adj x y ∧ 9 ≤ degree Q y) := by
    exact (congrArg (fun t : Nat => t - counts Q x 8) h.1).trans
      (Nat.add_sub_cancel_left _ _)
  refine ⟨eq.symm,?_⟩
  rw [eq]
  exact ((congrArg (fun t : Nat => t - counts Q x 9) h.2).trans
    (Nat.add_sub_cancel_left _ _)).symm

theorem term_count (Q : Host) (x : V) (d : Nat) (v : Int) :
    neighbours Q (fun y => keep (degree Q y = d) v) x = (counts Q x d:Int)*v := by
  unfold counts
  rw [←total_keep]
  apply total_congr
  intro y
  by_cases h : Q.adj x y <;> simp [keep,h]

theorem near_rev (Q : Host) (x : V) :
    neighbours Q (fun y => (joint Q x y (fun i => 10 ≤ degree Q i) : Int)) x = near Q x := by
  simpa only [directed,near,keep,if_true] using
    directed_symm Q x (fun _ => True) (fun i => 10 ≤ degree Q i)

theorem joint_link (Q : Host) (x : V) :
    neighbours Q (fun y => (joint Q x y (fun _ => True) : Int)) x = linkPairs Q x := by
  rw [link_into]
  simp only [joint,into,and_true]

end Erdos151.Order67.Master.Price125
