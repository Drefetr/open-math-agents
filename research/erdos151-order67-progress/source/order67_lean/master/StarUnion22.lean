import order67_lean.master.StarUnion20
import order67_lean.master.StarWidth20
import Batteries.Tactic.OpenPrivate

/-! Each failed prescription costs at least 65 of the 73 available
edges. In the union of all failure supports every degree is at least
four. Missing three vertices would cost at least 4 + 3 + 2 edges.
Missing two can save one unit in the degree estimate. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank ComparisonFloors
open scoped Classical
open private miss_one from order67_lean.master.StarUnion20
open private path from order67_lean.master.StarWidth20
variable {Q K : Host} {S X : Set67}

private theorem lose_one (Q : Host) (S : Set67) (i y : V) :
    into Q S y ≤ into Q (without S i) y + 1 := by
  rw [← count_singleton i]
  exact count_cover_le fun z e =>
    (Classical.em (z = i)).symm.imp_left fun ne => ⟨⟨e.1,ne⟩,e.2⟩

private theorem union_cost22 (sub : Sub K (cut Q S))
    (lo : 65 ≤ edges K) (hi : edges (cut Q S) ≤ 73)
    (deg : ∀ i, S i → 4 ≤ into Q S i) :
    4 * (count S : Int) - edges (cut Q S) ≤ 4 * (order K : Int) - edges K + 1 := by
  by_cases all : ∀ i, S i → support K i
  · have h : count S ≤ order K := count_mono all
    have := le_edges sub
    omega
  obtain ⟨i,si,miss⟩ := Classical.not_forall.mp all |>.imp fun _ a => Classical.not_imp.mp a
  obtain ⟨sub',cost⟩ := miss_one sub si miss
  have di := deg i si
  have first := erase_identity si Q
  have sum := shrink si Q
  by_cases one : ∀ j, without S i j → support K j
  · have h : count (without S i) ≤ order K := count_mono one
    omega
  obtain ⟨j,sj,out⟩ := Classical.not_forall.mp one |>.imp fun _ a => Classical.not_imp.mp a
  obtain ⟨sub'',cost'⟩ := miss_one sub' sj out
  have dj := deg j sj.1
  have lj := lose_one Q S i j
  have second := erase_identity sj Q
  have sum' := shrink sj Q
  have two : ∀ y, without (without S i) j y → support K y := by
    intro y sy
    apply Classical.byContradiction
    intro absent
    have := (miss_one sub'' sy absent).2
    have := deg y sy.1.1
    have := lose_one Q S i y
    have := lose_one Q (without S i) j y
    omega
  have h : count (without (without S i) j) ≤ order K := count_mono two
  omega

private theorem cost_inside (m : Failure.Critical K X) :
    4 * (order K : Int) - edges K ≤ 2 * (count (Failure.inside K X) : Int) := by
  have h : 8 * (order K : Int) ≤ twice K + 4 * (count (Failure.inside K X) : Int) := by
    rw [order,← sum_degree,Int.mul_comm 8,Int.mul_comm 4,← total_keep,← total_keep,← total_add]
    apply total_le
    intro v
    by_cases s : support K v
    · by_cases a : X v
      · have := four m v s
        rw [keep, if_pos s, keep, if_pos (show Failure.inside K X v from ⟨s,a⟩)]
        omega
      have := m.eight (show Failure.free K X v from ⟨s,a⟩)
      simp [Failure.inside,keep,s,a]
      omega
    simp [Failure.inside,keep,s]
  rw [twice_edges] at h
  omega

theorem union_price22 (m : Failure.Critical K X)
    (sub : Sub K (cut Q S)) (lo : 65 ≤ edges K) (hi : edges (cut Q S) ≤ 73)
    (deg : ∀ i, S i → 4 ≤ into Q S i) :
    4 * (count S : Int) - edges (cut Q S) ≤ 2 * (count (Failure.inside K X) : Int) + 1 := by
  have := cost_inside m
  have := union_cost22 sub lo hi deg
  omega

/-- With at most three prescribed positions the two prescribed edges
force a path. Its order is at least twenty and its size at least 74. -/
theorem width22 (k : K4Free Q) (minQ : Minimal Q)
    (orderPath : ∀ {H : Host} {v y z u : V}, PathCore Q H v y z u → 20 ≤ order H)
    (v : V) (sub : Sub K (minus Q v)) (m : Failure.Critical K X)
    (nbr : ∀ i, X i → Q.adj v i) (lim : edges K ≤ 73) :
    4 ≤ count (Failure.inside K X) := by
  apply Nat.le_of_not_gt
  intro tiny
  have small : count (Failure.inside K X) ≤ 3 := by omega
  obtain ⟨x,y,z,eq,xy,yz,ne⟩ := path m.trim small
  have hit : ∀ i, pathSet x y z i → Q.adj v i :=
    fun i hi => nbr i ((eq.symm ▸ hi : Failure.inside K X i).2)
  have vx := hit x (.inl rfl)
  have vy := hit y (.inr (.inl rfl))
  have vz := hit z (.inr (.inr rfl))
  have mt := m.trim
  rw [eq] at mt
  have xz : ¬ Q.adj x z := fun h =>
    k v x y z vx vy vz ⟨(sub xy).1,(sub yz).1,Q.symm h⟩
  have bp : BadPath Q v x y z :=
    ⟨vx,vy,vz,(sub xy).1,(sub yz).1,xz,ne,fun h => mt.bad (Failure.restrict_blue sub h)⟩
  have p : PathCore Q K v x y z := ⟨bp,sub,xy,yz,(unrestricted minQ (Q.symm vx)).mono sub,
    mt.bad,fun R r e _ _ => mt.minimal R r e⟩
  have := cost_inside m
  have := orderPath p
  omega

end Erdos151.Order67.Master.SmallStar
