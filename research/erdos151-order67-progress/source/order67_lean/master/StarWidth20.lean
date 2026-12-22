import order67_lean.master.StarFour20
import order67_lean.master.Local

/-! At most three prescribed positions in a failed small remainder
would force the two prescribed edges to form a path in the old link.
The pivot bound for this path contradicts the remaining edge budget. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open scoped Classical
variable {Q K : Host} {X : Set67}

private theorem path (m : Failure.Critical K X) (small : count X ≤ 3) :
    ∃ x y z, X = pathSet x y z ∧ K.adj x y ∧ K.adj y z ∧ x ≠ z := by
  apply Classical.byContradiction
  intro none
  have one (y : V) (sy : X y) : into K X y ≤ 1 := by
    by_cases meet : ∃ x, X x ∧ K.adj y x
    · obtain ⟨x,sx,yx⟩ := meet
      rw [← count_singleton x]
      apply count_mono
      intro z t
      apply Classical.byContradiction
      intro zx
      have xy : x ≠ y := fun e => K.loopless y (e ▸ yx)
      have yz : y ≠ z := fun e => K.loopless z (e ▸ t.2)
      exact none ⟨x,y,z,three_set small sx sy t.1 xy yz (Ne.symm zx),K.symm yx,t.2,Ne.symm zx⟩
    have nil : into K X y = 0 := count_empty fun x h => meet ⟨x,h⟩
    omega
  have cap : mass K X X ≤ (count X : Int) := by
    rw [← indicator]
    apply total_le
    intro i
    by_cases h : X i
    · have := one i h
      simp only [keep,if_pos h]
      omega
    simp [keep,h]
  rw [mass_eq] at cap
  have := m.prescribed_two
  omega

private theorem order_cap (m : Failure.Critical K X) (lim : edges K ≤ 71)
    (small : count (Failure.inside K X) ≤ 3) : order K ≤ 19 := by
  have h : total (fun i => keep (support K i) 8 - keep (Failure.inside K X i) 4) ≤
      total (fun i => (degree K i : Int)) := by
    apply total_le
    intro i
    by_cases s : support K i
    · by_cases x : X i
      · have := four m i s
        simp [keep,Failure.inside,s,x]
        omega
      have := m.eight (v := i) ⟨s,x⟩
      simp [keep,Failure.inside,s,x]
      omega
    simp [keep,Failure.inside,s]
  rw [total_sub,total_keep,total_keep,sum_degree,twice_edges] at h
  unfold order
  omega

theorem width (a : Local) (k : K4Free Q) (minQ : Minimal Q) (top : ∀ i, degree Q i ≤ 10)
    (v : V) (sub : Sub K (minus Q v)) (m : Failure.Critical K X)
    (nbr : ∀ i, X i → Q.adj v i) (lim : edges K ≤ 71) :
    4 ≤ count (Failure.inside K X) := by
  apply Nat.le_of_not_gt
  intro tiny
  have small : count (Failure.inside K X) ≤ 3 := by omega
  have cap := order_cap m lim small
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
  have tests := p.of_nine_positions k ((a.paths.pivots K x y z xy yz p.xz ne mt).test mt)
  obtain ⟨M,ext⟩ := extend_path p m.four (by omega)
  have adm := (a.paths.words M ext.free ext.minimal).admission path_census ext.free ext.minimal
  have di := extended_diamond ext (adm.cover ext.free ext.minimal.1)
  have zero : count (fun i => degree Q i = 13) = 0 :=
    count_empty fun i e => by have := top i; omega
  have := p.order20 k (fun i => Nat.le_trans (top i) (by decide)) tests (by omega) di
  omega

end Erdos151.Order67.Master.SmallStar
