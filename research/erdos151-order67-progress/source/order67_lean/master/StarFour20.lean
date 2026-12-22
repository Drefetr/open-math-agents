import order67_lean.failure65.Minimal
import order67_lean.failure65.Leaf
import order67_lean.failure65.Interchange
import order67_lean.pathrank.Core

/-! A prescribed position of degree at most three can always be
restored. A free neighbour, if present, lies in two triangles on
the spoke and hence meets every edge of this small link. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open scoped Classical
variable {K : Host} {X : Set67}

theorem three_set {x y z : V} (small : count X ≤ 3)
    (sx : X x) (sy : X y) (sz : X z) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    X = pathSet x y z := by
  have sub (i : V) (h : pathSet x y z i) : X i := by
    rcases h with rfl|rfl|rfl <;> assumption
  let T := fun i => i = y ∨ i = z
  have two := count_disjoint_le (S := fun i => i = y) (T := fun i => i = z) (U := T)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun _ h e => yz (h.symm.trans e))
  have three := count_disjoint_le (S := fun i => i = x) (T := T) (U := pathSet x y z)
    (fun _ h => .inl h) (fun _ h => .inr h)
    (fun _ h e => e.elim (fun a => xy (h.symm.trans a)) (fun a => xz (h.symm.trans a)))
  rw [count_singleton,count_singleton] at two
  rw [count_singleton] at three
  funext i
  refine propext ⟨fun p => ?_,sub i⟩
  apply Classical.byContradiction
  intro no
  have := count_lt sub p no
  omega

theorem four (m : Failure.Critical K X) (v : V) (s : support K v) : 4 ≤ degree K v := by
  by_cases xv : X v
  case neg => exact Nat.le_trans (by decide) (m.eight ⟨s,xv⟩)
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨t,vt⟩ := s
  have old := m.minimal (minus K v) (cut_sub ..) (fun rev => (rev vt).2.1 rfl)
  apply m.bad
  by_cases free : ∃ i, K.adj v i ∧ ¬ X i
  case neg =>
    have all (i : V) (vi : K.adj v i) : X i := Classical.byContradiction fun h => free ⟨i,vi,h⟩
    exact Failure.restore_prescribed old (fun _ => true)
      (fun i j vi vj ij => (m.triangle v i j xv (all i vi) (all j vj) ⟨vi,ij,K.symm vj⟩).elim)
      (fun _ _ _ => rfl)
  obtain ⟨i,vi,out⟩ := free
  obtain ⟨x,z,ne,ix,vx,iz,vz⟩ := m.two out (K.symm vi)
  have cover := three_set (X := K.adj v) (by change degree K v ≤ 3; omega)
    vx vi vz (fun e => K.loopless i (e ▸ ix)) (fun e => K.loopless z (e ▸ iz)) ne
  have xz : ¬ K.adj x z := fun e => m.four v i x z vi vx vz ⟨ix,e,K.symm iz⟩
  refine Failure.restore_prescribed old (fun j => decide (j ≠ i)) ?_
    (fun _ h _ => decide_eq_true (fun e => out (e ▸ h)))
  intro a b va vb ab
  rw [cover] at va vb
  have ia : x ≠ i := fun e => K.loopless i (e ▸ ix)
  have ib : z ≠ i := fun e => K.loopless i (e ▸ iz)
  rcases va with rfl|rfl|rfl <;> rcases vb with rfl|rfl|rfl <;>
    first | exact (K.loopless _ ab).elim | exact (xz ab).elim | exact (xz (K.symm ab)).elim |
      simp_all

end Erdos151.Order67.Master.SmallStar
