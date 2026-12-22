import order67_lean.failure65.Leaf

/-! Each leaf uses two extra contacts. At most one additional row can see
both nonadjacent inner vertices of a four-edge path. -/

namespace Erdos151.Order67.Failure

open Reduction Exterior41

variable {K : Host} {X : Set67}

private theorem charges (h4 : K4Free K) (bad : ¬ Blue K X)
    (min : ∀ J, Sub J K → ¬ Sub K J → Blue J X) :
    (count (Leaf K X) : Int) * 2 ≤ total (fun v => (count (Lost K X v) : Int)) := by
  rw [← total_keep]
  simp only [← indicator (Lost K X _)]
  rw [transpose (fun v x => keep (Lost K X v x) 1)]
  apply total_le
  intro x
  rw [indicator (fun v => Lost K X v x)]
  by_cases hx : Leaf K X x
  · have := leaf_cost h4 bad min hx
    simp only [keep,hx,if_true]
    exact Int.ofNat_le.mpr this
  · simp [keep,hx]

private theorem row_charge {v i j : V}
    (hi : X i) (hj : X j) (ij : K.adj i j) (vi : K.adj v i) (vj : K.adj v j) :
    count (Lost K X v) + 2 ≤ into K X v ∧
    (∀ z, X z → K.adj v z → ¬ Leaf K X z → z ≠ i → z ≠ j →
      count (Lost K X v) + 2 < into K X v) := by
  let U := fun x => X x ∧ K.adj v x ∧ ¬ Lost K X v x
  have ui : U i := ⟨hi,vi,fun h => h.2.2.2 j hj ij vj⟩
  have uj : U j := ⟨hj,vj,fun h => h.2.2.2 i hi (K.symm ij) vi⟩
  have sum : count (Lost K X v) + count U ≤ into K X v :=
    count_disjoint_le (fun _ h => ⟨h.2.1.1,h.2.2.1⟩)
      (fun _ h => ⟨h.1,h.2.1⟩) (fun _ a b => b.2.2 a)
  let B := fun x => x = i ∨ x = j
  have sub : ∀ x, B x → U x := fun _ h =>
    h.elim (fun e => e.symm ▸ ui) (fun e => e.symm ▸ uj)
  have pair : count (fun x => x = i) < count B :=
    count_lt (fun _ h => .inl h) (show B j from .inr rfl)
      (fun e => K.loopless i (e ▸ ij))
  rw [count_singleton] at pair
  have := count_mono sub
  refine ⟨by omega,?_⟩
  intro z hz vz nz zi zj
  have := count_lt sub (show U z from ⟨hz,vz,fun h => nz h.2.1⟩)
    (fun b => b.elim zi zj)
  omega

variable (h4 : K4Free K) (bad : ¬ Blue K X)
  (min : ∀ J, Sub J K → ¬ Sub K J → Blue J X)
  (seen : ∀ v, support K v → ¬ X v → ∃ i j, X i ∧ X j ∧ K.adj i j ∧ K.adj v i ∧ K.adj v j)
  (budget : mass K (fun v => support K v ∧ ¬ X v) X ≤
    2 * (count (fun v => support K v ∧ ¬ X v) : Int) + 5)

include h4 bad min seen budget in
private theorem leaf_budget (P : Set67)
    (inside : ∀ v, P v → support K v ∧ ¬ X v)
    (extra : ∀ v i j, P v → K.adj i j →
      ∃ z, X z ∧ K.adj v z ∧ ¬ Leaf K X z ∧ z ≠ i ∧ z ≠ j) :
    2 * count (Leaf K X) + count P ≤ 5 := by
  let W := fun v => support K v ∧ ¬ X v
  have lower : total (fun v => (count (Lost K X v) : Int)) + (count W : Int)*2 +
      (count P : Int) ≤ mass K W X := by
    unfold mass
    rw [← total_keep,← indicator,← total_add,← total_add]
    apply total_le
    intro v
    by_cases hv : W v
    · obtain ⟨i,j,hi,hj,ij,vi,vj⟩ := seen v hv.1 hv.2
      obtain ⟨two,third⟩ := row_charge hi hj ij vi vj
      by_cases pv : P v
      · obtain ⟨z,hz,vz,nz,zi,zj⟩ := extra v i j pv ij
        have := third z hz vz nz zi zj
        simp only [keep,hv,pv,if_true]
        omega
      · simp only [keep,hv,pv,if_true,if_false]
        omega
    · have no : ¬ P v := fun p => hv (inside v p)
      have zero : count (Lost K X v) = 0 := count_empty fun x h =>
        hv ⟨⟨x,h.2.2.1⟩,h.1⟩
      simp [keep,zero,hv,no]
  have := charges h4 bad min
  change mass K W X ≤ 2 * (count W : Int) + 5 at budget
  omega

include h4 bad min seen budget in
theorem leaf_count : count (Leaf K X) ≤ 2 := by
  have := leaf_budget h4 bad min seen budget (fun _ => False)
    (fun _ h => h.elim) (fun _ _ _ h => h.elim)
  omega

include h4 bad min seen budget in
/-- A row seeing two nonadjacent non-leaves incurs a third charge besides its
label endpoints and lost leaves. Two leaves leave room for just one such row. -/
theorem pair_count {q s : V} (qX : X q) (sX : X s) (qs : q ≠ s)
    (miss : ¬ K.adj q s) (nq : ¬ Leaf K X q) (ns : ¬ Leaf K X s)
    (two : 2 ≤ count (Leaf K X)) :
    count (fun v => ¬ X v ∧ K.adj v q ∧ K.adj v s) ≤ 1 := by
  let P := fun v => ¬ X v ∧ K.adj v q ∧ K.adj v s
  have extra (v i j) (pv : P v) (ij : K.adj i j) :
      ∃ z, X z ∧ K.adj v z ∧ ¬ Leaf K X z ∧ z ≠ i ∧ z ≠ j := by
    by_cases qi : q = i
    · subst i
      exact ⟨s,sX,pv.2.2,ns,Ne.symm qs,fun e => miss (e.symm ▸ ij)⟩
    by_cases qj : q = j
    · subst j
      exact ⟨s,sX,pv.2.2,ns,fun e => miss (e.symm ▸ K.symm ij),Ne.symm qs⟩
    exact ⟨q,qX,pv.2.1,nq,qi,qj⟩
  have := leaf_budget h4 bad min seen budget P (fun _ h => ⟨⟨q,h.2.1⟩,h.1⟩) extra
  change count P ≤ 1
  omega

end Erdos151.Order67.Failure
