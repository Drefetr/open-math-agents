import order67_lean.master.FloorSplit

/-! A paired degree test. If a vertex of minimum degree d has
neighbour sum below d(d+1), it sees another d. The two open
neighbourhoods are disjoint, so their costs are paid separately. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical
variable {F : Host} {P : Set67} {s n m b d : Nat} {r t : List Nat} {x y : V}
variable {a c w v : Int}

noncomputable def fee (F : Host) (P : Set67) (a c : Int) (i : V) : Int :=
  keep (P i) ((into F P i : Int) * into F P i) -
    a * keep (P i) (into F P i : Int) - keep (P i) c - keep (P i) (mass F (link F P i) P)

theorem budget (h : FloorWindow F P s n m b r t) (a c : Int) :
    total (fee F P a c) = -(a*(2*(m : Int))) - (n : Int)*c := by
  unfold fee
  rw [total_sub,total_sub,total_sub,total_mul,total_keep,squares]
  change _ - a * mass F P P - _ - _ = _
  rw [h.size,h.order]
  omega

def costTest (s n m b d : Nat) (r : List Nat) (a c w v : Int) : Bool :=
  let D := (m : Int) - val r (n-1-d)
  decide (0 ≤ w ∧ D < (d : Int)*((d : Int)+1) ∧
    -(a*(2*(m : Int))) - (n : Int)*c < 2*((d : Int)*v-w*D)) &&
  (List.range (s+1)).all fun i =>
    let q := (i : Int)*i - a*i - c + val r (n-1-i) - m
    decide (i < d ∨ m < b+i ∨ (0 ≤ q ∧ v ≤ q+w*i))

theorem fee_site (h : FloorWindow F P s n m b r t) (lo : ∀ i, P i → d ≤ into F P i)
    (pass : costTest s n m b d r a c w v = true) (x : V) :
    0 ≤ fee F P a c x ∧ (P x → v ≤ fee F P a c x + w * into F P x) := by
  by_cases p : P x
  · obtain ⟨_,z⟩ := Bool.and_eq_true_iff.mp pass
    have e := h.degrees x p
    have z' := of_decide_eq_true (List.all_eq_true.mp z (into F P x)
      (List.mem_range.mpr (by omega)))
    have := lo x p
    have := h.localBound x p
    simp only [fee,keep,if_pos p]
    omega
  simp [fee,keep,p]

theorem adjacent_low (h : FloorWindow F P s n m b r t) (lo : ∀ i, P i → d ≤ into F P i)
    (large : (m : Int) - val r (n-1-d) < (d : Int)*((d : Int)+1))
    (px : P x) (dx : into F P x = d) : ∃ y, P y ∧ F.adj x y ∧ into F P y = d := by
  apply Classical.byContradiction
  intro no
  have e : (count (link F P x) : Int)*((d : Int)+1) ≤ mass F (link F P x) P := by
    rw [←total_keep]
    apply total_le
    intro j
    by_cases q : link F P x j
    · have := lo j q.1
      have ne : into F P j ≠ d := fun t => no ⟨j,q.1,q.2,t⟩
      simp only [keep,if_pos q]
      omega
    simp [keep,q]
  rw [show count (link F P x) = d from dx] at e
  have z := h.localBound x px
  rw [dx] at z
  omega

theorem pair_cost (h : FloorWindow F P s n m b r t) (lo : ∀ i, P i → d ≤ into F P i)
    (pass : costTest s n m b d r a c w v = true) (px : P x) (dx : into F P x = d) :
    (d : Int)*v - w*((m : Int) - val r (n-1-d)) ≤
      total (fun i => keep (link F P x i) (fee F P a c i)) := by
  have e : (count (link F P x) : Int)*v ≤
      total (fun i => keep (link F P x i) (fee F P a c i)) + w*mass F (link F P x) P := by
    rw [←total_keep]
    unfold mass
    rw [←total_mul,←total_add]
    apply total_le
    intro i
    by_cases q : link F P x i
    · simp only [keep,if_pos q]
      exact (fee_site h lo pass i).2 q.1
    simp [keep,q]
  rw [show count (link F P x) = d from dx] at e
  have hi := h.localBound x px
  rw [dx] at hi
  have z := (of_decide_eq_true (Bool.and_eq_true_iff.mp pass).1).1
  have u := Int.mul_le_mul_of_nonneg_left (show mass F (link F P x) P ≤
    (m : Int) - val r (n-1-d) by omega) z
  omega

theorem paired_step (h : FloorWindow F P s n m b r t) (lo : ∀ i, P i → d ≤ into F P i)
    (pass : costTest s n m b d r a c w v = true) :
    ∀ x, P x → d+1 ≤ into F P x := by
  intro i p
  have q := of_decide_eq_true (Bool.and_eq_true_iff.mp pass).1
  apply Nat.le_of_not_gt
  intro small
  have e : into F P i = d := by have := lo i p; omega
  obtain ⟨j,pj,ij,ej⟩ := adjacent_low h lo q.2.1 p e
  have z : total (fun u => keep (link F P i u) (fee F P a c u)) +
      total (fun u => keep (link F P j u) (fee F P a c u)) ≤ total (fee F P a c) := by
    rw [←total_add]
    apply total_le
    intro u
    by_cases g : link F P i u
    · have v' : ¬ link F P j u := fun f => h.triangleFree _ _ _ ⟨ij,f.2,F.symm g.2⟩
      simp [keep,g,v']
    by_cases g' : link F P j u
    · simp [keep,g,g']
    simpa [keep,g,g'] using (fee_site h lo pass u).1
  rw [budget h] at z
  have := pair_cost h lo pass p e
  have := pair_cost h lo pass pj ej
  omega

end Erdos151.Order67.Master.Sparse
