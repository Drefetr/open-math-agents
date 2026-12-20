import order67_lean.comparisonfloors.Recurrence

/-! A degree-two vertex with a tight neighbour sum would make both neighbours
twos. Removing either closed neighbourhood produces degree at most one. -/
namespace Erdos151.Order67.ComparisonFloors
open Reduction Exterior41 Weighted27.Ramsey

theorem link_lower {F : Host} {P : Set67} {x : V} (h : P x) :
    (into F P x : Int) ≤ mass F (link F P x) P := by
  change (count (link F P x) : Int) ≤ _
  rw [← indicator]
  apply total_le
  intro y
  by_cases a : link F P x y
  · have t : count (fun z => z = x) ≤ into F P y :=
      count_mono (fun _ eq => eq.symm ▸ (show P x ∧ F.adj y x from ⟨h,F.symm a.2⟩))
    rw [count_singleton] at t
    simp [keep,a]
    omega
  · simp [keep,a]

def LowTest (top : Nat) (row : List Nat) (n m : Nat) : Bool :=
  (List.range 2).all fun d => decide (n ≤ d ∨ top < n-1-d ∨ m < d + val row (n-1-d))

theorem minimumTwo {s top n m : Nat} {row : List Nat}
    (limit : Limit s top) (ok : Valid s row) (checkLo : LowTest top row n m = true)
    {F : Host} (tf : TF F) {P : Set67} (cap : Bound F P (s+1))
    (size : count P = n) (hi : mass F P P ≤ 2 * (m : Int)) {x : V} (hx : P x) :
    2 ≤ into F P x := by
  apply Classical.byContradiction
  intro no
  have sz := split_size hx F
  have sm := shrink cap hx
  have up := limit F tf _ sm
  have eq : count (far F P x) = n - 1 - into F P x := by omega
  have child := ok _ F tf _ sm eq
  simp only [LowTest,List.all_eq_true,List.mem_range,decide_eq_true_eq] at checkLo
  have := checkLo (into F P x) (by omega)
  have := link_lower (F := F) hx
  have := far_identity tf hx
  omega

theorem liftTwo {s r t n m : Nat} {prev prev2 : List Nat}
    (lr : Limit s r) (p2 : Valid s prev2) (lt : Limit (s+1) t) (p : Valid (s+1) prev)
    (conditions : 3 ≤ n ∧ 4 ≤ m ∧ 2*m < 3*n ∧ m ≤ 4 + val prev (n-3) ∧
      LowTest t prev n m = true ∧ LowTest r prev2 (n-3) (m-4) = true) :
    Floor (s+2) n (m+1) := by
  intro F tf P cap sz
  obtain ⟨_,_,_,_,a,b⟩ := conditions
  apply Classical.byContradiction
  intro no
  have even := mass_edges F P
  have hi : mass F P P ≤ 2*(m : Int) := by omega
  have lo {i} (u : P i) := minimumTwo lt p a tf cap sz hi u
  have exists2 : ∃ v, P v ∧ into F P v = 2 := by
    apply Classical.byContradiction
    intro none
    have h := uniform_lo F P 3 (by
      intro i u
      have := lo u
      have ne : into F P i ≠ 2 := fun eq => none ⟨i,u,eq⟩
      omega)
    omega
  have atTwo (v : V) (hv : P v) (dv : into F P v = 2) :
      (∀ y, link F P v y → into F P y = 2) ∧
      (∀ y, far F P v y → 2 ≤ into F (far F P v) y) := by
    have size : count (far F P v) = n - 3 := by have := split_size hv F; omega
    have child := shrink cap hv
    have low := p _ F tf _ child size
    have sum := far_identity tf hv
    let f := fun y => keep (link F P v y) (into F P y : Int) - keep (link F P v y) 2
    have nn (y : V) : 0 ≤ f y := by
      by_cases h : link F P v y
      · have := lo h.1
        simp [f,keep,h]
        omega
      · simp [f,keep,h]
    have z := total_nonneg nn
    have eq : total f = mass F (link F P v) P - 4 := by
      unfold f
      rw [total_sub,total_keep,show count (link F P v) = 2 from dv]
      rfl
    constructor
    · intro y hy
      have q := pointwise_zero nn (by omega) y
      simp [f,keep,hy] at q
      omega
    · exact fun _ h => minimumTwo lr p2 b tf child size (by omega) h
  obtain ⟨v,hv,dv⟩ := exists2
  have c : count (link F P v) = 2 := dv
  obtain ⟨y,hy⟩ := member (P := link F P v) (by omega)
  have other : ∃ z, link F P v z ∧ z ≠ y := by
    apply Classical.byContradiction
    intro off
    have h : count (link F P v) ≤ count (fun i => i = y) :=
      count_mono fun i u => Classical.byContradiction fun ne => off ⟨i,u,ne⟩
    rw [count_singleton] at h
    omega
  obtain ⟨z,hz,ne⟩ := other
  have dy := (atTwo v hv dv).1 y hy
  have dz := (atTwo v hv dv).1 z hz
  have fz : far F P y z := ⟨hz.1,ne,fun e => tf v y z ⟨hy.2,e,F.symm hz.2⟩⟩
  have := (atTwo y hy.1 dy).2 z fz
  have := far_degree fz
  have pos : count (fun i => i = v) ≤ into F (link F P y) z :=
    count_mono fun i e => e.symm ▸
      (show link F P y v ∧ F.adj z v from ⟨⟨hv,F.symm hy.2⟩,F.symm hz.2⟩)
  rw [count_singleton] at pos
  omega

end Erdos151.Order67.ComparisonFloors
