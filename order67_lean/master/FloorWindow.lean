import order67_lean.master.FloorCritical

/-! Degree and overlap tests on a sparse Ramsey obstruction. The order
and edge counts refer to the surviving graph on P, including isolates
until the minimum-degree argument excludes them. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey

variable {F : Host} {P : Set67} {s n m : Nat} {x y z : V}

/-- No four-cycle can pass through a degree-two vertex. For the edge
opposite the vertex, its dominating independent set would miss both
of the vertex's two neighbours. -/
theorem floor_square (h : FloorCore F P s) (d : into F P x = 2)
    (a : F.adj x y) (b : F.adj x z) (ne : y ≠ z)
    {w : V} (yw : F.adj y w) (zw : F.adj z w) : w = x := by
  apply Classical.byContradiction
  intro neq
  obtain ⟨I,_,_,sub,dom⟩ := h.pair _ _ yw
  have xy : x ≠ y := fun e => F.loopless _ (e ▸ a)
  obtain ⟨u,hu,e⟩ := dom x (h.onSet _ _ a).1 xy (Ne.symm neq)
    (fun hx => (sub x hx).1.2.2 (F.symm a))
  have uy : u ≠ y := (sub u hu).1.2.1
  have uz : u ≠ z := fun eq => (sub u hu).2.2.2 (eq.symm ▸ F.symm zw)
  have two : count (fun v => v = y) + count (fun v => v = z) ≤
      count (fun v => link F P x v ∧ v ≠ u) :=
    count_disjoint_le (by rintro _ rfl; exact ⟨⟨(h.onSet _ _ a).2,a⟩,Ne.symm uy⟩)
      (by rintro _ rfl; exact ⟨⟨(h.onSet _ _ b).2,b⟩,Ne.symm uz⟩)
      (by rintro _ rfl; exact ne)
  rw [count_singleton,count_singleton] at two
  have lt : count (fun v => link F P x v ∧ v ≠ u) < into F P x :=
    count_lt (fun _ t => t.1) (v := u) ⟨(sub u hu).1.1,e⟩ (fun t => t.2 rfl)
  omega

private theorem low_mass (lo : ∀ v, P v → 2 ≤ into F P v) (d : into F P x = 2) :
    4 ≤ mass F (link F P x) P := by
  have le : (count (link F P x) : Int) * 2 ≤ mass F (link F P x) P := by
    rw [← total_keep]
    apply Exterior41.total_le
    intro i
    by_cases h : link F P x i
    · have := lo _ h.1
      simp only [keep,if_pos h]
      omega
    simp [keep,h]
  rw [show count (link F P x) = 2 from d] at le
  exact le

/-- Deleting the closed neighbourhood of a two leaves minimum degree
two in every row used here. This excludes two distinct neighbours of
degree two at the same root. -/
private theorem two_mass {r : List Nat} (valid : Valid s r)
    (tf : TF F) (cap : Bound F P (s+2))
    (low : LowTest 67 r (n-3) (m-4) = true) (sz : count P = n)
    (edges : mass F P P = 2*(m : Int)) (lo : ∀ v, P v → 2 ≤ into F P v)
    (hx : P x) (dx : into F P x = 2) : 5 ≤ mass F (link F P x) P := by
  apply Classical.byContradiction
  intro small
  have ydeg (y : V) (hy : link F P x y) : into F P y = 2 := by
    let f := fun i => keep (link F P x i) (into F P i : Int) - keep (link F P x i) 2
    have nn (i : V) : 0 ≤ f i := by
      by_cases h : link F P x i
      · have := lo _ h.1
        simp [f,keep,h]
        omega
      simp [f,keep,h]
    have eq : total f = mass F (link F P x) P - 4 := by
      unfold f
      rw [total_sub,total_keep,show count (link F P x) = 2 from dx]
      rfl
    have := low_mass lo dx
    have zero := pointwise_zero nn (by omega) y
    simp [f,keep,hy] at zero
    omega
  have len : count (link F P x) = 2 := dx
  obtain ⟨y,hy⟩ := member (P := link F P x) (by omega)
  have other : ∃ z, link F P x z ∧ z ≠ y := by
    apply Classical.byContradiction
    intro no
    have le : count (link F P x) ≤ count (fun i => i = y) :=
      count_mono fun i t => Classical.byContradiction fun ne => no ⟨i,t,ne⟩
    rw [count_singleton] at le
    omega
  obtain ⟨z,hz,ne⟩ := other
  have dy := ydeg _ hy
  have dz := ydeg _ hz
  have fz : far F P y z := ⟨hz.1,ne,fun e => tf x y z ⟨hy.2,e,F.symm hz.2⟩⟩
  have n' := split_size hy.1 F
  have m' := far_identity tf hy.1
  have := low_mass lo dy
  have child := minimumTwo (ambient s) valid low tf (shrink cap hy.1) (by omega)
    (by omega) fz
  have pos : count (fun i => i = x) ≤ into F (link F P y) z :=
    count_mono fun _ e => e.symm ▸ (show link F P y x ∧ F.adj z x from
      ⟨⟨hx,F.symm hy.2⟩,F.symm hz.2⟩)
  rw [count_singleton] at pos
  have := far_degree fz
  omega

/-- The first row is the cap one lower and the second is two lower.
For nonadjacent roots the residual degree is the original degree
minus the number of common neighbours. -/
structure FloorWindow (F : Host) (P : Set67) (s n m before : Nat)
    (row next : List Nat) : Prop extends FloorCore F P s where
  order : count P = n
  size : mass F P P = 2*(m : Int)
  degrees : ∀ x, P x → 2 ≤ into F P x ∧ into F P x ≤ s ∧ before + into F P x ≤ m
  two : ∀ x, P x → into F P x = 2 → 5 ≤ mass F (link F P x) P
  square : ∀ x y z w, into F P x = 2 → F.adj x y → F.adj x z → y ≠ z →
    F.adj y w → F.adj z w → w = x
  localBound : ∀ x, P x →
    mass F (link F P x) P + val row (n-1-into F P x) ≤ (m : Int)
  remaining : ∀ x, P x → ∀ y, far F P x y →
    mass F (link F P x) P + into F (far F P x) y + val row (n-2-into F P x) ≤ (m : Int)
  common : ∀ x, P x → ∀ y, far F P x y →
    mass F (link F P x) P + mass F (link F (far F P x) y) (far F P x) +
      val next (n-2-into F P x-into F (far F P x) y) ≤ (m : Int)

theorem floor_window {row next : List Nat} {before top : Nat}
    (h : FloorCore F P (s+2)) (sz : count P = n) (em : mass F P P = 2*(m : Int))
    (old : Floor (s+2) (n-1) before) (r : Valid (s+1) row) (p : Valid s next)
    (hi : m ≤ top) (first : LowTest 67 row n top = true)
    (second : LowTest 67 next (n-3) (top-4) = true) :
    FloorWindow F P (s+2) n m before row next := by
  have tf := h.triangleFree
  have cap := h.bound
  have lo (x : V) (hx : P x) := minimumTwo (ambient (s+1)) r first tf cap sz (by omega) hx
  have second' : LowTest 67 next (n-3) (m-4) = true := by
    simp only [LowTest,List.all_eq_true,List.mem_range,decide_eq_true_eq] at second ⊢
    intro i le
    have := second i le
    omega
  refine ⟨h,sz,em,?_,fun _ hx dx => two_mass p tf cap second' sz em lo hx dx,
    fun _ _ _ _ d a b ne => floor_square h d a b ne,?_,?_,?_⟩
  · intro x hx
    obtain ⟨sm,e⟩ := erase_identity hx F
    have := old F tf (without P x) (fun A sub => cap A (fun i t => (sub i t).1)) (by omega)
    exact ⟨lo x hx,deg_upper tf cap x,by omega⟩
  · intro x hx
    have := split_size hx F
    have := r (n-1-into F P x) F tf _ (shrink cap hx) (by omega)
    have := far_identity tf hx
    omega
  · intro x hx y hy
    have := split_size hx F
    have := far_identity tf hx
    obtain ⟨sm,e⟩ := erase_identity hy F
    have := r (n-2-into F P x) F tf (without (far F P x) y)
      (fun A sub => shrink cap hx A (fun i t => (sub i t).1)) (by omega)
    omega
  · intro x hx y hy
    have := split_size hx F
    have := split_size hy F
    have := far_identity tf hx
    have := far_identity tf hy
    have := p (n-2-into F P x-into F (far F P x) y) F tf _ (shrink (shrink cap hx) hy) (by omega)
    omega

end Erdos151.Order67.Master
