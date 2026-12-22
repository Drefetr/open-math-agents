import order67_lean.master.Floor29

/-! A critical graph has no separating vertex in any component.
The same count also gives a split of the independence bound if the
two sides are completely disjoint. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical
variable {F : Host} {P A B : Set67} {s : Nat} {v x y : V}

structure Split (F : Host) (P A B : Set67) : Prop where
  left : ∀ i, A i → P i
  right : ∀ i, B i → P i
  cover : ∀ i, P i → A i ∨ B i
  sep : ∀ i, A i → ¬ B i
  anti : ∀ i j, A i → B j → ¬ F.adj i j

theorem Split.swap (a : Split F P A B) : Split F P B A :=
  ⟨a.right,a.left,fun i h => (a.cover i h).symm,fun i h u => a.sep i u h,
    fun i j hi hj e => a.anti j i hj hi (F.symm e)⟩

theorem Split.add (a : Split F P A B) : count A + count B = count P :=
  Nat.le_antisymm (count_disjoint_le a.left a.right a.sep) (count_cover_le a.cover)

theorem Split.sum {U V : Set67} (a : Split F P A B)
    (l : ∀ i, U i → A i) (r : ∀ i, V i → B i)
    (p : Independent F U) (q : Independent F V) :
    Independent F (fun i => U i ∨ V i) := by
  rintro i j (hi|hi) (hj|hj)
  · exact p i j hi hj
  · exact a.anti _ _ (l _ hi) (r _ hj)
  · exact a.swap.anti _ _ (r _ hi) (l _ hj)
  exact q i j hi hj

theorem maximum (F : Host) (P : Set67) :
    ∃ U, (∀ i, U i → P i) ∧ Independent F U ∧ Bound F P (count U) := by
  obtain ⟨U,⟨sub,ind⟩,hi⟩ := minimise (fun U => count P - count U)
    (fun U => (∀ i, U i → P i) ∧ Independent F U) (fun _ => False)
    ⟨fun _ h => h.elim,fun _ _ h => h.elim⟩
  refine ⟨U,sub,ind,?_⟩
  intro S h e
  have := hi S ⟨h,e⟩
  have := count_mono h
  omega

theorem Split.alphas (a : Split F P A B) (cap : Bound F P s)
    (pa : 0 < count A) (pb : 0 < count B) :
    ∃ k, 1 ≤ k ∧ k < s ∧ Bound F A k ∧ Bound F B (s-k) := by
  obtain ⟨U,u,hi,b⟩ := maximum F A
  obtain ⟨T,t,hj,c⟩ := maximum F B
  have low {S : Set67} (p : 0 < count S) {k} (f : Bound F S k) : 1 ≤ k := by
    obtain ⟨x,hx⟩ := member p
    have z := f (fun i => i = x) (fun _ e => e.symm ▸ hx)
      (by rintro i j rfl rfl; exact F.loopless _)
    rw [count_singleton] at z
    exact z
  have hi' := cap _ (fun i h => h.elim (fun l => a.left i (u i l))
      (fun r => a.right i (t i r))) (a.sum u t hi hj)
  have e : count U + count T ≤ count (fun i => U i ∨ T i) :=
    count_disjoint_le (fun _ => Or.inl) (fun _ => Or.inr)
      (fun i x y => a.sep i (u i x) (t i y))
  have := low pb c
  have := Nat.le_trans e hi'
  exact ⟨count U,low pa b,by omega,b,fun S r p => by have := c S r p; omega⟩

theorem Split.mass_le (a : Split F P A B) : mass F A A + mass F B B ≤ mass F P P := by
  unfold mass
  rw [←total_add]
  apply total_le
  intro i
  by_cases ha : A i
  · have e : into F A i ≤ into F P i := count_mono fun j h => ⟨a.left j h.1,h.2⟩
    simp [keep,ha,a.sep i ha,a.left i ha,e]
  by_cases hb : B i
  · have e : into F B i ≤ into F P i := count_mono fun j h => ⟨a.right j h.1,h.2⟩
    simp [keep,ha,hb,a.right i hb,e]
  simp only [keep,if_neg ha,if_neg hb]
  split <;> omega

/-- At either side of a purported articulation, the other side
has a maximum independent set avoiding the articulation's neighbours. -/
theorem Split.remote (a : Split F (without P v) A B)
    (f : FloorCore F P s) (va : F.adj v x) (ax : A x) :
    ∃ T, (∀ i, T i → B i) ∧ Independent F T ∧ Bound F B (count T) ∧
      ∀ i, T i → ¬ F.adj v i := by
  obtain ⟨I,sz,ind,sub,_⟩ := f.pair v x va
  let U := fun i => A i ∧ (I i ∨ i = x)
  let T := fun i => B i ∧ I i
  have lb : count I + 1 ≤ count U + count T := by
    have e : count I + count (fun i => i = x) ≤ count (fun i => I i ∨ i = x) :=
      count_disjoint_le (fun _ => Or.inl) (fun _ => Or.inr) (fun i h => (sub i h).2.2.1)
    rw [count_singleton] at e
    apply Nat.le_trans e
    apply count_cover_le
    rintro i (hi|rfl)
    · exact (a.cover i ⟨(sub i hi).1.1,(sub i hi).1.2.1⟩).imp
        (fun h => ⟨h,.inl hi⟩) (fun h => ⟨h,hi⟩)
    exact .inl ⟨ax,.inr rfl⟩
  have ui : Independent F U := by
    rintro i j ⟨_,hi|rfl⟩ ⟨_,hj|rfl⟩
    · exact ind i j hi hj
    · exact fun e => (sub i hi).2.2.2 (F.symm e)
    · exact (sub j hj).2.2.2
    exact F.loopless _
  refine ⟨T,fun _ h => h.1,fun _ _ u t => ind _ _ u.2 t.2,?_,
    fun _ h => (sub _ h.2).1.2.2⟩
  intro S r p
  have cap := f.bound _ (fun i h => (h.elim (fun u => a.left i u.1)
      (fun t => a.right i (r i t))).1) (a.sum (fun _ h => h.1) r ui p)
  have e : count U + count S ≤ count (fun i => U i ∨ S i) :=
    count_disjoint_le (fun _ => Or.inl) (fun _ => Or.inr)
      (fun i x y => a.sep i x.1 (r i y))
  have := Nat.le_trans e cap
  omega

def NoArticulation (F : Host) (P : Set67) : Prop :=
  ∀ v A B, Split F (without P v) A B → ∀ x y, A x → B y → F.adj v x → ¬ F.adj v y

theorem no_cut_vertex (f : FloorCore F P s) : NoArticulation F P := by
  intro v A B a x y ax by' vx vy
  obtain ⟨T,t,ti,tb,tn⟩ := a.remote f vx ax
  obtain ⟨U,u,ui,ub,un⟩ := a.swap.remote f vy by'
  obtain ⟨I,sz,ind,sub,_⟩ := f.pair v x vx
  let R := fun i => I i ∨ i = x
  have ri : Independent F R := by
    rintro i j (hi|rfl) (hj|rfl)
    · exact ind i j hi hj
    · exact fun e => (sub i hi).2.2.2 (F.symm e)
    · exact (sub j hj).2.2.2
    exact F.loopless _
  let W := fun i => U i ∨ T i
  have hi : count R ≤ count U + count T := by
    have p := ub (fun i => A i ∧ R i) (fun _ h => h.1) (fun _ _ i j => ri _ _ i.2 j.2)
    have q := tb (fun i => B i ∧ R i) (fun _ h => h.1) (fun _ _ i j => ri _ _ i.2 j.2)
    apply Nat.le_trans (count_cover_le ?_) (Nat.add_le_add p q)
    intro i h
    have m : without P v i := h.elim (fun t => ⟨(sub i t).1.1,(sub i t).1.2.1⟩)
      (fun e => e.symm ▸ a.left x ax)
    exact (a.cover i m).imp (fun z => ⟨z,h⟩) (fun z => ⟨z,h⟩)
  have lb : count I + count (fun i => i = x) ≤ count R :=
    count_disjoint_le (fun _ => Or.inl) (fun _ => Or.inr) (fun i h => (sub i h).2.2.1)
  have sum : count U + count T ≤ count W :=
    count_disjoint_le (fun _ => Or.inl) (fun _ => Or.inr) (fun i e g => a.sep i (u i e) (t i g))
  have add : count W + count (fun i => i = v) ≤ count (fun i => W i ∨ i = v) :=
    count_disjoint_le (fun _ => Or.inl) (fun _ => Or.inr)
      (fun i h => h.elim (fun b => (a.left i (u i b)).2) (fun b => (a.right i (t i b)).2))
  have cap := f.bound (fun i => W i ∨ i = v)
    (fun i h => h.elim (fun h => h.elim (fun p => (a.left i (u i p)).1)
      (fun p => (a.right i (t i p)).1)) (fun e => e.symm ▸ (f.onSet _ _ vx).1)) (by
      rintro i j (hi|rfl) (hj|rfl)
      · exact a.sum u t ui ti _ _ hi hj
      · exact fun e => hi.elim (fun b => un i b (F.symm e)) (fun b => tn i b (F.symm e))
      · exact hj.elim (un j) (tn j)
      exact F.loopless _)
  rw [count_singleton] at add lb
  have := Nat.le_trans add cap
  omega

end Erdos151.Order67.Master.Sparse
