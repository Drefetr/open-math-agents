import order67_lean.hall27.TenRepeat
import order67_lean.hall27.Eleven
import order67_lean.hall27.Density

/-! At ten anchors and eight positions, every three members of one
private group have a repeated hit. The proof uses no list of bases. -/

namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

variable {F : Host} {A W T : Set67} {B : V → Set67} {x y : V}

private theorem add_independent {M : Set67} (ind : Independent F M)
    (no : ∀ i, M i → ¬ F.adj y i) : Independent F (fun t => t = y ∨ M t) := by
  rintro i j (rfl|a) (rfl|b)
  · exact F.loopless _
  · exact no _ b
  · exact fun e => no _ a (F.symm e)
  · exact ind _ _ a b

private theorem mass_cap {D : Set67} {k : Nat} (sub : ∀ t, T t → into F D t ≤ k) :
    mass F D T ≤ (count T : Int) * k := by
  rw [mass_symm,← total_keep]
  apply total_le
  intro t
  by_cases ht : T t
  · simp only [keep,if_pos ht]
    exact Int.ofNat_le.mpr (sub t ht)
  · simp [keep,ht]

private theorem mass_lower {D : Set67} (covers : ∀ v, D v → ∃ t, T t ∧ F.adj v t) :
    (count D : Int) ≤ mass F D T := by
  rw [← indicator]
  apply total_le
  intro v
  by_cases dv : D v
  · obtain ⟨t,a⟩ := covers v dv
    have one : count (fun i => i = t) ≤ into F T v := count_mono fun _ e => e.symm ▸ a
    rw [count_singleton] at one
    simp only [keep,if_pos dv]
    exact Int.ofNat_le.mpr one
  · simp [keep,dv]

/-- If the masks are disjoint, each mask is independent and joins the
other two group members. Thus each mask has at most two positions. A
position missed by all masks then bounds its antineighbours even more. -/
theorem disjoint_triple_gap (tf : ∀ i j k, ¬ Tri F i j k) (z : 7 ≤ count W)
    (ht : ∀ C U : Set67, (∀ b, C b → T b) → (∀ y, U y → W y) → Independent F U →
      (∀ b y, C b → U y → ¬ F.adj b y) → count C + count U ≤ 4)
    (n : count T = 3) (no : ¬ ∃ y, W y ∧ 2 ≤ into F T y) :
    ∃ y, W y ∧ (∀ t, T t → ¬ F.adj y t) ∧ count W ≤ 4 + into F W y := by
  have join {C M : Set67} (sub : ∀ t, C t → T t) (inside : ∀ t, M t → W t)
      (ind : Independent F M) (miss : ∀ t u, M t → C u → ¬ F.adj t u) :
      count C + count M ≤ 4 :=
    ht _ _ sub inside ind (fun u t a b e => miss t u b a (F.symm e))
  let J := fun t i => T i ∧ i ≠ t
  have jsize (t) : 2 ≤ count (J t) := by
    have cov := count_cover_le (S := J t) (T := fun i => i = t) (U := T)
      (fun i a => (Classical.em (i = t)).symm.imp_left (fun ne => ⟨a,ne⟩))
    rw [count_singleton] at cov
    omega
  have avoid (t) (tt : T t) (v) (lv : L F W t v) (i) (ji : J t i) : ¬ F.adj v i := by
    intro vi
    have small : into F T v ≤ 1 := Nat.le_of_not_lt (fun many => no ⟨v,lv.1,many⟩)
    exact ji.2 (one (A := L F T v) small ⟨ji.1,vi⟩ ⟨tt,F.symm lv.2⟩)
  have masks (t) : Independent F (L F W t) :=
    fun i j a b e => tf t i j ⟨a.2,e,F.symm b.2⟩
  have two (t) (tt : T t) : into F W t ≤ 2 := by
    have q := join (C := J t) (fun _ a => a.1) (M := L F W t)
      (fun _ a => a.1) (masks t) (fun i j a b => avoid t tt i a j b)
    have := jsize t
    change count (L F W t) ≤ 2
    omega
  have gap : ∃ y, W y ∧ ∀ t, T t → ¬ F.adj y t := by
    apply Classical.byContradiction
    intro full
    have low : (count W : Int) ≤ mass F W T := by
      apply mass_lower
      intro v wv
      exact Classical.byContradiction fun miss =>
        full ⟨v,wv,fun t tt e => miss ⟨t,tt,e⟩⟩
    have up := mass_cap two
    rw [n] at up
    omega
  obtain ⟨y,wy,gap⟩ := gap
  let D := fun i => W i ∧ i ≠ y ∧ ¬ F.adj y i
  have cap (t) (tt : T t) : into F D t ≤ 1 := by
    let M := L F D t
    let R : Set67 := fun i => i = y ∨ M i
    have ext := join (C := J t) (fun _ a => a.1)
      (M := R)
      (fun i a => a.elim (fun e => e.symm ▸ wy) (fun b => b.1.1))
      (add_independent (fun i j a b =>
        masks t i j ⟨a.1.1,a.2⟩ ⟨b.1.1,b.2⟩) (fun _ a => a.1.2.2))
      (fun i j a b => a.elim (fun e => e.symm ▸ gap j b.1)
        (fun c => avoid t tt i ⟨c.1.1,c.2⟩ j b))
    have add : count M < count R :=
      count_lt (v := y) (fun _ a => .inr a) (.inl rfl) (fun a => a.1.2.1 rfl)
    have := jsize t
    change count M ≤ 1
    omega
  have cover : ∀ i, D i → ∃ t, T t ∧ F.adj i t := by
    intro i di
    apply Classical.byContradiction
    intro miss
    let R : Set67 := fun j => j = y ∨ j = i
    have ext := join (C := T) (fun _ a => a) (M := R)
      (fun _ a => a.elim (fun e => e.symm ▸ wy) (fun e => e.symm ▸ di.1))
      (add_independent (by rintro _ _ rfl rfl; exact F.loopless _)
        (fun _ e => e.symm ▸ di.2.2))
      (by
        rintro _ t (rfl|rfl) tt
        · exact gap t tt
        · exact fun e => miss ⟨t,tt,e⟩)
    have en : count (fun j => j = i) < count R :=
      count_lt (v := y) (fun _ a => .inr a) (.inl rfl) (Ne.symm di.2.1)
    rw [count_singleton] at en
    omega
  have low := mass_lower cover
  have up := mass_cap cap
  rw [n] at up
  have cov := count_cover_le (S := fun i => i = y) (T := fun i => L F W y i ∨ D i)
    (U := W) (fun i a => (Classical.em (i = y)).imp_right fun ne =>
      (Classical.em (F.adj y i)).imp (fun e => ⟨a,e⟩) (fun b => ⟨a,ne,b⟩))
  rw [count_singleton] at cov
  have sum := count_cover_le (S := L F W y) (T := D) (U := fun i => L F W y i ∨ D i)
    (fun _ a => a)
  refine ⟨y,wy,gap,?_⟩
  change count W ≤ 4 + count (L F W y)
  omega

theorem triple_repeat_eight_core (tf : ∀ i j k, ¬ Tri F i j k) (α : SmallAlpha F W 3)
    (z : 8 ≤ count W)
    (ht : ∀ C U : Set67, (∀ b, C b → T b) → (∀ y, U y → W y) → Independent F U →
      (∀ b y, C b → U y → ¬ F.adj b y) → count C + count U ≤ 4)
    (n : count T = 3) : ∃ y, W y ∧ 2 ≤ into F T y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨y,_,_,bound⟩ := disjoint_triple_gap tf (by omega : 7 ≤ count W) ht n no
  have deg : into F W y ≤ 3 := α (L F W y) (fun _ a => a.1)
    (fun i j a b e => tf y i j ⟨a.2,e,F.symm b.2⟩)
  omega

theorem triple_repeat_eight (h : GroupData F A W B) (d : count A = 10) (z : 8 ≤ count W)
    (ax : A x) (sub : ∀ t, T t → B x t) (n : count T = 3) :
    ∃ y, W y ∧ 2 ≤ into F T y := by
  have a := base_alpha h
  rw [d] at a
  apply triple_repeat_eight_core h.triangleFree a z _ n
  intro C U c u ind avoid
  have := one_group h ax (C := C) (fun t b => sub t (c t b)) u ind avoid
  omega

/-- The original 24-unit upper bound, using the sharp eight-position
density estimate. This also suffices for the weaker 27-unit row. -/
theorem ten_eight (h : GroupData F A W B) (d : count A = 10) (z : count W = 8) :
    budget A B ≤ 24 := by
  have a := base_alpha h
  rw [d] at a
  have e := density8 h.triangleFree a z
  have b := budget_charge h (fun _ ax => repeat_charge (fun _ sub n =>
    triple_repeat_eight h d (Nat.le_of_eq z.symm) ax sub n))
  rw [d,z] at b
  omega

end Erdos151.Order67.LocalHall
