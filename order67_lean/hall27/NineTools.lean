import order67_lean.hall27.NineMass

/-! The graph on missed positions and any one mask has independence
number at most three. A full mask therefore receives distinct unique hits. -/

namespace Erdos151.Order67.LocalHall.NineData
open Reduction Exterior41
variable {F : Host} {W T : Set67} (h : NineData F W T) {a b c u v t s : V}

private theorem grow {P : Set67} {x : V} (no : ¬ P x) :
    count P < count (fun y => y = x ∨ P y) :=
  count_lt (v := x) (fun _ e => .inr e) (.inl rfl) no

private theorem adjoin {P : Set67} {x : V} (i : Independent F P)
    (ok : ∀ y, P y → ¬ F.adj x y) : Independent F (fun y => y = x ∨ P y) := by
  rintro y z (rfl|hy) (rfl|hz)
  · exact F.loopless _
  · exact ok z hz
  · exact fun e => ok y hy (F.symm e)
  · exact i y z hy hz

include h
theorem force_edge (wa : W a) (wb : W b) (wc : W c) (wu : W u) (wv : W v)
    (ab : a ≠ b) (ac : a ≠ c) (au : a ≠ u) (av : a ≠ v) (bc : b ≠ c) (bu : b ≠ u)
    (bv : b ≠ v) (cu : c ≠ u) (cv : c ≠ v) (uv : u ≠ v)
    (nab : ¬ F.adj a b) (nac : ¬ F.adj a c) (nau : ¬ F.adj a u) (nav : ¬ F.adj a v)
    (nbc : ¬ F.adj b c) (nbu : ¬ F.adj b u) (nbv : ¬ F.adj b v)
    (ncu : ¬ F.adj c u) (ncv : ¬ F.adj c v) : F.adj u v := by
  apply Classical.byContradiction
  intro nuv
  let V1 := fun i => i = v
  let V2 := fun i => i = u ∨ V1 i
  let V3 := fun i => i = c ∨ V2 i
  let V4 := fun i => i = b ∨ V3 i
  let V5 := fun i => i = a ∨ V4 i
  have i1 : Independent F V1 := by intro i j a b; rw [show i = v from a,show j = v from b]; exact F.loopless _
  have i2 : Independent F V2 := adjoin i1 (by intro j e; rw [show j = v from e]; exact nuv)
  have i3 : Independent F V3 := adjoin i2 (by intro j e; simp only [V1,V2] at e; rcases e with eq|eq <;> rw [eq] <;> assumption)
  have i4 : Independent F V4 := adjoin i3 (by intro j e; simp only [V1,V2,V3] at e; rcases e with eq|eq|eq <;> rw [eq] <;> assumption)
  have i5 : Independent F V5 := adjoin i4 (by intro j e; simp only [V1,V2,V3,V4] at e; rcases e with eq|eq|eq|eq <;> rw [eq] <;> assumption)
  have cap := h.alpha V5 (by intro j e; simp only [V1,V2,V3,V4,V5] at e; rcases e with eq|eq|eq|eq|eq <;> rw [eq] <;> assumption) i5
  have e1 : count V1 = 1 := count_singleton _
  have e2 : count V1 < count V2 := grow uv
  have e3 : count V2 < count V3 := grow (fun e => e.elim cu cv)
  have e4 : count V3 < count V4 := grow (fun e => e.elim bc (fun f => f.elim bu bv))
  have e5 : count V4 < count V5 := grow (fun e => e.elim ab (fun f =>
    f.elim ac (fun g => g.elim au av)))
  omega

theorem mask_diff (tt : T t) (ts : T s) (ne : t ≠ s) (mu : L F W t u)
    (mv : L F W s v) : u ≠ v := by
  rintro rfl
  exact ne (one (A := L F T _) (show into F T _ ≤ 1 from
    Nat.le_of_not_lt fun m => h.no ⟨_,mu.1,m⟩) ⟨tt,F.symm mu.2⟩ ⟨ts,F.symm mv.2⟩)

theorem mask_pos (tt : T t) (size : count (L F W t) = 3)
    (ra : missed F W T a) : 1 ≤ into F (L F W t) a := by
  apply Classical.byContradiction
  intro small
  have p := h.mask_alpha tt (fun i => i = a ∨ L F W t i)
    (fun i x => x.elim (fun e => .inl (e.symm ▸ ra)) (fun k => .inr k))
    (adjoin (fun i j m n e => h.tf t i j ⟨m.2,e,F.symm n.2⟩) (by
      intro y my ay
      have pos : count (fun i => i = y) ≤ into F (L F W t) a :=
        count_mono fun _ e => e.symm ▸ And.intro my ay
      rw [count_singleton] at pos
      exact small pos))
  have e := grow (P := L F W t) (x := a) (fun x => ra.2 t tt x.2)
  exact Nat.not_lt_of_ge (size.symm ▸ p) e

theorem single_diff (tt : T t) (size : count (L F W t) = 3)
    (ra : missed F W T a) (rb : missed F W T b) (ab : a ≠ b)
    (sa : into F (L F W t) a = 1) (sb : into F (L F W t) b = 1)
    (mu : L F W t u) (mv : L F W t v) (au : F.adj a u) (bv : F.adj b v) : u ≠ v := by
  intro eq
  let D := fun i => L F W t i ∧ i ≠ u
  let X := fun i => i = b ∨ D i
  let Y := fun i => i = a ∨ X i
  have c := count_cover_le (S := D) (T := fun i => i = u) (U := L F W t)
    (fun i p => (Classical.em (i = u)).symm.imp_left (fun d => ⟨p,d⟩))
  rw [count_singleton,size] at c
  have iD : Independent F D := fun i j p q e => h.tf t i j ⟨p.1.2,e,F.symm q.1.2⟩
  have iX : Independent F X := adjoin iD (fun i d e =>
    d.2 ((one (A := L F (L F W t) b) (Nat.le_of_eq sb) ⟨d.1,e⟩ ⟨mv,bv⟩).trans eq.symm))
  have iY : Independent F Y := adjoin iX (fun i d e => d.elim
    (fun f => h.tf u a b ⟨F.symm au,f ▸ e,eq.symm ▸ bv⟩)
    (fun m => m.2 (one (A := L F (L F W t) a) (Nat.le_of_eq sa) ⟨m.1,e⟩ ⟨mu,au⟩)))
  have lim := h.mask_alpha tt Y (fun _ d => d.elim (fun f => .inl (f.symm ▸ ra))
    (fun k => k.elim (fun f => .inl (f.symm ▸ rb)) (fun l => .inr l.1))) iY
  have e1 : count D < count X := grow (fun d => rb.2 t tt d.1.2)
  have e2 : count X < count Y := grow (fun d => d.elim ab (fun p => ra.2 t tt p.1.2))
  omega

end Erdos151.Order67.LocalHall.NineData
