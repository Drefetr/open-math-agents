import order67_lean.host38.Counts

/-! The mixed placement. All marks and bare labels come from the reduced host. -/
namespace Erdos151.Order67.Host38
open Reduction
open scoped Classical
noncomputable section

def positive (G : Net) : Domain := fun x => ∃ z, (marked G).adj x z
def p (G : Net) (y : V) := count (fun x => G.adj y x ∧ positive G x)
def users (G : Net) (y : V) : Domain := fun x => positive G x ∧ ¬G.adj y x
def others (G : Net) (y : V) : Domain := fun x => outside G y x ∧ ¬positive G x
def pureAnchors (G : Net) (y : V) : Domain := fun x => G.adj y x ∧ ¬positive G x
def zeros (G : Net) (y : V) : Domain :=
  fun x => users G y x ∧ ∀ w, G.adj y w → ¬Bare G x w

/-- The local slice of placement data. The 29 actives are the support of the
witness union. Spanning concerns each individual witness, independently. -/
structure MixedRoot (G : Net) (y : V) : Prop where
  cap : Cap G
  activeSize : supportSize G = 29
  posSize : count (positive G) = 30
  span : ∀ Q, Witness G Q → ∀ x, active G x → ∃ z, Q.adj x z
  pure : ¬positive G y
  deg : degree G y = 13
  anchors : p G y = 4

variable {G : Net} {y : V} {S : Domain}

theorem active_pos (h : active G y) : positive G y := by
  obtain ⟨z,e⟩ := h
  exact ⟨z, critical_sub G e⟩

theorem pure_bare (h : ¬positive G y) {x : V} (e : G.adj y x) :
    Bare G y x := ⟨e,fun c => h ⟨x,e,c⟩⟩

theorem MixedRoot.ind (r : MixedRoot G y) : Independent G (G.adj y) := by
  intro a b ha hb e
  exact r.pure ⟨a, (show Tri G y a b from ⟨ha,e,G.symm hb⟩).mark⟩

theorem MixedRoot.no_zero (r : MixedRoot G y) : count (zeros G y) = 0 := by
  apply count_empty
  rintro x ⟨⟨_,hx⟩,miss⟩
  let U := fun a => G.adj y a ∨ a = x
  have safe : Safe G U := by
    constructor
    · rintro a (ha|rfl) b (hb|rfl) c (hc|rfl) t
      · exact r.ind ha hb t.1
      · exact r.ind ha hb t.1
      · exact r.ind hc ha t.2.2
      · exact G.loopless _ t.2.1
      · exact r.ind hb hc t.2.1
      · exact G.loopless _ t.2.2
      · exact G.loopless _ t.1
      · exact G.loopless _ t.1
    · rintro a (ha|rfl) b (hb|rfl) e
      · exact r.ind ha hb e.1
      · exact miss _ ha ⟨G.symm e.1,fun ⟨z,zx,za⟩ => e.2 ⟨z,za,zx⟩⟩
      · exact miss _ hb e
      · exact G.loopless _ e.1
  have l : degree G y < count U := count_lt (fun _ h => Or.inl h) (.inr rfl) hx
  exact (Nat.not_lt.mpr (r.cap U safe)) (r.deg ▸ l)

theorem rest_size (inS : S y) (neigh : ∀ x, G.adj y x → S x) :
    count (fun x => S x ∧ outside G y x) + degree G y + 1 = count S := by
  let U := fun x => S x ∧ ¬G.adj y x
  have a : degree G y + count U = count S := by
    apply Nat.le_antisymm
    · exact count_disjoint_le neigh (fun _ h => h.1) (fun _ h k => k.2 h)
    · exact count_cover_le (fun x h => (Classical.em (G.adj y x)).imp id (And.intro h))
  have b : count (fun x => S x ∧ outside G y x) + count (fun x => x = y) = count U := by
    apply Nat.le_antisymm
    · exact count_disjoint_le (fun _ h => ⟨h.1,h.2.2⟩)
        (fun _ e => e.symm ▸ (show U y from ⟨inS,G.loopless y⟩))
        (fun _ h => h.2.1)
    · exact count_cover_le (fun x h => (Classical.em (x = y)).symm.imp
        (fun ne => ⟨h.1,ne,h.2⟩) id)
  rw [count_singleton] at b
  omega

theorem users_eq (r : MixedRoot G y) :
    users G y = fun x => outside G y x ∧ positive G x := by
  funext x
  exact propext ⟨fun h => ⟨⟨fun e => r.pure (e ▸ h.1),h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

theorem MixedRoot.sizes (r : MixedRoot G y) :
    count (outside G y) = 53 ∧ count (users G y) = 26 ∧
    count (others G y) = 27 ∧ count (pureAnchors G y) = 9 := by
  have a := rest_size (S := allV) (G := G) (y := y) trivial (fun _ _ => trivial)
  rw [show count allV = 67 from count_all 67,r.deg] at a
  simp only [allV,true_and] at a
  have b : p G y + count (users G y) = count (positive G) := by
    unfold p users
    rw [show (fun x => G.adj y x ∧ positive G x) = (fun x => positive G x ∧ G.adj y x)
      from funext fun _ => propext and_comm]
    exact split_count _ _
  rw [r.anchors, r.posSize] at b
  have c := split_count (outside G y) (positive G)
  rw [← users_eq r] at c
  have j : p G y + count (pureAnchors G y) = degree G y := split_count _ _
  rw [r.anchors,r.deg] at j
  change count (outside G y) + 13 + 1 = 67 at a
  have h : count (outside G y) = 53 := by omega
  have k : count (users G y) = 26 := by omega
  rw [h,k] at c
  change 26 + count (others G y) = 53 at c
  exact ⟨h,k,by omega,by omega⟩

theorem MixedRoot.active_anchor (r : MixedRoot G y) : ∃ x, G.adj y x ∧ active G x := by
  apply Classical.byContradiction
  intro miss
  have bad : supportSize G + p G y ≤ count (positive G) :=
    count_disjoint_le (fun _ h => active_pos h) (fun _ h => h.2)
      (fun x h u => miss ⟨x,u.1,h⟩)
  rw [r.activeSize,r.anchors,r.posSize] at bad
  omega

abbrev Colour := V → V → Bool
def inherited (G : Net) (y : V) := within (marked G) (outside G y)

theorem MixedRoot.colour (r : MixedRoot G y) : Colourable (inherited G y) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨Q,le,m⟩ := exists_minimal bad
  have w : Witness G Q := ⟨fun _ _ e => (le e).1,m⟩
  obtain ⟨x,hx,activeX⟩ := r.active_anchor
  obtain ⟨z,e⟩ := r.span Q w x activeX
  exact (le e).2.1.2 hx

def keep (G : Net) (y : V) (c : Colour) (good : Good (inherited G y) c)
    (b : Bool) : Net where
  adj x z := outside G y x ∧ outside G y z ∧
    (Bare G x z ∨ (marked G).adj x z ∧ c x z = b)
  symm := by
    rintro x z ⟨hx,hz,e|⟨e,h⟩⟩
    · exact ⟨hz,hx,.inl ⟨G.symm e.1,fun ⟨a,i,j⟩ => e.2 ⟨a,j,i⟩⟩⟩
    · exact ⟨hz,hx,.inr ⟨(marked G).symm e,(good.1 z x).trans h⟩⟩
  loopless := by
    rintro x ⟨_,_,e|⟨e,_⟩⟩ <;> exact G.loopless x e.1

variable {c : Colour} (good : Good (inherited G y) c) (b : Bool)

theorem keep_on : On (keep G y c good b) (outside G y) := fun _ _ e => e.1

theorem keep_sub : Reduction.Sub (keep G y c good b) G := by
  rintro _ _ ⟨_,_,e|⟨e,_⟩⟩ <;> exact e.1

theorem keep_tf : TF (keep G y c good b) := by
  have side {x z u : V} (t : Tri (keep G y c good b) x z u) :
      (inherited G y).adj x z ∧ c x z = b := by
    have e := (t.mono (keep_sub good b)).mark
    exact ⟨⟨e,t.1.1,t.1.2.1⟩,
      (t.1.2.2.resolve_left fun a => a.2 e.2).2⟩
  intro x z u t
  obtain ⟨a,ha⟩ := side t
  obtain ⟨f,hf⟩ := side t.rotate
  obtain ⟨g,hg⟩ := side t.rotate.rotate
  exact good.2 x z u a f g ⟨ha.trans hf.symm,hf.trans hg.symm⟩

theorem keep_safe (sub : ∀ x, S x → outside G y x) (ind : Independent (keep G y c good b) S) :
    Safe G S := by
  have side {x z u : V} (hx : S x) (hz : S z) (t : Tri G x z u) :
      (inherited G y).adj x z ∧ c x z ≠ b :=
    ⟨⟨t.mark,sub x hx,sub z hz⟩,
      fun e => ind hx hz ⟨sub x hx,sub z hz,.inr ⟨t.mark,e⟩⟩⟩
  constructor
  · intro x hx z hz u hu t
    obtain ⟨a,ha⟩ := side hx hz t
    obtain ⟨f,hf⟩ := side hz hu t.rotate
    obtain ⟨g,hg⟩ := side hu hx t.rotate.rotate
    exact good.2 x z u a f g (by cases b <;> simp_all)
  · exact fun x hx z hz e => ind hx hz ⟨sub x hx,sub z hz,.inl e⟩

theorem keep_alpha (cap : Cap G) : Alpha (keep G y c good b) (outside G y) 12 := by
  intro T sub ind
  have s := keep_safe good b sub ind
  let U := fun x => T x ∨ x = y
  have no (x) (hx : U x) : ¬G.adj y x :=
    hx.elim (fun h => (sub x h).2) (fun e => e.symm ▸ G.loopless y)
  have safe : Safe G U := by
    constructor
    · intro x hx z hz u hu t
      exact s.1 x (hx.resolve_right (by rintro rfl; exact no _ hz t.1))
        z (hz.resolve_right (by rintro rfl; exact no _ hu t.2.1))
        u (hu.resolve_right (by rintro rfl; exact no _ hx t.2.2)) t
    · intro x hx z hz e
      exact s.2 x (hx.resolve_right (by rintro rfl; exact no _ hz e.1))
        z (hz.resolve_right (by rintro rfl; exact no _ hx (G.symm e.1))) e
  have size : count T < count U := count_lt (fun _ h => Or.inl h) (.inr rfl)
    (fun h => (sub y h).1 rfl)
  have := cap U safe
  omega

end
end Erdos151.Order67.Host38
