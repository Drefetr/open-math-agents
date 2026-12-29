import Init

/-!
A simple incidence decagon in a K₄-free graph has one hub.
An edge is a predicate on vertices. A corner specifies two different
edges of a triangle and their common vertex. Consecutive triangles
through an edge have different third vertices (`Fresh`).
-/
namespace Erdos151.Incidence82

variable {V : Type}

structure Host (V : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ {x}, ¬ adj x x
  free : ∀ {a b c d}, adj a b → adj a c → adj a d →
    adj b c → adj b d → adj c d → False

abbrev Edge (V : Type) := V → Prop

def Pair (E : Edge V) (a b : V) : Prop := ∀ x, E x ↔ x = a ∨ x = b

def Corner (G : Host V) (E F : Edge V) (a : V) : Prop :=
  ∃ c d, Pair E a c ∧ Pair F a d ∧ G.adj a c ∧ G.adj a d ∧ G.adj c d

def Fresh (E F H : Edge V) : Prop := ∀ z, E z → ¬ F z → ¬ H z

variable {G : Host V} {E F H I J : Edge V} {a b c d z : V}

theorem Fresh.rev (h : Fresh E F H) : Fresh H F E :=
  fun v hv hn hu => h v hu hn hv

theorem Corner.left (h : Corner G E F a) : E a := by
  obtain ⟨_, _, e, _⟩ := h
  exact (e a).mpr (.inl rfl)

theorem Corner.rev (h : Corner G E F a) : Corner G F E a := by
  obtain ⟨x, y, e, f, ax, ay, xy⟩ := h
  exact ⟨y, x, f, e, ay, ax, G.symm xy⟩

theorem Corner.near (h : Corner G E F a) (hc : E c) (hz : F z) :
    c = z ∨ G.adj c z := by
  obtain ⟨x, y, e, f, ax, ay, xy⟩ := h
  rcases (e c).mp hc with rfl | rfl <;> rcases (f z).mp hz with rfl | rfl
  · exact .inl rfl
  · exact .inr ay
  · exact .inr (G.symm ax)
  · exact .inr xy

theorem noTurn (h₀ : Corner G E F a) (h₁ : Corner G F H b)
    (h₂ : Corner G H I c) (h₃ : Corner G I J z) (h₄ : Corner G J E d)
    (f₀ : Fresh H F E) (f₁ : Fresh F H I) (f₄ : Fresh F E J) :
    a = b := by
  by_cases eq : a = b
  · exact eq
  have za := h₃.rev.left
  have zb := h₃.left
  have fa := h₀.rev.left
  have fb := h₁.left
  obtain ⟨u, v, eu, fv, au, av, uv⟩ := h₀
  obtain ⟨w, t, fw, ht, bw, bt, wt⟩ := h₁
  have vb : v = b := (((fv b).mp fb).resolve_left (Ne.symm eq)).symm
  have wa : w = a := (((fw a).mp fa).resolve_left eq).symm
  subst v w
  have absent : ¬ G.adj u t := fun ut => G.free av au wt (G.symm uv) bt ut
  have notE : ¬ E b := by
    intro h
    have bu := ((eu b).mp h).resolve_left (Ne.symm eq)
    subst u
    exact G.loopless uv
  have notH : ¬ H a := by
    intro h
    have ha := ((ht a).mp h).resolve_left eq
    subst t
    exact G.loopless wt
  have az := (h₄.rev.near ((eu a).mpr (.inl rfl)) za).resolve_left
    (fun e => f₁ a fa notH (e.symm ▸ zb))
  have bz := (h₂.near ((ht b).mpr (.inl rfl)) zb).resolve_left
    (fun e => f₄ b fb notE (e.symm ▸ za))
  have uz := (h₄.rev.near ((eu u).mpr (.inr rfl)) za).resolve_left (by
    intro e
    subst z
    rcases h₂.near ((ht t).mpr (.inr rfl)) zb with same | tu
    · have nt : ¬ F t := by
        intro h
        rcases (fv t).mp h with e | e
        · subst e
          exact G.loopless wt
        · subst e
          exact G.loopless bt
      exact f₀ t ((ht t).mpr (.inr rfl)) nt ((eu t).mpr (.inr same))
    · exact absent (G.symm tu))
  exact (G.free av au az (G.symm uv) bz uz).elim

/-- All five centres of consecutive column pairs coincide. -/
theorem oneHub (h₀ : Corner G E F a) (h₁ : Corner G F H b)
    (h₂ : Corner G H I c) (h₃ : Corner G I J z) (h₄ : Corner G J E d)
    (f₀ : Fresh E F H) (f₁ : Fresh F H I) (f₂ : Fresh H I J)
    (f₃ : Fresh I J E) (f₄ : Fresh J E F) :
    a = b ∧ b = c ∧ c = z ∧ z = d := by
  exact ⟨noTurn h₀ h₁ h₂ h₃ h₄ f₀.rev f₁ f₄.rev,
         noTurn h₁ h₂ h₃ h₄ h₀ f₁.rev f₂ f₀.rev,
         noTurn h₂ h₃ h₄ h₀ h₁ f₂.rev f₃ f₁.rev,
         noTurn h₃ h₄ h₀ h₁ h₂ f₃.rev f₄ f₂.rev⟩


theorem Corner.unique (h : Corner G E F a) (he : E b) (hf : F b) :
    b = a := by
  obtain ⟨u, v, e, f, _, _, uv⟩ := h
  rcases (e b).mp he with h | h
  · exact h
  rcases (f b).mp hf with h' | h'
  · exact h'
  exact (G.loopless ((h.symm.trans h') ▸ uv : G.adj v v)).elim

/-- E,F are consecutive internal spokes. Two candidate terminal columns
I,J in the same triangle at E and continuing the two fans must coincide. -/
theorem terminal_unique (p : Corner G I E a) (q : Corner G E F a)
    (r : Corner G J E b) (s : Corner G E F b)
    (same : ∀ x, J x → I x ∨ E x) : I = J := by
  have e := q.unique s.left s.rev.left
  subst b
  obtain ⟨u, v, i, _, _, _, _⟩ := p
  obtain ⟨t, w, j, ew, at', _, tw⟩ := r
  have ti : I t := (same t ((j t).mpr (.inr rfl))).resolve_right (by
    intro h
    rcases (ew t).mp h with h' | h'
    · subst h'
      exact G.loopless at'
    · subst h'
      exact G.loopless tw)
  rcases (i t).mp ti with h | h
  · subst h
    exact (G.loopless at').elim
  subst h
  funext x
  exact propext ((i x).trans (j x).symm)

#print axioms oneHub
#print axioms terminal_unique
end Erdos151.Incidence82
