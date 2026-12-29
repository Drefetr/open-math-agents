import Rank

/-! The old labels form the entire left summand. No inherited edge or
    contact constraints on the right summand are implicit. -/
namespace Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Direct

variable {α β : Type}

abbrev allV {α : Type} : α → Prop := fun _ => True

def Good (d : Enumeration α) (C : Nat) (K : α → α → Prop) : Prop :=
  Host K ∧ TriangleFreeOn K allV ∧ Capped K d.card C allV

def graph (K : α → α → Prop) (L : β → β → Prop) (R : β → α → Prop) :
    Sum α β → Sum α β → Prop
  | .inl x, .inl y => K x y
  | .inl x, .inr i => R i x
  | .inr i, .inl x => R i x
  | .inr i, .inr j => L i j

variable {K : α → α → Prop} {L : β → β → Prop} {R : β → α → Prop}
    {d : Enumeration α} {e : Enumeration β} {C : Nat}

theorem graph_host (hk : Host K) (hl : Host L) : Host (graph K L R) := by
  constructor
  · rintro (x|i) (y|j) h
    · exact hk.symm x y h
    · exact h
    · exact h
    · exact hl.symm i j h
  · rintro (x|i)
    · exact hk.irr x
    · exact hl.irr i

theorem graph_host_iff : Host (graph K L R) ↔ Host K ∧ Host L := by
  constructor
  · intro h
    exact ⟨⟨fun x y => h.symm (.inl x) (.inl y), fun x => h.irr (.inl x)⟩,
      ⟨fun i j => h.symm (.inr i) (.inr j), fun i => h.irr (.inr i)⟩⟩
  · exact fun h => graph_host h.1 h.2

/-- Every simple graph on these labels has exactly this form. -/
theorem decompose {A : Sum α β → Sum α β → Prop} (h : Host A) :
    graph (fun x y => A (.inl x) (.inl y)) (fun i j => A (.inr i) (.inr j))
      (fun i x => A (.inr i) (.inl x)) = A := by
  funext a b
  cases a <;> cases b
  · rfl
  · exact propext ⟨h.symm _ _, h.symm _ _⟩
  · rfl
  · rfl

theorem independent_iff (U : Sum α β → Prop) :
    Independent (graph K L R) U ↔
      Independent L (fun i => U (.inr i)) ∧ Independent K (fun x => U (.inl x)) ∧
      ∀ i, U (.inr i) → Apart (fun x => U (.inl x)) (R i) := by
  constructor
  · intro h
    exact ⟨fun i j => h (.inr i) (.inr j), fun x y => h (.inl x) (.inl y),
      fun i hi x hx => h (.inr i) (.inl x) hi hx⟩
  · rintro ⟨s, t, a⟩ (x|i) (y|j) hx hy
    · exact t x y hx hy
    · exact a j hy x hx
    · exact a i hx y hy
    · exact s i j hx hy

theorem cap_iff :
    Capped (graph K L R) (d.sum e).card C allV ↔
      ∀ S I, Independent L S → Independent K I →
        (∀ i, S i → Apart I (R i)) → d.card I + e.card S ≤ C := by
  constructor
  · intro cap S I s t a
    have h := cap (Sum.elim I S) (fun _ _ => trivial)
      ((independent_iff _).mpr ⟨s, t, a⟩)
    rw [Enumeration.card_sum] at h
    exact h
  · intro test U _ u
    obtain ⟨s, t, a⟩ := (independent_iff _).mp u
    rw [Enumeration.card_sum]
    exact test _ _ s t a

theorem triangle_iff :
    TriangleFreeOn (graph K L R) allV ↔ TriangleFreeOn K allV ∧
      TriangleFreeOn L allV ∧ (∀ i, Independent K (R i)) ∧
      (∀ i j, L i j → Apart (R i) (R j)) := by
  constructor
  · intro tf
    refine ⟨fun x y z => tf (.inl x) (.inl y) (.inl z),
      fun i j k => tf (.inr i) (.inr j) (.inr k), ?_, ?_⟩
    · exact fun i x y ix iy xy =>
        tf (.inr i) (.inl x) (.inl y) trivial trivial trivial ix xy iy
    · exact fun i j ij x ix jx =>
        tf (.inr i) (.inr j) (.inl x) trivial trivial trivial ij jx ix
  · rintro ⟨old, new, free, sep⟩ (x|i) (y|j) (z|k) _ _ _ ab bc ca
    · exact old x y z trivial trivial trivial ab bc ca
    · exact free k x y ca bc ab
    · exact free j z x bc ab ca
    · exact sep j k bc x ab ca
    · exact free i y z ab ca bc
    · exact sep k i ca y bc ab
    · exact sep i j ab z ca bc
    · exact new i j k trivial trivial trivial ab bc ca

end Erdos151.RamseyRelative.Triple
