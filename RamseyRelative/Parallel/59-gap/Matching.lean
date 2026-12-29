import Gap

/-! Matching the two exteriors. Each new independent label represents
one choice of a mate after the matching edges are forgotten. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Components (BothRows)

variable {α β γ : Type} {P : α → α → Prop} {Q : β → β → Prop}
  {x : γ → α} {y : γ → β}

def matching (x : γ → α) (y : γ → β) (b : β) (a : α) :=
  ∃ i, x i = a ∧ y i = b

def field (P : α → α → Prop) (Q : β → β → Prop) (x : γ → α) (y : γ → β) :=
  graph (graph P Q (matching x y)) (fun (_ _ : γ) => False)
    (fun i => Sum.elim (P (x i)) (Q (y i)))

theorem field_shape (gp : Host P) (gq : Host Q)
    (fp : TriangleFreeOn P allV) (fq : TriangleFreeOn Q allV)
    (ix : Function.Injective x) (iy : Function.Injective y)
    (px : ∀ i j, ¬ P (x i) (x j)) (qy : ∀ i j, ¬ Q (y i) (y j)) :
    Host (field P Q x y) ∧ TriangleFreeOn (field P Q x y) allV := by
  have base : TriangleFreeOn (graph P Q (matching x y)) allV := by
    refine triangle_iff.mpr ⟨fp, fq, ?_, ?_⟩
    · rintro b _ _ ⟨i, rfl, hi⟩ ⟨j, rfl, hj⟩
      obtain rfl := iy (hi.trans hj.symm)
      exact gp.irr _
    · rintro _ _ edge a ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
      obtain rfl := ix (hi.trans hj.symm)
      exact gq.irr _ edge
  refine ⟨graph_host (graph_host gp gq) ⟨fun _ _ h => h, fun _ h => h⟩,
    triangle_iff.mpr ⟨base, fun _ _ _ _ _ _ h => h.elim, ?_, fun _ _ h => h.elim⟩⟩
  rintro i (a|b) (c|d) first second edge
  · exact fp (x i) a c trivial trivial trivial first edge (gp.symm _ _ second)
  · obtain ⟨j, rfl, rfl⟩ := (show matching x y d a from edge)
    exact px i j first
  · obtain ⟨j, rfl, rfl⟩ := (show matching x y b c from edge)
    exact qy i j first
  · exact fq (y i) b d trivial trivial trivial first edge (gq.symm _ _ second)

private theorem extend_image (gp : Host P) (px : ∀ i j, ¬ P (x i) (x j))
    {A : α → Prop} {X : γ → Prop} (ind : Independent P A)
    (safe : ∀ i, X i → ∀ a, A a → ¬ P (x i) a) :
    Independent P (BothRows A (image x X)) := by
  rintro a b (ha|⟨i, hi, rfl⟩) (hb|⟨j, hj, rfl⟩) edge
  · exact ind a b ha hb edge
  · exact safe j hj a ha (gp.symm _ _ edge)
  · exact safe i hi b hb edge
  · exact px i j edge

/-- Prefer the left mate whenever it is available. Any newly selected
right mate therefore has its left partner in the original set. -/
theorem refill (d : Enumeration α) (e : Enumeration β) (t : Enumeration γ)
    (gp : Host P) (gq : Host Q) (ix : Function.Injective x) (iy : Function.Injective y)
    (px : ∀ i j, ¬ P (x i) (x j)) (qy : ∀ i j, ¬ Q (y i) (y j))
    {U : Sum (Sum α β) γ → Prop} (ind : Independent (field P Q x y) U) :
    ∃ I J, Independent P I ∧ Independent Q J ∧
      d.card I + e.card J = ((d.sum e).sum t).card U ∧
      (∀ a, I a → U (.inl (.inl a)) ∨ ∃ i, x i = a) ∧
      (∀ b, J b → U (.inl (.inr b)) ∨ ∃ i, y i = b ∧ U (.inl (.inl (x i)))) := by
  let A := fun a => U (.inl (.inl a))
  let B := fun b => U (.inl (.inr b))
  let S := fun i => U (.inr i)
  let X := fun i => S i ∧ ¬ A (x i)
  let Y := fun i => S i ∧ A (x i)
  obtain ⟨_, core, arms⟩ := (independent_iff _).mp ind
  obtain ⟨ib, ia, mates⟩ := (independent_iff _).mp core
  have left : Apart A (image x X) := by
    rintro _ ha ⟨i, hi, rfl⟩
    exact hi.2 ha
  have right : Apart B (image y Y) := by
    rintro _ hb ⟨i, hi, rfl⟩
    exact mates (y i) hb (x i) hi.2 ⟨i, rfl, rfl⟩
  have parts : t.card X + t.card Y = t.card S := by
    rw [← card_union t (A := X) (B := Y) (fun _ h k => h.2 k.2)]
    apply congrArg t.card
    funext i
    by_cases h : A (x i) <;> simp [BothRows, X, Y, h]
  refine ⟨BothRows A (image x X), BothRows B (image y Y), ?_, ?_, ?_, ?_, ?_⟩
  · exact extend_image gp px ia (fun i hi a ha => arms i hi.1 (.inl a) ha)
  · exact extend_image gq qy ib (fun i hi b hb => arms i hi.1 (.inr b) hb)
  · rw [card_union d left, card_union e right, card_image d t ix, card_image e t iy,
      Enumeration.card_sum, Enumeration.card_sum]
    change d.card A + t.card X + (e.card B + t.card Y) = d.card A + e.card B + t.card S
    omega
  · rintro a (ha|⟨i, _, rfl⟩)
    · exact .inl ha
    · exact .inr ⟨i, rfl⟩
  · rintro b (hb|⟨i, hi, rfl⟩)
    · exact .inl hb
    · exact .inr ⟨i, rfl, hi.2⟩

end Erdos151.RamseyRelative.Gap
