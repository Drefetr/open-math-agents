import MergeRows

/-! Refine 59-gap/Matching.lean at 1ad943d7bbf570823dad75738c089bb58ca2e0e5.
Retain both the direction of the refill and the selected index. -/
namespace Erdos151.RamseyRelative.Gap.Round107
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Components (BothRows)

variable {α β γ : Type} {P : α → α → Prop} {Q : β → β → Prop}
  {x : γ → α} {y : γ → β}

private theorem extend_image (gp : Host P) (px : ∀ i j, ¬ P (x i) (x j))
    {A : α → Prop} {X : γ → Prop} (ind : Independent P A)
    (safe : ∀ i, X i → ∀ a, A a → ¬ P (x i) a) :
    Independent P (BothRows A (image x X)) := by
  rintro a b (ha|⟨i, hi, rfl⟩) (hb|⟨j, hj, rfl⟩) edge
  · exact ind a b ha hb edge
  · exact safe j hj a ha (gp.symm _ _ edge)
  · exact safe i hi b hb edge
  · exact px i j edge

/-- Protect the left column by preferring right mates and conversely.
The matching itself stays fixed. -/
theorem directed_refill (protectLeft : Prop) (d : Enumeration α) (e : Enumeration β) (t : Enumeration γ)
    (gp : Host P) (gq : Host Q) (ix : Function.Injective x) (iy : Function.Injective y)
    (px : ∀ i j, ¬ P (x i) (x j)) (qy : ∀ i j, ¬ Q (y i) (y j))
    {U : Sum (Sum α β) γ → Prop} (ind : Independent (field P Q x y) U) :
    ∃ I J, Independent P I ∧ Independent Q J ∧
      d.card I + e.card J = ((d.sum e).sum t).card U ∧
      (∀ a, I a → U (.inl (.inl a)) ∨ ∃ i, x i = a ∧ U (.inr i) ∧
        (protectLeft → U (.inl (.inr (y i))))) ∧
      (∀ b, J b → U (.inl (.inr b)) ∨ ∃ i, y i = b ∧ U (.inr i) ∧
        (¬ protectLeft → U (.inl (.inl (x i))))) := by
  let A := fun a => U (.inl (.inl a))
  let B := fun b => U (.inl (.inr b))
  let S := fun i => U (.inr i)
  let route := fun i => B (y i) ∨ (¬ protectLeft ∧ ¬ A (x i))
  let X := fun i => S i ∧ route i
  let Y := fun i => S i ∧ ¬ route i
  obtain ⟨_, core, arms⟩ := (independent_iff _).mp ind
  obtain ⟨ib, ia, mates⟩ := (independent_iff _).mp core
  have left : Apart A (image x X) := by
    rintro _ ha ⟨i, hi, rfl⟩
    rcases hi.2 with hb | h
    · exact mates _ hb _ ha ⟨i, rfl, rfl⟩
    · exact h.2 ha
  have right : Apart B (image y Y) := by
    rintro _ hb ⟨i, hi, rfl⟩
    exact hi.2 (.inl hb)
  have parts : t.card X + t.card Y = t.card S := by
    rw [← card_union t (A := X) (B := Y) (fun _ h k => k.2 h.2)]
    apply congrArg t.card
    funext i
    by_cases h : route i <;> simp [BothRows, X, Y, h]
  refine ⟨BothRows A (image x X), BothRows B (image y Y), ?_, ?_, ?_, ?_, ?_⟩
  · exact extend_image gp px ia (fun i hi a ha => arms i hi.1 (.inl a) ha)
  · exact extend_image gq qy ib (fun i hi b hb => arms i hi.1 (.inr b) hb)
  · rw [card_union d left, card_union e right, card_image d t ix, card_image e t iy,
      Enumeration.card_sum, Enumeration.card_sum]
    change d.card A + t.card X + (e.card B + t.card Y) = d.card A + e.card B + t.card S
    omega
  · rintro a (ha|⟨i, hi, rfl⟩)
    · exact .inl ha
    · exact .inr ⟨i, rfl, hi.1, fun h => hi.2.resolve_right (fun t => t.1 h)⟩
  · rintro b (hb|⟨i, hi, rfl⟩)
    · exact .inl hb
    · exact .inr ⟨i, rfl, hi.1, fun h => Classical.byContradiction
        (fun t => hi.2 (.inr ⟨h, t⟩))⟩

end Erdos151.RamseyRelative.Gap.Round107
