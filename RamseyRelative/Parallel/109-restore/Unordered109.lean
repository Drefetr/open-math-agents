import Trim109

/-! Pass from both orientations to one representative per edge. -/
namespace Erdos151.Restore109
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.DegreeThree (Apart)
open Erdos151.RamseyRelative.Components (BothRows)
open Erdos151.RamseyRelative.Gap (card_image image card_union)

variable {V : Type}

open Classical in
/-- Orient an unordered edge towards its later endpoint in the listing. -/
noncomputable def unordered (d : Enumeration V) (P : V × V → Prop) : Nat :=
  (prodEnum d d).card (fun p => P p ∧ d.labels.idxOf p.1 < d.labels.idxOf p.2)

open Classical in
theorem twice {P : V × V → Prop} (d : Enumeration V)
    (sym : ∀ x y, P (x,y) → P (y,x)) (irr : ∀ x, ¬ P (x,x)) :
    (prodEnum d d).card P = 2 * unordered d P := by
  let i := fun x => d.labels.idxOf x
  have inj : Function.Injective i := by
    intro x y eq
    have hx := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (d.covers x))
    have hy := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (d.covers y))
    exact hx.symm.trans ((getElem_congr_idx (c := d.labels) (w := List.idxOf_lt_length_of_mem (d.covers x)) eq).trans hy)
  let F := fun p : V × V => P p ∧ i p.1 < i p.2
  let B := image Prod.swap F
  have dis : Apart F B := by
    rintro _ hf ⟨p, hp, rfl⟩
    exact Nat.lt_asymm hp.2 hf.2
  have split : P = BothRows F B := by
    funext p
    obtain ⟨x, y⟩ := p
    apply propext
    constructor
    · intro h
      rcases Nat.lt_trichotomy (i x) (i y) with lt|eq|gt
      · exact .inl ⟨h, lt⟩
      · exact (irr y (inj eq ▸ h)).elim
      · exact .inr ⟨(y,x), ⟨sym x y h, gt⟩, rfl⟩
    · rintro (h|⟨⟨a,b⟩, h, eq⟩)
      · exact h.1
      · exact eq ▸ sym a b h.1
  have swap : Function.Injective (@Prod.swap V V) := by
    intro x y e
    exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  calc
    _ = (prodEnum d d).card (BothRows F B) := congrArg _ split
    _ = (prodEnum d d).card F + (prodEnum d d).card B := card_union _ dis
    _ = 2 * unordered d P := by
      unfold B
      rw [card_image _ (prodEnum d d) swap F, Nat.two_mul]
      rfl

#check twice
#print axioms twice

end Erdos151.Restore109
