import Counting
import Seed

/-! Expose one edge on a Boolean summand, leaving all other vertices in
a subtype. A square or three neighbours suffice for the six-site step. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)

open Erdos151.RamseyRelative.Four

variable {α : Type} {d : Enumeration α} {Q : α → α → Prop} {q : Nat} {a b : α}

def off (a b x : α) : Prop := x ≠ a ∧ x ≠ b

abbrev Rest (a b : α) := Subtype (off a b)

def label (a b : α) : Sum (Rest a b) Bool → α
  | .inl x => x.val
  | .inr false => a
  | .inr true => b

def exterior (Q : α → α → Prop) (a b : α) (x y : Rest a b) := Q x.val y.val

def incidence (Q : α → α → Prop) (a b : α) (i : Bool) (x : Rest a b) :=
  Q (label a b (.inr i)) x.val

theorem labels_injective (ne : a ≠ b) : Function.Injective (label a b) := by
  rintro (x|i) (y|j) e
  · exact congrArg Sum.inl (Subtype.ext e)
  · cases j
    · exact (x.property.1 e).elim
    · exact (x.property.2 e).elim
  · cases i
    · exact (y.property.1 e.symm).elim
    · exact (y.property.2 e.symm).elim
  · cases i <;> cases j
    · rfl
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · rfl

theorem labels_surjective (a b : α) : Function.Surjective (label a b) := by
  intro x
  by_cases xa : x = a
  · exact ⟨.inr false, xa.symm⟩
  by_cases xb : x = b
  · exact ⟨.inr true, xb.symm⟩
  exact ⟨.inl ⟨x, xa, xb⟩, rfl⟩

theorem expose_adj (g : Host Q) (ab : Q a b) (x y : Sum (Rest a b) Bool) :
    graph (exterior Q a b) pair (incidence Q a b) x y ↔ Q (label a b x) (label a b y) := by
  cases x <;> cases y
  · rfl
  · exact ⟨g.symm _ _, g.symm _ _⟩
  · rfl
  · rename_i i j
    cases i <;> cases j
    · exact iff_of_false (fun h => h rfl) (g.irr a)
    · exact iff_of_true (show false ≠ true by decide) ab
    · exact iff_of_true (show true ≠ false by decide) (g.symm _ _ ab)
    · exact iff_of_false (fun h => h rfl) (g.irr b)

theorem expose (h : Good d q Q) (ab : Q a b) :
    let t := (select d (off a b)).sum ends
    Good t q (graph (exterior Q a b) pair (incidence Q a b)) ∧
      t.card allV = d.card allV := by
  have ne : a ≠ b := by rintro rfl; exact h.1.irr a ab
  have inj := labels_injective ne
  have full : image (label a b) allV = allV := by
    funext x
    obtain ⟨y, rfl⟩ := labels_surjective a b x
    exact propext (iff_of_true ⟨y, trivial, rfl⟩ trivial)
  exact ⟨induced_good h.1 h.2.1 h.2.2 _ inj (fun _ => trivial) (expose_adj h.1 ab),
    (card_image d _ inj allV).symm.trans (congrArg d.card full)⟩

def WithSquare (q n : Nat) : Prop :=
  ∃ (β : Type) (t : Enumeration β) (K : β → β → Prop),
    Good t q K ∧ t.card allV = n ∧ Square K

/-- The four-cycle uses only new sites, regardless of the rows. -/
theorem output_square (K : α → α → Prop) (R : Port → α → Prop) :
    Square (graph K link R) :=
  ⟨.inr .a, .inr .b, .inr .c, .inr .d, rfl, rfl, rfl, rfl,
    (by intro e; cases e), (by intro e; cases e)⟩

private theorem replace_edge (h : Good d q Q) (ab : Q a b)
    (z w : Rest a b) (hz : Q a z.val) (hw : Q a w.val ∨ Q b w.val)
    (sep : ∀ x : Rest a b, Q z.val x.val → Q w.val x.val → False) :
    WithSquare (q+1) (d.card allV + 4) := by
  obtain ⟨old, size⟩ := expose h ab
  have zrow : ∃ i, incidence Q a b i z := ⟨false, hz⟩
  have wrow : ∃ i, incidence Q a b i w :=
    hw.elim (fun k => ⟨false, k⟩) (fun k => ⟨true, k⟩)
  have out := four_more old zrow wrow (fun x u v => sep x u.1 v.1)
  exact ⟨_, _, _, out, (order _).trans (congrArg (· + 4) size), output_square _ _⟩

theorem square_step (h : Good d q Q) (sq : Square Q) :
    WithSquare (q+1) (d.card allV + 4) := by
  obtain ⟨a, b, z, w, ab, az, bw, zw, aw, bz⟩ := sq
  have za : z ≠ a := by rintro rfl; exact h.1.irr _ az
  have wb : w ≠ b := by rintro rfl; exact h.1.irr _ bw
  refine replace_edge h ab ⟨z, za, Ne.symm bz⟩ ⟨w, Ne.symm aw, wb⟩ az (.inr bw) ?_
  intro x zx wx
  exact h.2.1 z w x.val trivial trivial trivial zw wx (h.1.symm _ _ zx)

private theorem pick_three {S : α → Prop} (big : 3 ≤ d.card S) :
    ∃ b z w, S b ∧ S z ∧ S w ∧ z ≠ b ∧ w ≠ b ∧ z ≠ w := by
  have pick (P : α → Prop) (small : d.card P ≤ 2) : ∃ x, S x ∧ ¬ P x := by
    apply Classical.byContradiction
    intro none
    have le := d.mono S P (fun x sx => Classical.byContradiction (fun px => none ⟨x, sx, px⟩))
    omega
  let E : α → Prop := fun _ => False
  have zero : d.card E = 0 := card_empty d
  obtain ⟨b, sb, eb⟩ := pick E (by omega)
  have one := d.counts b E eb
  obtain ⟨z, sz, nz⟩ := pick (DegreeThree.Insert b E) (by omega)
  have two := d.counts z _ nz
  obtain ⟨w, sw, nw⟩ := pick (DegreeThree.Insert z (DegreeThree.Insert b E)) (by omega)
  exact ⟨b, z, w, sb, sz, sw, fun k => nz (.inl k), fun k => nw (.inr (.inl k)),
    fun k => nw (.inl k.symm)⟩

theorem high_step (h : Good d q Q) (a : α) (big : 3 ≤ d.card (Q a)) :
    WithSquare (q+1) (d.card allV + 4) := by
  by_cases sq : Square Q
  · exact square_step h sq
  obtain ⟨b, z, w, ab, az, aw, zb, wb, zw⟩ := pick_three big
  have za : z ≠ a := by rintro rfl; exact h.1.irr _ az
  have wa : w ≠ a := by rintro rfl; exact h.1.irr _ aw
  refine replace_edge h ab ⟨z, za, zb⟩ ⟨w, wa, wb⟩ az (.inl aw) ?_
  intro x zx wx
  exact sq ⟨a, z, w, x.val, az, aw, zx, wx, Ne.symm x.property.1, zw⟩

end Erdos151.RamseyRelative.Gap
