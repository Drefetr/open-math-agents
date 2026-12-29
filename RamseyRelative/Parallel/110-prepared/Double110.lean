import Expose110
import Shape110
import Restore110

/-! Reusable output of the double merge. -/
namespace Prepared110
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Four Erdos151.RamseyRelative.Gap
open Forest86 Spare

variable {p q u v : Nat} (A : Frame p u) (B : Frame q v) (le : p ≤ q)

theorem joined_good :
    Good ((baseEnum A B).sum siteEnum) (p+q) (joined A B le) :=
  ⟨(double_shape A B le).1, (double_shape A B le).2, cap_iff.mpr (double_bound A B le)⟩

private theorem base_size :
    (baseEnum A B).card allV + 12 = u+v+p+2 := by
  unfold baseEnum
  rw [Enumeration.card_sum, Enumeration.card_sum]
  change A.d.card allV + B.d.card allV + (indices (p-2)).card allV + 12 = _
  rw [card_indices]
  have ha := A.exterior_order
  have hb := B.exterior_order
  have hp := A.lower
  omega

theorem joined_order :
    ((baseEnum A B).sum siteEnum).card allV = u+v+p+2 := by
  rw [Enumeration.card_sum]
  change (baseEnum A B).card allV + siteEnum.card allV = _
  rw [card_labels siteEnum]
  exact base_size A B

def primeEnum := (baseEnum A B).sum spares

private theorem prime_order :
    ((primeEnum A B).sum endEnum).card allV = u+v+p+2 := by
  unfold primeEnum
  rw [Enumeration.card_sum, Enumeration.card_sum]
  change (baseEnum A B).card allV + spares.card allV + endEnum.card allV = _
  rw [card_labels spares, card_labels endEnum, Nat.add_assoc]
  exact base_size A B

private theorem prime_good :
    Good ((primeEnum A B).sum endEnum) (p+q)
      (graph (primeEdge A B le) endEdge (endRows (primeZone A B le))) := by
  have g := joined_good A B le
  refine induced_good g.1 g.2.1 g.2.2 _ (f := relabel) ?_ (fun _ => trivial)
    (prime_adj A B le g.1)
  intro x y eq
  exact (relabel_inverse.1 x).symm.trans ((congrArg unpack eq).trans (relabel_inverse.1 y))

abbrev Slots (p q : Nat) := Sum (Fin (q-2)) (Sum (Fin (p-2)) Bool)

def slotEnum (p q : Nat) : Enumeration (Slots p q) :=
  (indices (q-2)).sum ((indices (p-2)).sum ends)

/-- All right anchors, all matching vertices and sites 4 in both copies. -/
def anchor : Slots p q → Exterior A B
  | .inl i => .inl (.inl (.inr (B.x i)))
  | .inr (.inl j) => .inl (.inr j)
  | .inr (.inr false) => .inr e0
  | .inr (.inr true) => .inr e1

private theorem anchor_inj : Function.Injective (anchor A B) := by
  rintro (i|(j|(_|_))) (k|(l|(_|_))) h <;> simp [anchor] at h ⊢
  · exact B.inj h
  · exact h

theorem anchor_ind (i j : Slots p q) : ¬ primeEdge A B le (anchor A B i) (anchor A B j) := by
  rcases i with i|(i|(_|_)) <;> rcases j with j|(j|(_|_))
  · exact B.ind i j
  · exact B.ind (Fin.castLE (Nat.sub_le_sub_right le 2) j) i
  · exact B.free i false false
  · exact B.free i true false
  · exact B.ind (Fin.castLE (Nat.sub_le_sub_right le 2) i) j
  · exact fun h => h
  · exact fun h => h
  · exact fun h => h
  · exact B.free j false false
  · exact fun h => h
  · exact Bool.false_ne_true
  · exact fun h => h
  · exact B.free j true false
  · exact fun h => h
  · exact fun h => h
  · exact Bool.false_ne_true

theorem anchor_free (j : Slots p q) (i b : Bool) :
    ¬ endRow (primeZone A B le) i b (anchor A B j) := by
  rcases j with j|(j|(_|_))
  · exact B.free j i b
  all_goals cases i <;> cases b <;> exact Bool.false_ne_true

private theorem slots_full (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (slotEnum p q).card allV = p+q-2 := by
  unfold slotEnum
  rw [Enumeration.card_sum, Enumeration.card_sum]
  change (indices (q-2)).card allV + ((indices (p-2)).card allV + ends.card allV) = _
  rw [card_indices, card_indices, card_labels ends]
  change q-2+(p-2+2) = _
  omega

private theorem number_slots (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ f : Fin (p+q-2) → Slots p q, Function.Injective f ∧ ∀ s, ∃ i, f i = s := by
  have eq := slots_full hp hq
  obtain ⟨f, inj, _⟩ := index_set (Nat.le_of_eq eq.symm)
  refine ⟨f, inj, ?_⟩
  intro s
  apply Classical.byContradiction
  intro miss
  let d := slotEnum p q
  have extra := d.counts s (image f allV) (by rintro ⟨i, _, hi⟩; exact miss ⟨i, hi⟩)
  have le := d.mono (Erdos151.RamseyRelative.DegreeThree.Insert s (image f allV))
    allV (fun _ _ => trivial)
  rw [extra, card_image d (indices _) inj, card_indices, show d.card allV = _ from eq] at le
  omega

/-- The output keeps the entire induced exterior, with the two 23 edges
as its exposed pairs. Choice only numbers a finite set of anchor slots. -/
noncomputable def doubleFrame : Frame (p+q) (u+v+p+2) where
  lower := Nat.le_trans A.lower (Nat.le_add_right _ _)
  V := Exterior A B
  d := primeEnum A B
  K := primeEdge A B le
  z := primeZone A B le
  good := prime_good A B le
  order := prime_order A B
  r := .inr a0
  s := .inr b0
  zr := rfl
  zs := rfl
  rowR := prime_r A B le
  rowS := prime_s A B le
  x i := anchor A B (Classical.choose (number_slots A.lower B.lower) i)
  inj _ _ eq := (Classical.choose_spec (number_slots A.lower B.lower)).1 (anchor_inj A B eq)
  ind _ _ := anchor_ind A B le _ _
  free _ := anchor_free A B le _

theorem double_anchors (s : Slots p q) :
    ∃ i, (doubleFrame A B le).x i = anchor A B s := by
  obtain ⟨i, hi⟩ := (Classical.choose_spec (number_slots A.lower B.lower)).2 s
  exact ⟨i, congrArg (anchor A B) hi⟩

theorem double_adj (x y : Sum (Exterior A B) EndV) :
    graph (doubleFrame A B le).K endEdge (endRows (doubleFrame A B le).z) x y ↔
      joined A B le (relabel x) (relabel y) :=
  prime_adj A B le (double_shape A B le).1 x y

theorem prepared_double (a : Prepared p u) (b : Prepared q v) :
    Prepared (p+q) (u+v+min p q+2) := by
  obtain ⟨P⟩ := a
  obtain ⟨Q⟩ := b
  rcases Nat.le_total p q with h|h
  · rw [Nat.min_eq_left h]
    exact ⟨doubleFrame P Q h⟩
  · rw [Nat.min_eq_right h, Nat.add_comm p q, Nat.add_comm u v]
    exact ⟨doubleFrame Q P h⟩

end Prepared110
