import Threshold

/-! Free reconstruction and closed neighbourhoods. All graphs in this file
are triangle-free. There is no hypothesis on an original signed host. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)

open Erdos151.RamseyRelative.Components (BothRows)

variable {α : Type} {d : Enumeration α} {Q : α → α → Prop} {q n : Nat}
  {I : α → Prop}

def closed (Q : α → α → Prop) (I : α → Prop) (y : α) : Prop :=
  I y ∨ ∃ x, I x ∧ Q x y

def outside (Q : α → α → Prop) (I : α → Prop) (y : α) : Prop :=
  ¬ closed Q I y

theorem outside_cap (h : Good d q Q) (ind : Independent Q I) :
    Capped Q d.card (q - d.card I) (outside Q I) := by
  intro J sub free
  have sep : Apart I J := fun x ix jx => sub x jx (.inl ix)
  have both : Independent Q (BothRows I J) := by
    rintro x y (ix|jx) (iy|jy) xy
    · exact ind x y ix iy xy
    · exact sub y jy (.inr ⟨x, ix, xy⟩)
    · exact sub x jx (.inr ⟨y, iy, h.1.symm x y xy⟩)
    · exact free x y jx jy xy
  have bound := h.2.2 _ (fun _ _ => trivial) both
  rw [card_union d sep] at bound
  omega

/-- Use the actual residual order. No requirement to preserve the exterior. -/
theorem independent_repair (h : Good d q Q) (ind : Independent Q I)
    (room : d.card I + 3 ≤ q)
    (cost : n + d.card (closed Q I) ≤ d.card allV + 4 * d.card I) :
    Realized q n := by
  have old := realized_subset h.1 h.2.1 (outside_cap h ind)
  have out := realized_iterate old (by omega) (d.card I)
  rw [show q - d.card I + d.card I = q by omega] at out
  have size : d.card (closed Q I) + d.card (outside Q I) = d.card allV :=
    card_comp d (closed Q I)
  exact trim out (by omega)

/-- The bound in terms of the *actual* Ramsey difference holds at every
rank, even when fewer than three units of cap remain. -/
theorem closed_cost (h : Good d q Q) (ext : d.card allV = M q)
    (ind : Independent Q I) :
    M q ≤ M (q - d.card I) + d.card (closed Q I) := by
  have ub := realized_iff.mp (realized_subset h.1 h.2.1 (outside_cap h ind))
  have size : d.card (closed Q I) + d.card (outside Q I) = d.card allV :=
    card_comp d (closed Q I)
  omega

theorem closed_lower (h : Good d q Q) (ext : d.card allV = M q)
    (ind : Independent Q I) (room : d.card I + 3 ≤ q) :
    4 * d.card I ≤ d.card (closed Q I) := by
  have loss := closed_cost h ext ind
  have gap := iterated_gap (q := q - d.card I) (by omega) (d.card I)
  rw [show q - d.card I + d.card I = q by omega] at gap
  omega

theorem closed_tight (h : Good d q Q) (ext : d.card allV = M q)
    (ind : Independent Q I) (room : d.card I + 3 ≤ q)
    (tight : d.card (closed Q I) ≤ 4 * d.card I) :
    M q = M (q - d.card I) + 4 * d.card I ∧
      d.card (outside Q I) = M (q - d.card I) := by
  have loss := closed_cost h ext ind
  have gap := iterated_gap (q := q - d.card I) (by omega) (d.card I)
  rw [show q - d.card I + d.card I = q by omega] at gap
  have size : d.card (closed Q I) + d.card (outside Q I) = d.card allV :=
    card_comp d (closed Q I)
  omega

abbrev one (x y : α) : Prop := y = x

private theorem one_ind (g : Host Q) (x : α) : Independent Q (one x) := by
  rintro _ _ rfl rfl
  exact g.irr _

private theorem one_card (d : Enumeration α) (x : α) : d.card (one x) = 1 := by
  have eq : one x = DegreeThree.Insert x (fun _ => False) := by
    funext y
    simp [one, DegreeThree.Insert]
  rw [eq, d.counts _ _ (fun h => h), card_empty]

private theorem one_closed (Q : α → α → Prop) (x : α) :
    closed Q (one x) = DegreeThree.Insert x (Q x) := by
  funext y
  simp [one, closed, DegreeThree.Insert]

theorem low_repair (h : Good d q Q) (hq : 4 ≤ q) (x : α) (low : d.card (Q x) ≤ 2) :
    Realized q (d.card allV + 1) := by
  apply independent_repair h (one_ind h.1 x)
  · rw [one_card]
    omega
  · rw [one_card, one_closed, d.counts _ _ (h.1.irr x)]
    omega

theorem minimum_degree (h : Good d q Q) (ext : d.card allV = M q)
    (hq : 4 ≤ q) (x : α) : 3 ≤ d.card (Q x) := by
  have le := closed_lower h ext (one_ind h.1 x) (by rw [one_card]; omega)
  rw [one_card, one_closed, d.counts _ _ (h.1.irr x)] at le
  omega

theorem degree_three (h : Good d q Q) (ext : d.card allV = M q)
    (x : α) (deg : d.card (Q x) = 3) (hq : 4 ≤ q) :
    M q = M (q-1) + 4 ∧ d.card (outside Q (one x)) = M (q-1) := by
  have eq := closed_tight h ext (one_ind h.1 x) (by rw [one_card]; omega)
    (by rw [one_card, one_closed, d.counts _ _ (h.1.irr x), deg]; decide)
  rw [one_card] at eq
  exact eq

/-- In particular no two distinct degree-three vertices have any common
neighbour. Triangle freedom at the common neighbour supplies independence. -/
theorem common_neighbour (h : Good d q Q) (ext : d.card allV = M q)
    (hq : 5 ≤ q) {x y u : α} (ne : x ≠ y) (xu : Q x u) (yu : Q y u) :
    7 ≤ d.card (Q x) + d.card (Q y) := by
  let P := DegreeThree.Insert x (one y)
  have size : d.card P = 2 := by
    unfold P
    rw [d.counts x (one y) ne, one_card]
  have ind : Independent Q P := by
    apply ind_insert h.1.symm x (h.1.irr x) (one_ind h.1 y)
    intro z hz xy
    change z = y at hz
    subst z
    exact h.2.1 x y u trivial trivial trivial xy yu (h.1.symm _ _ xu)
  have le := closed_lower h ext ind (by omega)
  have sub : Inside (closed Q P)
      (BothRows (DegreeThree.Insert x (Q x)) (DegreeThree.Insert y (Q y))) := by
    rintro z ((e|e)|⟨a, (rfl|rfl), az⟩)
    · exact .inl (.inl e)
    · exact .inr (.inl e)
    · exact .inl (.inr az)
    · exact .inr (.inr az)
  have inc := d.mono _ _ sub
  have ub := overlap_card d (DegreeThree.Insert x (Q x)) (DegreeThree.Insert y (Q y))
    u (.inr xu) (.inr yu)
  rw [d.counts _ _ (h.1.irr x), d.counts _ _ (h.1.irr y)] at ub
  omega

end Erdos151.RamseyRelative.Gap
