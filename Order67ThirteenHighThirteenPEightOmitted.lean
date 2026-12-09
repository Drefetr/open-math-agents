import Order67ThirteenHighThirteenPEightSix

/-!
# Contact-splitting identities on the `P` family

For `P = (10,8)` and a maximum set `I`, the high bare neighbours of `p ∈ P` split
into the selected part `S = I ∩ P` and the omitted part `P \ I`.  Since `S` is
independent, a selected `p` has all of its `P`-neighbours in `P \ I`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

private theorem bare_symm_omitted {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

open Classical in
/-- The outgoing high count of a `P` high is `2` minus its internal `P`-contacts. -/
theorem P_out_eq_two_sub
    {u : Fin 67} (hu : u ∈ eightTenHighs G H) :
    bareContacts G (H \ eightTenHighs G H) u =
      2 - bareContacts G (eightTenHighs G H) u := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hHunion : P ∪ (H \ P) = H := by
    ext x
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (hxP | ⟨hxH, -⟩)
      · exact hPsubH hxP
      · exact hxH
    · intro hxH
      by_cases hxP : x ∈ P
      · exact Or.inl hxP
      · exact Or.inr ⟨hxH, hxP⟩
  have hdisj : Disjoint P (H \ P) := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxH
    exact (mem_sdiff.mp hxH).2 hxP
  have hun := bareContacts_union_disjoint (G := G) hdisj u
  rw [hHunion] at hun
  have h2 := P_high_contacts_eq_two (G := G) (H := H) (u := u) hu
  change bareContacts G (H \ P) u = 2 - bareContacts G P u
  omega

open Classical in
/-- The `P`-contacts split into the selected and omitted parts. -/
theorem P_contacts_split (I : Finset (Fin 67)) (u : Fin 67) :
    bareContacts G (eightTenHighs G H) u =
      bareContacts G (I ∩ eightTenHighs G H) u +
        bareContacts G (eightTenHighs G H \ I) u := by
  classical
  let P := eightTenHighs G H
  have hunion : P = (I ∩ P) ∪ (P \ I) := by
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  have hdisj : Disjoint (I ∩ P) (P \ I) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp hx').2 (mem_inter.mp hx).1
  have hun := bareContacts_union_disjoint (G := G) hdisj u
  rw [← hunion] at hun
  change bareContacts G P u = bareContacts G (I ∩ P) u + bareContacts G (P \ I) u
  exact hun

open Classical in
/-- A selected `P` high has all of its `P`-neighbours among the omitted ones. -/
theorem S_contacts_eq_omitted
    (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ I ∩ eightTenHighs G H) :
    bareContacts G (eightTenHighs G H) u =
      bareContacts G (eightTenHighs G H \ I) u := by
  classical
  have hsplit := P_contacts_split (G := G) (H := H) I u
  have hzero : bareContacts G (I ∩ eightTenHighs G H) u = 0 := by
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvS, hvu⟩ := mem_filter.mp hv
    exact hI (mem_inter.mp hu).1 (mem_inter.mp hvS).1 hvu.1.ne hvu.1
  omega

#print axioms P_out_eq_two_sub
#print axioms P_contacts_split
#print axioms S_contacts_eq_omitted

open Classical in
/-- A vertex of a two-element set has a single bare contact exactly when it is
bare-adjacent to the other member. -/
theorem bareContacts_pair_left {a b : Fin 67} (_hab : a ≠ b) :
    bareContacts G ({a, b} : Finset (Fin 67)) a = if Bare G a b then 1 else 0 := by
  classical
  change (({a, b} : Finset (Fin 67)).filter (Bare G a)).card = if Bare G a b then 1 else 0
  have haa : ¬ Bare G a a := fun h => h.1.ne rfl
  rw [show ({a, b} : Finset (Fin 67)) = insert a {b} from rfl, Finset.filter_insert,
    if_neg haa, Finset.filter_singleton]
  by_cases h : Bare G a b <;> simp [h]

open Classical in
/-- Symmetric form of `bareContacts_pair_left`. -/
theorem bareContacts_pair_right {a b : Fin 67} (hab : a ≠ b) :
    bareContacts G ({a, b} : Finset (Fin 67)) b = if Bare G b a then 1 else 0 := by
  classical
  have h := bareContacts_pair_left (G := G) (a := b) (b := a) hab.symm
  rwa [show ({b, a} : Finset (Fin 67)) = {a, b} from by
    ext x; simp only [mem_insert, mem_singleton]; tauto] at h

open Classical in
/-- The total internal bare contacts of a two-element set is even. -/
theorem sum_pair_contacts_even {a b : Fin 67} (hab : a ≠ b) :
    (∑ u ∈ ({a, b} : Finset (Fin 67)), bareContacts G ({a, b}) u) =
      2 * (if Bare G a b then 1 else 0) := by
  classical
  rw [Finset.sum_pair hab, bareContacts_pair_left (G := G) hab,
    bareContacts_pair_right (G := G) hab]
  by_cases h : Bare G a b
  · rw [if_pos h, if_pos (bare_symm_omitted h)]
  · rw [if_neg h, if_neg (fun hh => h (bare_symm_omitted hh))]

#print axioms bareContacts_pair_left
#print axioms bareContacts_pair_right
#print axioms sum_pair_contacts_even

end Erdos151.Order67.ThirteenHighThirteen
