import Order67ThirteenHighTwelveEightTenIsolateColumns

/-! Exterior neighbors of any two isolated family highs form identical or disjoint pairs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eight_ten_isolate_neighbor_pair_card
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (hv : v ∈ eightTenHighs G H) (hIsol : bareContacts G (eightTenHighs G H) v = 0) :
    ((H \ eightTenHighs G H).filter (Bare G v)).card = 2 := by
  let P := eightTenHighs G H
  have hP : P ⊆ H := filter_subset _ _
  obtain ⟨_,hv8,hv10⟩ := mem_filter.mp hv
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) v
  have hPart := bareContacts_partition (G := G) (I := H) (H := P) v
  rw [inter_eq_right.mpr hP] at hPart
  change bareContacts G P v = 0 at hIsol
  change bareContacts G (H \ P) v = 2
  omega

open Classical in
theorem rank_twelve_eight_ten_isolate_pairs
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v w : Fin 67}
    (hv : v ∈ eightTenHighs G H) (hw : w ∈ eightTenHighs G H)
    (hvIso : bareContacts G (eightTenHighs G H) v = 0) (hwIso : bareContacts G (eightTenHighs G H) w = 0)
    (hJ : G.IsIndepSet J)
    (hRow : (J ∩ H) \ eightTenHighs G H = (H \ eightTenHighs G H).filter (Bare G v))
    (hColumns : ∀ x ∈ H \ J, bareContacts G (J ∩ H) x = 2) :
    let X := H \ eightTenHighs G H
    (w ∈ J → Disjoint (X.filter (Bare G v)) (X.filter (Bare G w))) ∧
    (w ∉ J → X.filter (Bare G v) = X.filter (Bare G w)) := by
  intro X
  let P := eightTenHighs G H
  have hwH : w ∈ H := (filter_subset _ _) hw
  have hCardV : (X.filter (Bare G v)).card = 2 := rank_twelve_eight_ten_isolate_neighbor_pair_card hv hvIso
  have hCardW : (X.filter (Bare G w)).card = 2 := rank_twelve_eight_ten_isolate_neighbor_pair_card hw hwIso
  refine ⟨?_,?_⟩
  · intro hwJ
    apply Finset.disjoint_left.mpr
    intro x hxv hxw
    have hx : x ∈ (J ∩ H) \ P := hRow.symm ▸ hxv
    have hxJ := (mem_inter.mp (mem_sdiff.mp hx).1).1
    have hwx := (mem_filter.mp hxw).2
    exact hJ hwJ hxJ hwx.1.ne hwx.1
  · intro hwJ
    have hCol := hColumns w (mem_sdiff.mpr ⟨hwH,hwJ⟩)
    have hSub : (J ∩ H).filter (Bare G w) ⊆ X.filter (Bare G w) := by
      intro x hx
      obtain ⟨hxS,hwx⟩ := mem_filter.mp hx
      have hxP : x ∉ P := by
        intro hP
        have hPos := card_pos.mpr (show (P.filter (Bare G w)).Nonempty from ⟨x,mem_filter.mpr ⟨hP,hwx⟩⟩)
        change 0 < bareContacts G P w at hPos
        exact (Nat.ne_of_gt hPos) hwIso
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hxS).2,hxP⟩,hwx⟩
    have hEq : (J ∩ H).filter (Bare G w) = X.filter (Bare G w) := by
      apply eq_of_subset_of_card_le hSub
      change _ ≤ bareContacts G (J ∩ H) w
      rw [hCardW,hCol]
    have hWSub : X.filter (Bare G w) ⊆ X.filter (Bare G v) := by
      rw [← hEq,← hRow]
      exact fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp hx).1,(mem_sdiff.mp (mem_filter.mp (hSub hx)).1).2⟩
    exact (eq_of_subset_of_card_le hWSub (by rw [hCardV,hCardW])).symm

#print axioms rank_twelve_eight_ten_isolate_pairs
end Erdos151.Order67
