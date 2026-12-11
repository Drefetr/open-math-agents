import Order67ThirteenHighTwelveEightTenIsolateColumns
import Order67ThirteenHighTwelveEightTenPure

/-! The isolate terminals bipartition every family component they cross. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_eight_ten_omitted_family_bare_neighbors_selected
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hu : u ∈ eightTenHighs G H)
    (hContacts : 2 ≤ bareContacts G (J ∩ H) u) : H.filter (Bare G u) ⊆ J := by
  obtain ⟨_,hu8,hu10⟩ := mem_filter.mp hu
  have hu2 : bareContacts G H u = 2 := by
    obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) u
    omega
  have hRow : (J ∩ H).filter (Bare G u) = H.filter (Bare G u) := by
    apply eq_of_subset_of_card_le (filter_subset_filter _ inter_subset_right)
    change bareContacts G H u ≤ bareContacts G (J ∩ H) u
    omega
  intro x hx
  rw [← hRow] at hx
  exact (mem_inter.mp (mem_filter.mp hx).1).1

open Classical in
theorem rank_twelve_eight_ten_isolate_complement_independent
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hColumns : ∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2) :
    G.IsIndepSet (↑(eightTenHighs G H \ J) : Set (Fin 67)) := by
  intro u hu w hw _ huw
  have huP := (mem_sdiff.mp hu).1
  obtain ⟨huH,hu8,hu10⟩ := mem_filter.mp huP
  have hwH : w ∈ H := (filter_subset _ _) (mem_sdiff.mp hw).1
  have hColumnsU := hColumns u (mem_sdiff.mpr ⟨huH,(mem_sdiff.mp hu).2⟩)
  have hBare := rank_twelve_eight_ten_pure ctx hH hAlpha huH hu10 hu8 w huw
  have hwR : w ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hwH,hBare⟩
  exact (mem_sdiff.mp hw).2 (rank_twelve_eight_ten_omitted_family_bare_neighbors_selected huP hColumnsU.ge hwR)

#print axioms rank_twelve_eight_ten_isolate_complement_independent
end Erdos151.Order67
