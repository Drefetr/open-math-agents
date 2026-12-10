import Order67ThirteenHighTwelveElevenOne

/-! High-neighbor constraints for a rank-twelve (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
/-- Every high bare neighbor of an (11,2) hub has at most four high bare contacts. -/
theorem rank_twelve_eleven_two_neighbor_high_contacts_le_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (hH : H.card = 13) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (huv : Bare G u v) : bareContacts G H v ≤ 4 := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hvB : v ∈ B := mem_filter.mpr ⟨mem_univ _, huv⟩
  have hWidth : (B ∩ H).card = 9 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hOutside : (H \ B).card = 4 := by
    have h := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidth, hH] at h
    omega
  have hSub : H.filter (Bare G v) ⊆ H \ B := by
    intro x hx
    have hvx := (mem_filter.mp hx).2.1
    have hxB : x ∉ B := fun hxB => hB hvB hxB hvx.ne hvx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hxB⟩
  have hHigh := card_le_card hSub
  change bareContacts G H v ≤ (H \ B).card at hHigh
  omega

open Classical in
/-- Such a neighbor has grade at most ten; grade ten forces profile (10,6). -/
theorem rank_twelve_eleven_two_neighbor_grade_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (huv : Bare G u v) :
    bareDegree G v ≤ 10 ∧ (bareDegree G v = 10 → spokes G H v = 6 ∧ bareContacts G H v = 4) := by
  have hh := rank_twelve_eleven_two_neighbor_high_contacts_le_four hH hu11 hu2 huv
  have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hvH
  have hs := hSpokes v hvH
  have hCut := (bare_row_cut (G := G) (H := H) v).1
  have hCut2 := (bare_row_cut (G := G) (H := H) v).2
  change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
  change (bareRow G v ∩ H).card = bareContacts G H v at hCut2
  have hn11 : bareDegree G v ≠ 11 := by
    intro hv11
    have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hvH hv11
    omega
  refine ⟨by omega, ?_⟩
  intro hv10
  have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hvH hv10
  omega

#print axioms rank_twelve_eleven_two_neighbor_high_contacts_le_four
#print axioms rank_twelve_eleven_two_neighbor_grade_profile
end Erdos151.Order67
