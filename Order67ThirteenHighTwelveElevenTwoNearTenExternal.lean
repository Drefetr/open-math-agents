import Order67ThirteenHighTwelveElevenTwoExternalElevenRow

/-! External grade restrictions inside narrow retained-leaf tens. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
/-- An external high selected in a four-high independent set omitting the hub
and its (8,7) leaf has grade at most ten. -/
theorem rank_twelve_eleven_two_near_ten_external_grade_le_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hqI : q ∈ I) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hvH : v ∈ H) (huv : Bare G u v) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hI : G.IsIndepSet I) (hWidth : (I ∩ H).card = 4) (huI : u ∉ I) (hvI : v ∉ I) :
    bareDegree G q ≤ 10 := by
  let B := bareRow G u
  let S := I ∩ H
  let Q := bareRow G q ∩ H
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hqu : q ≠ u := fun he => huI (he ▸ hqI)
  have hvu : v ≠ u := huv.1.ne.symm
  have hqv : ¬ Bare G q v := by
    intro hqv
    have hv9 := rank_twelve_seven_spokes_two_high_neighbors_degree_nine c hH hAlpha hSpokes
      huH hqH hqu hvH hv7 huv hqv
    omega
  have hSub : Q ⊆ ((H \ S).erase u).erase v := by
    intro x hx
    have hxQ := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hqx := (mem_filter.mp hxQ).2
    have hxS : x ∉ S := fun hxS => hI hqI (mem_inter.mp hxS).1 hqx.1.ne hqx.1
    have hxu : x ≠ u := by
      intro he
      subst x
      exact hqB (mem_filter.mpr ⟨mem_univ _, ⟨hqx.1.symm, fun ⟨z, huz, hqz⟩ => hqx.2 ⟨z, hqz, huz⟩⟩⟩)
    have hxv : x ≠ v := fun he => hqv (he ▸ hqx)
    exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxS⟩⟩⟩
  have huS : u ∉ S := fun h => huI (mem_inter.mp h).1
  have hvS : v ∉ S := fun h => hvI (mem_inter.mp h).1
  have hUS : u ∈ H \ S := mem_sdiff.mpr ⟨huH, huS⟩
  have hVS : v ∈ (H \ S).erase u := mem_erase.mpr ⟨hvu, mem_sdiff.mpr ⟨hvH, hvS⟩⟩
  have hDiff : (H \ S).card = 9 := by
    have hc := card_sdiff_add_card_inter H S
    have hs : S ⊆ H := inter_subset_right
    rw [inter_eq_right.mpr hs, hH] at hc
    change S.card = 4 at hWidth
    omega
  have hQ7 : Q.card ≤ 7 := by
    have hc := card_le_card hSub
    rw [card_erase_of_mem hVS, card_erase_of_mem hUS, hDiff] at hc
    omega
  have hCut := (bare_row_cut (G := G) (H := H) q).1
  change Q.card + spokes G H q = bareDegree G q at hCut
  have hCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hqH
  by_contra! hn
  have hq11 : bareDegree G q = 11 := by omega
  have hq4 : 4 ≤ spokes G H q := by omega
  have hqAtMost4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hqH hq11
  have hRow3 := rank_twelve_eleven_two_external_eleven_four_row_neighbors_le_three c hH hAlpha hSpokes
    huH hu11 hu2 hqH hqu hqB hq11 hq4
  have hOutside : (H \ B).card = 4 := by
    have hBW : (B ∩ H).card = 9 := by
      have hc := (bare_row_cut (G := G) (H := H) u).1
      change (B ∩ H).card + spokes G H u = bareDegree G u at hc
      omega
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hBW, hH] at hc
    omega
  have hQOut : (Q \ B).card ≤ 2 := by
    have hs : Q \ B ⊆ ((H \ B).erase u).erase q := by
      intro x hx
      have hxQ := (mem_sdiff.mp hx).1
      have hxB := (mem_sdiff.mp hx).2
      have hxH := (mem_inter.mp hxQ).2
      have hqx := (mem_filter.mp (mem_inter.mp hxQ).1).2
      have hxu : x ≠ u := by
        intro he
        subst x
        exact hqB (mem_filter.mpr ⟨mem_univ _, ⟨hqx.1.symm, fun ⟨z, huz, hqz⟩ => hqx.2 ⟨z, hqz, huz⟩⟩⟩)
      have hxq : x ≠ q := hqx.1.ne.symm
      exact mem_erase.mpr ⟨hxq, mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩⟩
    have hqOut : q ∈ (H \ B).erase u := mem_erase.mpr ⟨hqu, mem_sdiff.mpr ⟨hqH, hqB⟩⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem hqOut, card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside] at hc
    omega
  have hQPart := card_sdiff_add_card_inter Q B
  change (Q \ B).card + (Q ∩ B).card = Q.card at hQPart
  change (Q ∩ B).card ≤ 3 at hRow3
  omega

open Classical in
/-- When two external highs are selected, every selected high in the hub's
bare row has grade at most eight. -/
theorem rank_twelve_eleven_two_row_grade_le_eight_with_two_external_highs
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q r x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hI : G.IsIndepSet I) (hqI : q ∈ I) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hrI : r ∈ I) (hrH : r ∈ H) (hrB : r ∉ bareRow G u) (hqr : q ≠ r)
    (hxI : x ∈ I) (hxH : x ∈ H) (hux : Bare G u x) : bareDegree G x ≤ 8 := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent u
  have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _, hux⟩
  have hBW : (B ∩ H).card = 9 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 4 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hBW, hH] at hc
    omega
  have hSub : H.filter (Bare G x) ⊆ ((H \ B).erase q).erase r := by
    intro y hy
    have hyH := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2.1
    have hyB : y ∉ B := fun hyB => hB hxB hyB hxy.ne hxy
    have hyq : y ≠ q := by
      intro he
      subst y
      exact hI hxI hqI hxy.ne hxy
    have hyr : y ≠ r := by
      intro he
      subst y
      exact hI hxI hrI hxy.ne hxy
    exact mem_erase.mpr ⟨hyr, mem_erase.mpr ⟨hyq, mem_sdiff.mpr ⟨hyH, hyB⟩⟩⟩
  have hqOut : q ∈ H \ B := mem_sdiff.mpr ⟨hqH, hqB⟩
  have hrOut : r ∈ (H \ B).erase q := mem_erase.mpr ⟨Ne.symm hqr, mem_sdiff.mpr ⟨hrH, hrB⟩⟩
  have hHigh := card_le_card hSub
  change bareContacts G H x ≤ (((H \ B).erase q).erase r).card at hHigh
  rw [card_erase_of_mem hrOut, card_erase_of_mem hqOut, hOutside] at hHigh
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hCut2 := (bare_row_cut (G := G) (H := H) x).2
  change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
  change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
  have hCap := rank_twelve_eleven_two_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu2 hxH hux
  have hs := hSpokes x hxH
  by_contra! hn
  have hx9 : bareDegree G x = 9 := by omega
  have hx7 : spokes G H x = 7 := by omega
  exact rank_twelve_eleven_two_no_nine_seven_neighbor c hH hAlpha hSpokes huH hu11 hu2 hxH hux hx9 hx7

#print axioms rank_twelve_eleven_two_row_grade_le_eight_with_two_external_highs
#print axioms rank_twelve_eleven_two_near_ten_external_grade_le_ten
end Erdos151.Order67
