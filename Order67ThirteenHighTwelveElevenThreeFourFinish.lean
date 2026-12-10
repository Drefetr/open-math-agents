import Order67ThirteenHighTwelveElevenThreeFourNoCommonTen

/-! Mixed (11,3)/(11,4) hubs violate the local eleven row floor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_no_eleven_three_four_hubs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4) : False := by
  let B := bareRow G v
  let V := B ∩ H
  let U := bareRow G u ∩ H
  let C := U ∩ V
  have hCommon : 6 ≤ C.card := rank_twelve_eleven_three_four_common_at_least_six
    c hH hAlpha hSpokes huH hu11 hu3 hvH hvu hv11 hv4
  have huv := (rank_twelve_eleven_three_four_hub_geometry c hH hAlpha hSpokes
    huH hu11 hu3 hvH hvu hv11 hv4).1
  have hB : G.IsIndepSet B := bare_row_independent v
  have hB11 : B.card = 11 := (bare_row_card v).trans hv11
  have hV7 : V.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change V.card + spokes G H v = bareDegree G v at hc
    omega
  have hEach : ∀ x ∈ V, bareDegree G x + (if x ∈ C then 2 else 0) ≤ 11 := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hxH
    by_cases hxC : x ∈ C
    · have hn : bareDegree G x ≠ 10 := fun he =>
        rank_twelve_eleven_three_four_no_common_ten c hH hAlpha hSpokes
          huH hu11 hu3 hvH hvu hv11 hv4 hxC he
      have hxU := (mem_inter.mp hxC).1
      have hux := (mem_filter.mp (mem_inter.mp hxU).1).2
      have hCap := rank_twelve_eleven_three_neighbor_grade_le_ten c hH hAlpha hSpokes
        huH hu11 hu3 hxH hux
      simp only [if_pos hxC]
      omega
    · simpa [hxC] using hb
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
  simp only [sum_const, smul_eq_mul] at hHigh
  have hEq : V.filter (fun x => x ∈ C) = C := by
    ext x
    simp only [mem_filter, C, mem_inter]
    tauto
  rw [hEq, hV7] at hHigh
  have hCards := card_sdiff_add_card_inter B H
  change (B \ H).card + V.card = B.card at hCards
  have hLow := sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ B \ H, bareDegree G x) + (∑ x ∈ V, bareDegree G x) = _ at hPart
  have hvB : v ∉ B := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have huB : u ∉ B := by
    intro hx
    have hvuBare := (mem_filter.mp hx).2
    exact huv ⟨ hvuBare.1.symm, fun ⟨ a, hua, hva ⟩ => hvuBare.2 ⟨ a, hva, hua ⟩ ⟩
  have hAll : bareContacts G B v = 11 := by
    change (B.filter (Bare G v)).card = 11
    have he : B.filter (Bare G v) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hB11]
  have hUcontact : C.card ≤ bareContacts G B u := by
    have hh : C ⊆ B.filter (Bare G u) := by
      intro x hx
      have hxU := (mem_inter.mp hx).1
      have hxV := (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨ (mem_inter.mp hxV).1, (mem_filter.mp (mem_inter.mp hxU).1).2 ⟩
    exact card_le_card hh
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({v,u} : Finset (Fin 67))) (t := univ \ B)
    (f := fun x => bareContacts G B x - 2)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
  simp [hvu] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ x ∈ B, bareDegree G x) = effective G B + _ at hRaw
  have hLocal := rank_twelve_eleven_four_bare_row_local c hH hAlpha hSpokes hvH hv11 (by omega)
  have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
  omega

#print axioms rank_twelve_no_eleven_three_four_hubs
end Erdos151.Order67
