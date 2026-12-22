import Order67ThirteenHighTwelveElevenFourPairCommonDGeometry

/-! Two (11,4) hubs share at most one (10,6) high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_eleven_four_pair_common_d_unique
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v x y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4)
    (hx : x ∈ (bareRow G u ∩ H) ∩ (bareRow G v ∩ H)) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6)
    (hy : y ∈ (bareRow G u ∩ H) ∩ (bareRow G v ∩ H)) (hy10 : bareDegree G y = 10) (hy6 : spokes G H y = 6) : x = y := by
  by_contra hxy
  let B := bareRow G x
  let T := B ∩ H
  have hxH := (mem_inter.mp (mem_inter.mp hx).1).2
  have hux := (mem_filter.mp (mem_inter.mp (mem_inter.mp hx).1).1).2
  have hxB : x ∉ B := fun hxB => (mem_filter.mp hxB).2.1.ne rfl
  have hyB : y ∉ B := by
    intro hyB
    have huxB := (mem_inter.mp (mem_inter.mp hx).1).1
    have huyB := (mem_inter.mp (mem_inter.mp hy).1).1
    have hxyBare := (mem_filter.mp hyB).2.1
    exact bare_row_independent u huxB huyB hxyBare.ne hxyBare
  have hBx : G.IsIndepSet B := bare_row_independent x
  have hB10 : B.card = 10 := (bare_row_card x).trans hx10
  have hT4 : T.card = 4 := by
    have hc := (bare_row_cut (G := G) (H := H) x).1
    change T.card + spokes G H x = bareDegree G x at hc
    omega
  have hEach : ∀ z ∈ T, bareDegree G z ≤ 10 + (if z = u then 1 else 0) + (if z = v then 1 else 0) := by
    intro z hz
    have hzH := (mem_inter.mp hz).2
    by_cases hzu : z = u
    · subst z
      simp [hvu.symm, hu11]
    · by_cases hzv : z = v
      · subst z
        simp [hvu, hv11]
      · have hh := rank_twelve_eleven_four_pair_other_grade_le_ten c hH hAlpha hSpokes
          huH hu11 hu4 hvH hvu hv11 hv4 hzH hzu hzv
        simpa [hzu, hzv] using hh
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, hT4] at hHigh
  have hIndU : (∑ z ∈ T, if z = u then 1 else 0) ≤ 1 := by
    have he : (∑ z ∈ T, if z = u then 1 else 0) = (T.filter (fun z => z = u)).card := by rw [← sum_filter]; simp
    rw [he]
    exact card_le_one.mpr (by intro a ha b hb; have haE := (mem_filter.mp ha).2; have hbE := (mem_filter.mp hb).2; omega)
  have hIndV : (∑ z ∈ T, if z = v then 1 else 0) ≤ 1 := by
    have he : (∑ z ∈ T, if z = v then 1 else 0) = (T.filter (fun z => z = v)).card := by rw [← sum_filter]; simp
    rw [he]
    exact card_le_one.mpr (by intro a ha b hb; have haE := (mem_filter.mp ha).2; have hbE := (mem_filter.mp hb).2; omega)
  have hLow := sum_le_sum (s := B \ H) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter B H
  change (B \ H).card + T.card = B.card at hCards
  have hPart := sum_sdiff (f := fun z => bareDegree G z) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ z ∈ B \ H, bareDegree G z) + (∑ z ∈ T, bareDegree G z) = _ at hPart
  have hAll : bareContacts G B x = 10 := by
    change (B.filter (Bare G x)).card = 10
    have he : B.filter (Bare G x) = B := filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2)
    rw [he, hB10]
  have hxGeo := rank_twelve_eleven_four_pair_common_d_geometry c hH hAlpha hSpokes
    huH hu11 hu4 hvH hvu hv11 hv4 hx hx10 hx6
  have hyGeo := rank_twelve_eleven_four_pair_common_d_geometry c hH hAlpha hSpokes
    huH hu11 hu4 hvH hvu hv11 hv4 hy hy10 hy6
  have hContactY : 4 ≤ bareContacts G B y := by
    have hSub : T ⊆ B.filter (Bare G y) := by
      intro z hz
      have hxz := (mem_filter.mp (mem_inter.mp hz).1).2
      have hzH := (mem_inter.mp hz).2
      have hzNx : z ∈ H.filter (Bare G x) := mem_filter.mpr ⟨ hzH, hxz ⟩
      have hzNy : z ∈ H.filter (Bare G y) := hyGeo.symm ▸ (hxGeo ▸ hzNx)
      exact mem_filter.mpr ⟨ (mem_inter.mp hz).1, (mem_filter.mp hzNy).2 ⟩
    have hh := card_le_card hSub
    change T.card ≤ bareContacts G B y at hh
    omega
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({x,y} : Finset (Fin 67))) (t := univ \ B)
    (f := fun z => bareContacts G B z - 2)
    (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
  simp [hxy] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hBx
  change (∑ z ∈ B, bareDegree G z) = effective G B + _ at hRaw
  have hLocal := rank_twelve_eleven_ten_six_neighbor_bare_row_local c hH hAlpha hSpokes huH hu11 (by omega) hxH hux hx10 hx6
  have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hBx hLocal hB10
  omega

#print axioms rank_twelve_eleven_four_pair_common_d_unique
end Erdos151.Order67
