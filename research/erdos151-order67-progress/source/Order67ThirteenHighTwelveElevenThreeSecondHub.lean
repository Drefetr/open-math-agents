import Order67ThirteenHighTwelveElevenThreeSharedLocal

/-! High-grade restrictions around an (11,3) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
/-- Every high bare neighbor of an (11,3) hub has grade at most ten. -/
theorem rank_twelve_eleven_three_neighbor_grade_le_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hxH : x ∈ H) (hux : Bare G u x) : bareDegree G x ≤ 10 := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _, hux⟩
  have hWidth : (B ∩ H).card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidth, hH] at hc
    omega
  have hSub : H.filter (Bare G x) ⊆ H \ B := by
    intro y hy
    have hyH := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2.1
    have hyB : y ∉ B := fun hyB => hB hxB hyB hxy.ne hxy
    exact mem_sdiff.mpr ⟨hyH, hyB⟩
  have hHigh := card_le_card hSub
  change bareContacts G H x ≤ (H \ B).card at hHigh
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hCut2 := (bare_row_cut (G := G) (H := H) x).2
  change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
  change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
  have hCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hxH
  by_contra! hn
  have hx11 : bareDegree G x = 11 := by omega
  have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hxH hx11
  omega

open Classical in
/-- A (10,6) high bare to an (11,3) hub forces a second grade-eleven high,
which is bare to all three forced external (10,6) highs. -/
theorem rank_twelve_eleven_three_ten_six_neighbor_forces_second_hub
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hqH : q ∈ H) (huq : Bare G u q) (hq10 : bareDegree G q = 10)
    (hq6 : spokes G H q = 6) :
    ∃ T : Finset (Fin 67), ∃ r ∈ (H \ bareRow G u).erase u,
      T.card = 3 ∧ T ⊆ (H \ bareRow G u).erase u ∧ r ∉ T ∧ bareDegree G r = 11 ∧
      ∀ w ∈ T, bareDegree G w = 10 ∧ spokes G H w = 6 ∧ Bare G w r := by
  let B := bareRow G u
  let W := (H \ B).erase u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidth, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  obtain ⟨T, hT3, hTind, hTsub, hTGrade⟩ :=
    rank_twelve_eleven_three_ten_six_neighbor_forces_external_triple c hH hAlpha hSpokes
      huH hu11 hu3 hqH huq hq10 hq6
  change T ⊆ W at hTsub
  let U := W \ T
  have hU1 : U.card = 1 := by
    have hc := card_sdiff_add_card_inter W T
    rw [inter_eq_right.mpr hTsub, hT3, hW4] at hc
    change U.card + 3 = 4 at hc
    omega
  obtain ⟨r, hrEq⟩ := card_eq_one.mp hU1
  have hrU : r ∈ U := by rw [hrEq]; simp
  have hrW := (mem_sdiff.mp hrU).1
  have hrT := (mem_sdiff.mp hrU).2
  have hEvery (w : Fin 67) (hwT : w ∈ T) :
      ∃ x ∈ bareRow G w ∩ H, bareDegree G x = 11 := by
    have hwW := hTsub hwT
    have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
    have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
    have hw10 := (hTGrade w hwT).1
    have hw6 := (hTGrade w hwT).2
    have hSub : (H \ B).filter (Bare G w) ⊆ U := by
      intro x hx
      have hxH := (mem_sdiff.mp (mem_filter.mp hx).1).1
      have hxB := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hwx := (mem_filter.mp hx).2
      have hxu : x ≠ u := by
        intro he
        subst x
        exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwx.1.symm, fun ⟨z, huz, hwz⟩ => hwx.2 ⟨z, hwz, huz⟩⟩⟩)
      have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
      have hxT : x ∉ T := fun hxT => hTind hwT hxT hwx.1.ne hwx.1
      exact mem_sdiff.mpr ⟨hxW, hxT⟩
    have hOut := card_le_card hSub
    change bareContacts G (H \ B) w ≤ U.card at hOut
    have hCut := (bare_row_cut (G := G) (H := H) w).1
    have hCut2 := (bare_row_cut (G := G) (H := H) w).2
    change (bareRow G w ∩ H).card + spokes G H w = bareDegree G w at hCut
    change (bareRow G w ∩ H).card = bareContacts G H w at hCut2
    have hPartition := bareContacts_partition (I := H) (H := B) (G := G) w
    have hIn : 3 ≤ bareContacts G (H ∩ B) w := by omega
    have hEq : bareContacts G (bareRow G w ∩ H) u = bareContacts G (H ∩ B) w := by
      unfold bareContacts
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_inter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hwx, hxH⟩, hux⟩
        exact ⟨⟨hxH, hux⟩, hwx⟩
      · rintro ⟨⟨hxH, hux⟩, hwx⟩
        exact ⟨⟨hwx, hxH⟩, hux⟩
    have hLocal := rank_twelve_ten_six_three_shared_high_contacts_bare_row_local c hH hAlpha hSpokes
      hwH (ne_of_mem_erase hwW |>.symm) hw10 hw6 (by omega : 3 ≤ bareContacts G (bareRow G w ∩ H) u)
    exact rank_twelve_local_ten_six_has_eleven_high_neighbor c hH hAlpha hSpokes hwH hw10 hw6 hLocal
  have hr11 : bareDegree G r = 11 := by
    obtain ⟨w, hwT⟩ := card_pos.mp (by omega : 0 < T.card)
    obtain ⟨x, hxCH, hx11⟩ := hEvery w hwT
    have hxH := (mem_inter.mp hxCH).2
    have hwx := (mem_filter.mp (mem_inter.mp hxCH).1).2
    have hxB : x ∉ B := by
      intro hxB
      have hb := rank_twelve_eleven_three_neighbor_grade_le_ten c hH hAlpha hSpokes
        huH hu11 hu3 hxH (mem_filter.mp hxB).2
      omega
    have hxu : x ≠ u := by
      intro he
      subst x
      have hwW := hTsub hwT
      have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
      exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwx.1.symm, fun ⟨z, huz, hwz⟩ => hwx.2 ⟨z, hwz, huz⟩⟩⟩)
    have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
    have hxT : x ∉ T := fun hxT => hTind hwT hxT hwx.1.ne hwx.1
    have hxU : x ∈ U := mem_sdiff.mpr ⟨hxW, hxT⟩
    rw [hrEq] at hxU
    have he := mem_singleton.mp hxU
    simpa [he] using hx11
  refine ⟨T, r, hrW, hT3, hTsub, hrT, hr11, ?_⟩
  intro w hwT
  obtain ⟨x, hxCH, hx11⟩ := hEvery w hwT
  have hxH := (mem_inter.mp hxCH).2
  have hwx := (mem_filter.mp (mem_inter.mp hxCH).1).2
  have hxB : x ∉ B := by
    intro hxB
    have hb := rank_twelve_eleven_three_neighbor_grade_le_ten c hH hAlpha hSpokes
      huH hu11 hu3 hxH (mem_filter.mp hxB).2
    omega
  have hxu : x ≠ u := by
    intro he
    subst x
    have hwW := hTsub hwT
    have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
    exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwx.1.symm, fun ⟨z, huz, hwz⟩ => hwx.2 ⟨z, hwz, huz⟩⟩⟩)
  have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
  have hxT : x ∉ T := fun hxT => hTind hwT hxT hwx.1.ne hwx.1
  have hxU : x ∈ U := mem_sdiff.mpr ⟨hxW, hxT⟩
  rw [hrEq] at hxU
  have he := mem_singleton.mp hxU
  exact ⟨(hTGrade w hwT).1, (hTGrade w hwT).2, he ▸ hwx⟩

#print axioms rank_twelve_eleven_three_ten_six_neighbor_forces_second_hub
#print axioms rank_twelve_eleven_three_neighbor_grade_le_ten
end Erdos151.Order67
