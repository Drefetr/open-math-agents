import Order67ThirteenHighTwelveElevenThreeNewHighNoD

/-! Old-to-omitted high crossing count in the one-new-high branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
/-- With eight old highs each sending at most one contact to three omitted
highs, and each omitted high receiving one, at most one omitted high can
receive four or more. -/
theorem rank_twelve_eight_three_contacts_at_most_one_large
    {G : SimpleGraph (Fin 67)} {S O : Finset (Fin 67)}
    (hS8 : S.card = 8) (hO3 : O.card = 3)
    (hOut : ∀ x ∈ S, bareContacts G O x ≤ 1)
    (hIn : ∀ y ∈ O, 1 ≤ bareContacts G S y) :
    (O.filter fun y => 4 ≤ bareContacts G S y).card ≤ 1 := by
  let D := O.filter fun y => 4 ≤ bareContacts G S y
  have hEach : ∀ y ∈ O, 1 + (if y ∈ D then 3 else 0) ≤ bareContacts G S y := by
    intro y hy
    by_cases hyD : y ∈ D
    · have hh := (mem_filter.mp hyD).2
      simp only [hyD, ite_true]
      omega
    · have hh := hIn y hy
      simp only [hyD, ite_false, add_zero]
      exact hh
  have hLower := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter] at hLower
  simp only [sum_const, smul_eq_mul] at hLower
  have hFilter : O.filter (· ∈ D) = D := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
  rw [hFilter, hO3] at hLower
  have hUpper := sum_le_sum hOut
  rw [sum_const, smul_eq_mul, mul_one, hS8] at hUpper
  have hSwap := sum_bareContacts_comm (G := G) S O
  change D.card ≤ 1
  omega

open Classical in
/-- In the one-new-high branch, at most one omitted external high has bare
grade at least ten. -/
theorem rank_twelve_eleven_three_one_new_high_at_most_one_large_omission
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u) :
    ((((H \ bareRow G u).erase u) \ J).filter fun x => 10 ≤ bareDegree G x).card ≤ 1 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let O := W \ J
  let N := (J ∩ H) \ B
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hS8 : S.card = 8 := hSat.1
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by
    have hr := hSat.2.2.1
    omega : 0 < bareContacts G (J \ H) u)
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hqN : q ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hqJ, hqH⟩, hqB⟩
  have hN1 : N.card = 1 := by
    have hp := card_pos.mpr ⟨q, hqN⟩
    change N.card ≤ 1 at hNew
    omega
  have hWN : W ∩ J = N := by
    ext x
    simp only [W, N, mem_inter, mem_erase, mem_sdiff]
    constructor
    · rintro ⟨⟨_, hxH, hxB⟩, hxJ⟩
      exact ⟨⟨hxJ, hxH⟩, hxB⟩
    · rintro ⟨⟨hxJ, hxH⟩, hxB⟩
      exact ⟨⟨fun he => huJ (he ▸ hxJ), hxH, hxB⟩, hxJ⟩
  have hO3 : O.card = 3 := by
    have hc := card_sdiff_add_card_inter W J
    change O.card + (W ∩ J).card = W.card at hc
    rw [hWN, hN1, hW4] at hc
    omega
  have hOut (x : Fin 67) (hx : x ∈ S) : bareContacts G O x ≤ 1 := by
    have hxH := (mem_inter.mp hx).2
    have hux := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxu : Bare G x u := ⟨hux.1.symm, fun ⟨z, hxz, huz⟩ => hux.2 ⟨z, huz, hxz⟩⟩
    have hx7 := hSat.2.2.2 x (mem_inter.mpr ⟨hSat.2.1 hx, hxH⟩)
    have hxCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hxH
    have hx9 : bareDegree G x ≤ 9 := by
      by_contra! hn
      by_cases hx11 : bareDegree G x = 11
      · have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hxH hx11
        omega
      · have hx10 : bareDegree G x = 10 := by omega
        have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hx10
        omega
    have hCut := (bare_row_cut (G := G) (H := H) x).1
    have hCut2 := (bare_row_cut (G := G) (H := H) x).2
    change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
    change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
    have hHigh : (H.filter (Bare G x)).card ≤ 2 := by
      change bareContacts G H x ≤ 2
      omega
    have huContact : u ∈ H.filter (Bare G x) := mem_filter.mpr ⟨huH, hxu⟩
    have hSub : O.filter (Bare G x) ⊆ (H.filter (Bare G x)).erase u := by
      intro y hy
      have hyO := (mem_filter.mp hy).1
      have hyW := (mem_sdiff.mp hyO).1
      have hyH := (mem_sdiff.mp (mem_of_mem_erase hyW)).1
      exact mem_erase.mpr ⟨ne_of_mem_erase hyW, mem_filter.mpr ⟨hyH, (mem_filter.mp hy).2⟩⟩
    have hc := card_le_card hSub
    rw [card_erase_of_mem huContact] at hc
    change (O.filter (Bare G x)).card ≤ 1
    omega
  have hIn (w : Fin 67) (hw : w ∈ O) : 1 ≤ bareContacts G S w := by
    have hwW := (mem_sdiff.mp hw).1
    have hwJ := (mem_sdiff.mp hw).2
    have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
    have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
    exact rank_twelve_eleven_three_one_new_high_omitted_external_sees_old_high c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hNew hwH (ne_of_mem_erase hwW) hwB hwJ
  have hCount := rank_twelve_eight_three_contacts_at_most_one_large hS8 hO3 hOut hIn
  have hSub : O.filter (fun w => 10 ≤ bareDegree G w) ⊆ O.filter (fun w => 4 ≤ bareContacts G S w) := by
    intro w hw
    have hwO := (mem_filter.mp hw).1
    have hwGrade := (mem_filter.mp hw).2
    have hwW := (mem_sdiff.mp hwO).1
    have hwJ := (mem_sdiff.mp hwO).2
    have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
    have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
    have hh := rank_twelve_eleven_three_one_new_high_large_omission_has_four_old_contacts c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwH (ne_of_mem_erase hwW) hwB hwJ hwGrade
    exact mem_filter.mpr ⟨hwO, hh⟩
  have hc := card_le_card hSub
  change (O.filter fun w => 10 ≤ bareDegree G w).card ≤ 1
  omega

open Classical in
/-- In the one-new-high branch, some omitted external high has bare grade at
least ten. -/
theorem rank_twelve_eleven_three_one_new_high_exists_large_omission
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u) :
    ∃ w ∈ ((H \ bareRow G u).erase u) \ J, 10 ≤ bareDegree G w := by
  let B := bareRow G u
  let W := (H \ B).erase u
  let N := (J ∩ H) \ B
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hS8 : (B ∩ H).card = 8 := hSat.1
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by
    have hr := hSat.2.2.1
    omega : 0 < bareContacts G (J \ H) u)
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hqN : q ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hqJ, hqH⟩, hqB⟩
  have hN1 : N.card ≤ 1 := hNew
  have hq7 : spokes G H q = 7 := hSat.2.2.2 q (mem_inter.mpr ⟨hqJ, hqH⟩)
  have hqCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hqH
  have hq9 : bareDegree G q ≤ 9 := by
    by_contra! hn
    by_cases hq11 : bareDegree G q = 11
    · have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hqH hq11
      omega
    · have hq10 : bareDegree G q = 10 := by omega
      have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hqH hq10
      omega
  by_contra! hNone
  have hWCap : ∀ x ∈ W, bareDegree G x ≤ 9 := by
    intro x hxW
    by_cases hxJ : x ∈ J
    · have hxH := (mem_sdiff.mp (mem_of_mem_erase hxW)).1
      have hxB := (mem_sdiff.mp (mem_of_mem_erase hxW)).2
      have hxN : x ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ, hxH⟩, hxB⟩
      have he := (card_le_one.mp hN1) x hxN q hqN
      simpa [he] using hq9
    · have hh := hNone x (mem_sdiff.mpr ⟨hxW, hxJ⟩)
      omega
  have hSome : (W \ J).Nonempty := by
    by_contra hn
    have he : W \ J = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hs := sdiff_eq_empty_iff_subset.mp he
    have hs' : W ⊆ N := by
      intro x hxW
      have hxJ := hs hxW
      have hxH := (mem_sdiff.mp (mem_of_mem_erase hxW)).1
      have hxB := (mem_sdiff.mp (mem_of_mem_erase hxW)).2
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ, hxH⟩, hxB⟩
    have hc := card_le_card hs'
    omega
  obtain ⟨w, hw⟩ := hSome
  have hwW := (mem_sdiff.mp hw).1
  have hwJ := (mem_sdiff.mp hw).2
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
  have hProbe := rank_twelve_eleven_three_one_new_high_omitted_external_probe c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hwH (ne_of_mem_erase hwW) hwB hwJ
  obtain ⟨x, hxBH, _, hx9, hx7⟩ := hProbe.1
  have hxH := (mem_inter.mp hxBH).2
  have hux := (mem_filter.mp (mem_inter.mp hxBH).1).2
  obtain ⟨T, hT3, _, hTsub, _, hGradeSum, _⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_external_triple c hH hAlpha hSpokes
      huH hu11 hu3 hxH hux hx9 hx7
  change T ⊆ W at hTsub
  have hEach : ∀ y ∈ T, bareDegree G y ≤ 9 := fun y hy => hWCap y (hTsub hy)
  have hs := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hT3] at hs
  omega

#print axioms rank_twelve_eleven_three_one_new_high_exists_large_omission
#print axioms rank_twelve_eleven_three_one_new_high_at_most_one_large_omission
#print axioms rank_twelve_eight_three_contacts_at_most_one_large
end Erdos151.Order67
