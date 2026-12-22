import Order67ThirteenHighTwelveElevenThreeTwoHighEightBareOther

/-! No large external high survives the two-new-high case. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_two_high_no_large_external
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwGrade : 10 ≤ bareDegree G w) : False := by
  let B := bareRow G u
  let W := (H \ B).erase u
  let O := W \ J
  let N := (J ∩ H) \ B
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have huJ := omitted_of_positive_low_contacts (H := H) hJ (by
    have hh := hSat.2.2.1
    omega : 0 < bareContacts G (J \ H) u)
  have hN2 : N.card = 2 := rank_twelve_eleven_three_successor_selects_exactly_two_new_highs c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : (B ∩ H).card = 8 := hSat.1
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hWN : W ∩ J = N := by
    ext y
    simp only [W, N, mem_inter, mem_erase, mem_sdiff]
    constructor
    · rintro ⟨⟨_, hyH, hyB⟩, hyJ⟩
      exact ⟨⟨hyJ, hyH⟩, hyB⟩
    · rintro ⟨⟨hyJ, hyH⟩, hyB⟩
      exact ⟨⟨fun he => huJ (he ▸ hyJ), hyH, hyB⟩, hyJ⟩
  have hO2 : O.card = 2 := by
    have hc := card_sdiff_add_card_inter W J
    change O.card + (W ∩ J).card = W.card at hc
    rw [hWN, hN2, hW4] at hc
    omega
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hwJ : w ∉ J := by
    intro hwJ
    have hw7 := hSat.2.2.2 w (mem_inter.mpr ⟨hwJ, hwH⟩)
    have hwCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hwH
    by_cases he : bareDegree G w = 11
    · have hh := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hwH he
      omega
    · have he10 : bareDegree G w = 10 := by omega
      have hh := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hwH he10
      omega
  have hwO : w ∈ O := mem_sdiff.mpr ⟨hwW, hwJ⟩
  have hwCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hwH
  obtain ⟨⟨z, hzS, hwz, hz9, hz7⟩, _⟩ :=
    rank_twelve_eleven_three_large_external_sees_old_nine_and_has_external_degree_one c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hwW hwGrade
  have hzH := (mem_inter.mp hzS).2
  have huz := (mem_filter.mp (mem_inter.mp hzS).1).2
  have hzw : Bare G z w := ⟨hwz.1.symm, fun ⟨a, hza, hwa⟩ => hwz.2 ⟨a, hwa, hza⟩⟩
  obtain ⟨T, hT3, hTind, hTsub, hTcontains, hGrade, hDef⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_external_triple c hH hAlpha hSpokes
      huH hu11 hu3 hzH huz hz9 hz7
  change T ⊆ W at hTsub
  have hwT : w ∈ T := hTcontains w (mem_erase.mpr ⟨ne_of_mem_erase hwW,
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzw⟩, hwH⟩⟩)
  have hTE2 : (T.erase w).card = 2 := by rw [card_erase_of_mem hwT, hT3]
  have hOE1 : (O.erase w).card = 1 := by rw [card_erase_of_mem hwO, hO2]
  have hSome : ∃ y ∈ T.erase w, y ∈ J := by
    by_contra! hn
    have hs : T.erase w ⊆ O.erase w := by
      intro y hy
      exact mem_erase.mpr ⟨ne_of_mem_erase hy,
        mem_sdiff.mpr ⟨hTsub (mem_of_mem_erase hy), hn y hy⟩⟩
    have hh := card_le_card hs
    omega
  obtain ⟨y, hyT, hyJ⟩ := hSome
  have hyw := ne_of_mem_erase hyT
  have hyT0 := mem_of_mem_erase hyT
  have hyW := hTsub hyT0
  have hyH := (mem_sdiff.mp (mem_of_mem_erase hyW)).1
  have hyB := (mem_sdiff.mp (mem_of_mem_erase hyW)).2
  have hy8 := rank_twelve_eleven_three_two_high_large_external_new_high_grade_le_eight c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hyJ hyH hyB hwW hwGrade
  have hRest1 : ((T.erase w).erase y).card = 1 := by rw [card_erase_of_mem hyT, hTE2]
  have hEach : ∀ a ∈ (T.erase w).erase y, bareDegree G a ≤ 9 := by
    intro a ha
    have haw := ne_of_mem_erase (mem_of_mem_erase ha)
    have haT := mem_of_mem_erase (mem_of_mem_erase ha)
    have haW := hTsub haT
    by_contra! hLarge
    exact rank_twelve_eleven_three_two_high_no_two_large_externals c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hwW hwGrade haW (by omega) haw.symm
  have hSmall := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hRest1, one_mul] at hSmall
  have hEraseY := sum_erase_add (T.erase w) (fun a => bareDegree G a) hyT
  have hEraseW := sum_erase_add T (fun a => bareDegree G a) hwT
  obtain ⟨a, haEq⟩ := card_eq_one.mp hRest1
  have haE : a ∈ (T.erase w).erase y := haEq.symm ▸ mem_singleton_self a
  have hay := ne_of_mem_erase haE
  have haTW := mem_of_mem_erase haE
  have haw := ne_of_mem_erase haTW
  have haT := mem_of_mem_erase haTW
  have haW := hTsub haT
  have haH := (mem_sdiff.mp (mem_of_mem_erase haW)).1
  have haB := (mem_sdiff.mp (mem_of_mem_erase haW)).2
  have ha9cap := hEach a haE
  rw [haEq] at hSmall hEraseY
  simp only [sum_singleton] at hSmall hEraseY
  have hy8eq : bareDegree G y = 8 := by omega
  have ha9 : bareDegree G a = 9 := by omega
  have haJ : a ∉ J := by
    intro haJ
    have hh := rank_twelve_eleven_three_two_high_large_external_new_high_grade_le_eight c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep haJ haH haB hwW hwGrade
    omega
  have hya := rank_twelve_eleven_three_two_high_new_grade_eight_bare_other_omission c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hyJ hyH hyB hy8eq hwW hwGrade haW haJ haw
  exact hTind hyT0 haT hay.symm hya.1

#print axioms rank_twelve_eleven_three_two_high_no_large_external
end Erdos151.Order67