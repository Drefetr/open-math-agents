import Order67ThirteenHighTwelveElevenThreeTwoHighNoTwoLarge

/-! A unique large external high misses each selected new high bare. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_two_high_large_omission_misses_new_high_bare
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwGrade : 10 ≤ bareDegree G w) :
    ¬ Bare G w q := by
  intro hwq
  let B := bareRow G u
  let W := (H \ B).erase u
  let N := (J ∩ H) \ B
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have huJ := omitted_of_positive_low_contacts (H := H) hJ (by
    have hh := hSat.2.2.1
    omega : 0 < bareContacts G (J \ H) u)
  have hN2 : N.card = 2 := rank_twelve_eleven_three_successor_selects_exactly_two_new_highs c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hqN : q ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hqJ, hqH⟩, hqB⟩
  have hNE : (N.erase q).card = 1 := by rw [card_erase_of_mem hqN, hN2]
  obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < (N.erase q).card)
  have hrq := ne_of_mem_erase hr
  have hrN := mem_of_mem_erase hr
  have hrJ := (mem_inter.mp (mem_sdiff.mp hrN).1).1
  have hrH := (mem_inter.mp (mem_sdiff.mp hrN).1).2
  have hrB := (mem_sdiff.mp hrN).2
  have hru : r ≠ u := fun he => huJ (he ▸ hrJ)
  have hrW : r ∈ W := mem_erase.mpr ⟨hru, mem_sdiff.mpr ⟨hrH, hrB⟩⟩
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : (B ∩ H).card = 8 := hSat.1
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hq7 := hSat.2.2.2 q (mem_inter.mpr ⟨hqJ, hqH⟩)
  have hqCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hqH
  have hq9 : bareDegree G q ≤ 9 := by
    by_contra! hn
    by_cases he : bareDegree G q = 11
    · have hh := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hqH he
      omega
    · have he10 : bareDegree G q = 10 := by omega
      have hh := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hqH he10
      omega
  have hwqNe : w ≠ q := by intro he; subst w; omega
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
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hwT : w ∈ T := hTcontains w (mem_erase.mpr ⟨ne_of_mem_erase hwW,
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzw⟩, hwH⟩⟩)
  have hqT : q ∉ T := fun h => hTind hwT h hwqNe hwq.1
  have hSub : T ⊆ W.erase q := fun y hy => mem_erase.mpr ⟨fun he => hqT (he ▸ hy), hTsub hy⟩
  have hqW : q ∈ W := mem_erase.mpr ⟨fun he => huJ (he ▸ hqJ), mem_sdiff.mpr ⟨hqH, hqB⟩⟩
  have hWE3 : (W.erase q).card = 3 := by rw [card_erase_of_mem hqW, hW4]
  have hTEq : T = W.erase q := eq_of_subset_of_card_le hSub (by omega)
  have hrT : r ∈ T := hTEq.symm ▸ mem_erase.mpr ⟨hrq, hrW⟩
  have hr7 : spokes G H r = 7 := hSat.2.2.2 r (mem_inter.mpr ⟨hrJ, hrH⟩)
  have hrNoHigh : bareContacts G H r = 0 := by
    change (H.filter (Bare G r)).card = 0
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y hyH hry
    by_cases hyB : y ∈ B
    · exact hJ hrJ (hSat.2.1 (mem_inter.mpr ⟨hyB, hyH⟩)) hry.1.ne hry.1
    · by_cases hyJ : y ∈ J
      · exact hJ hrJ hyJ hry.1.ne hry.1
      · have hyu : y ≠ u := fun he => by
          subst y
          exact hrB (mem_filter.mpr ⟨mem_univ _, ⟨hry.1.symm, fun ⟨a, hua, hra⟩ => hry.2 ⟨a, hra, hua⟩⟩⟩)
        have hyq : y ≠ q := fun he => hyJ (he ▸ hqJ)
        have hyW : y ∈ W := mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hyB⟩⟩
        have hyT : y ∈ T := hTEq.symm ▸ mem_erase.mpr ⟨hyq, hyW⟩
        exact hTind hrT hyT hry.1.ne hry.1
  have hrGrade : bareDegree G r = 7 := by
    have hCut := (bare_row_cut (G := G) (H := H) r).1
    have hCut2 := (bare_row_cut (G := G) (H := H) r).2
    change (bareRow G r ∩ H).card + spokes G H r = bareDegree G r at hCut
    change (bareRow G r ∩ H).card = bareContacts G H r at hCut2
    omega
  have hrw : r ≠ w := by intro he; subst r; omega
  have hRIn : r ∈ T.erase w := mem_erase.mpr ⟨hrw, hrT⟩
  have hRest1 : ((T.erase w).erase r).card = 1 := by
    rw [card_erase_of_mem hRIn, card_erase_of_mem hwT, hT3]
  have hEach : ∀ y ∈ (T.erase w).erase r, bareDegree G y ≤ 9 := by
    intro y hy
    have hyw := ne_of_mem_erase (mem_of_mem_erase hy)
    have hyT := mem_of_mem_erase (mem_of_mem_erase hy)
    have hyW := hTsub hyT
    by_contra! hn
    exact rank_twelve_eleven_three_two_high_no_two_large_externals c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hwW hwGrade hyW (by omega) hyw.symm
  have hSmall := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hRest1, one_mul] at hSmall
  have hEraseR := sum_erase_add (T.erase w) (fun y => bareDegree G y) hRIn
  have hEraseW := sum_erase_add T (fun y => bareDegree G y) hwT
  have hwCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hwH
  omega

#print axioms rank_twelve_eleven_three_two_high_large_omission_misses_new_high_bare
end Erdos151.Order67
