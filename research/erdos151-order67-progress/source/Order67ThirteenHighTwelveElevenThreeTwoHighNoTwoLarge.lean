import Order67ThirteenHighTwelveElevenThreeTwoHighTwoLargeGradeSeven

/-! The two-new-high successor has at most one large external high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_two_high_no_two_large_externals
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwGrade : 10 ≤ bareDegree G w)
    (hxW : x ∈ (H \ bareRow G u).erase u) (hxGrade : 10 ≤ bareDegree G x)
    (hwx : w ≠ x) : False := by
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
  have hLargeNotJ (v : Fin 67) (hvW : v ∈ W) (hvGrade : 10 ≤ bareDegree G v) : v ∉ J := by
    intro hvJ
    have hvH := (mem_sdiff.mp (mem_of_mem_erase hvW)).1
    have hv7 := hSat.2.2.2 v (mem_inter.mpr ⟨hvJ, hvH⟩)
    have hvCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hvH
    by_cases he : bareDegree G v = 11
    · have hh := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hvH he
      omega
    · have he10 : bareDegree G v = 10 := by omega
      have hh := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hvH he10
      omega
  have hwO : w ∈ O := mem_sdiff.mpr ⟨hwW, hLargeNotJ w hwW hwGrade⟩
  have hxO : x ∈ O := mem_sdiff.mpr ⟨hxW, hLargeNotJ x hxW hxGrade⟩
  have hPairSub : ({w,x} : Finset (Fin 67)) ⊆ O := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hPair : O = {w,x} := by
    apply (eq_of_subset_of_card_le hPairSub ?_).symm
    simp [hwx, hO2]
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
  have hxT := rank_twelve_eleven_three_two_high_probe_not_two_large c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hwW hwGrade hxW hxGrade hDef hwT hwx
  have hTE2 : (T.erase w).card = 2 := by rw [card_erase_of_mem hwT, hT3]
  have hEach : ∀ y ∈ T.erase w, bareDegree G y ≤ 7 := by
    intro y hy
    have hyw := ne_of_mem_erase hy
    have hyT := mem_of_mem_erase hy
    have hyW := hTsub hyT
    have hyH := (mem_sdiff.mp (mem_of_mem_erase hyW)).1
    have hyB := (mem_sdiff.mp (mem_of_mem_erase hyW)).2
    have hyJ : y ∈ J := by
      by_contra hn
      have hyO : y ∈ O := mem_sdiff.mpr ⟨hyW, hn⟩
      rw [hPair] at hyO
      simp only [mem_insert, mem_singleton] at hyO
      rcases hyO with he | he
      · exact hyw he
      · exact hxT (he ▸ hyT)
    have hh := rank_twelve_eleven_three_two_high_two_large_new_high_grade_seven c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hyJ hyH hyB hwW hwGrade hxW hxGrade hwx
    omega
  have hSmall := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hTE2] at hSmall
  have hErase := sum_erase_add T (fun y => bareDegree G y) hwT
  have hwCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hwH
  omega

#print axioms rank_twelve_eleven_three_two_high_no_two_large_externals
end Erdos151.Order67