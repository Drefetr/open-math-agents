import Order67ThirteenHighTwelveElevenThreeTwoHighTwoLargeDeficit

/-! Two large externals are both missed by each selected new high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_two_high_two_large_new_high_misses_first
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwGrade : 10 ≤ bareDegree G w)
    (hxW : x ∈ (H \ bareRow G u).erase u) (hxGrade : 10 ≤ bareDegree G x)
    (hwx : w ≠ x) : ¬ G.Adj w q := by
  let B := bareRow G u
  let W := (H \ B).erase u
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have huJ := omitted_of_positive_low_contacts (H := H) hJ (by
    have hh := hSat.2.2.1
    omega : 0 < bareContacts G (J \ H) u)
  have hqu : q ≠ u := fun he => huJ (he ▸ hqJ)
  have hqW : q ∈ W := mem_erase.mpr ⟨hqu, mem_sdiff.mpr ⟨hqH, hqB⟩⟩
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
  have hqx : q ≠ x := by intro he; subst x; omega
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : (B ∩ H).card = 8 := hSat.1
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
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
  have hwu := ne_of_mem_erase hwW
  have hwT : w ∈ T := hTcontains w (mem_erase.mpr ⟨hwu,
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzw⟩, hwH⟩⟩)
  have hxT := rank_twelve_eleven_three_two_high_probe_not_two_large c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hwW hwGrade hxW hxGrade hDef hwT hwx
  have hTsubErase : T ⊆ W.erase x := fun y hy => mem_erase.mpr
    ⟨fun he => hxT (he ▸ hy), hTsub hy⟩
  have hWE3 : (W.erase x).card = 3 := by rw [card_erase_of_mem hxW, hW4]
  have hEq : T = W.erase x := eq_of_subset_of_card_le hTsubErase (by omega)
  have hqT : q ∈ T := hEq.symm ▸ mem_erase.mpr ⟨hqx, hqW⟩
  have hwq : w ≠ q := by intro he; subst w; omega
  exact hTind hwT hqT hwq

#print axioms rank_twelve_eleven_three_two_high_two_large_new_high_misses_first
end Erdos151.Order67
