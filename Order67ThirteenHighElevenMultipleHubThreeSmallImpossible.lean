import Order67ThirteenHighElevenMultipleHubThreeSmallTwo
/-! Multiple grade-eleven hubs consume the centre-row excess budget. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_three_small_hubs_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM3 : (H.filter (fun x => bareDegree G x = 11)).card = 3)
    (hAll2 : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≤ 2)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) : False := by
  have hAll1 : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≤ 1 := by
    intro x hx hx11
    have hx2 := hAll2 x hx hx11
    by_contra hn
    have he : spokes G H x = 2 := by omega
    exact rank_eleven_three_small_hubs_no_two_spokes c hH hAlpha hM3 hAll2 hx hx11 he
  have hp1 : spokes G H p = 1 := by
    have hh := rank_eleven_grade_eleven_count_le_spokes_add_two c hH hAlpha hpH hp11
    rw [hM3] at hh
    have hc := hAll1 p hpH hp11
    omega
  let M := H.filter (fun x => bareDegree G x = 11)
  let A := bareRow G p
  let S := H.filter (Bare G p)
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hA11 : A.card = 11 := (TwelveHighUpper.bare_row_card p).trans hp11
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent p
  have hpA : p ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hpM : p ∈ M := mem_filter.mpr ⟨hpH,hp11⟩
  have hMpos : 1 ≤ M.card := card_pos.mpr ⟨p,hpM⟩
  have hEq : A ∩ H = S := by ext x; simp [A,S,bareRow,and_comm]
  have hHub := (rank_eleven_zero_grade_eleven_center_profile c hH hAlpha hZero hpH hp11 hEq).1
  unfold sevenDeficit at hHub
  rw [hEq] at hHub
  have hSpCap := rank_eleven_zero_eights_grade_eleven_spokes_le_four c hH hAlpha hZero hpH hp11
  have hS : S.card + spokes G H p = 11 := by
    have hh := (bare_row_cut (G := G) (H := H) p).1
    change (A ∩ H).card + spokes G H p = bareDegree G p at hh
    rw [hEq,hp11] at hh
    exact hh
  have hLowCard : (A \ H).card = spokes G H p := by
    have hh := card_sdiff_add_card_inter A H
    rw [hEq,hA11] at hh
    omega
  have hEachRaw (x : Fin 67) (hx : x ∈ S) :
      2 * bareDegree G x ≤ 18 + (7 - spokes G H x) := by
    obtain ⟨hxH,hpx⟩ := mem_filter.mp hx
    have hxp : Bare G x p := ⟨hpx.1.symm, fun ⟨z,hzx,hzp⟩ => hpx.2 ⟨z,hzp,hzx⟩⟩
    have hxle : bareDegree G x ≤ 11 := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
    have hxne11 : bareDegree G x ≠ 11 := by
      intro hx11
      exact rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hpH hp11 hxH hx11 hpx
    have hxraw := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hxH
    by_cases hx10 : bareDegree G x = 10
    · have hxne6 := rank_eleven_small_hubs_no_ten_six_neighbor c hH hAlpha hpH hp11 (by omega)
        (fun y hy hy11 => by have := hAll2 y hy hy11; omega) hx hx10
      have hx6 := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hxH hx10
      omega
    · omega
  have hHi := sum_le_sum (s := S) hEachRaw
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at hHi
  have hLow := sum_le_sum (s := A \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hLowCard] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left,hEq] at hSplit
  have hCap : 2 * (∑ x ∈ A, bareDegree G x) + 9 * spokes G H p ≤ 205 := by omega
  have hqOut (q : Fin 67) (hq : q ∈ M.erase p) : q ∈ (univ \ A).erase p := by
    obtain ⟨hqp,hqM⟩ := mem_erase.mp hq
    have hqH := (mem_filter.mp hqM).1
    have hq11 := (mem_filter.mp hqM).2
    have hn := rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hpH hp11 hqH hq11
    have hqA : q ∉ A := fun h => hn (mem_filter.mp h).2
    exact mem_erase.mpr ⟨hqp,mem_sdiff.mpr ⟨mem_univ _,hqA⟩⟩
  have hEach (q : Fin 67) (hq : q ∈ M.erase p) :
      M.card + 6 - spokes G H p ≤ bareContacts G A q - 2 := by
    have hqM := mem_of_mem_erase hq
    have hqH := (mem_filter.mp hqM).1
    have hq11 := (mem_filter.mp hqM).2
    have hq4 := hAll1 q hqH hq11
    have hCommon := rank_eleven_grade_eleven_common_contacts_lower c hH hAlpha hpH hp11 hqH hq11
    have hsub : S ⊆ A := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    have hc := card_le_card (filter_subset_filter (Bare G q) hsub)
    change bareContacts G S q ≤ bareContacts G A q at hc
    change 9 + M.card ≤ bareContacts G S q + spokes G H p + spokes G H q at hCommon
    omega
  have hExM : (M.card - 1) * (M.card + 6 - spokes G H p) ≤
      ∑ q ∈ M.erase p, (bareContacts G A q - 2) := by
    have hh := sum_le_sum (s := M.erase p) (f := fun _ => M.card + 6 - spokes G H p) hEach
    rw [sum_const,smul_eq_mul,card_erase_of_mem hpM] at hh
    simpa [Nat.mul_comm] using hh
  have hsub : M.erase p ⊆ (univ \ A).erase p := hqOut
  have hExOthers := sum_le_sum_of_subset_of_nonneg (f := fun q => bareContacts G A q - 2)
    hsub (fun _ _ _ => Nat.zero_le _)
  have hpOut : p ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _,hpA⟩
  have hExSplit := sum_erase_add (s := univ \ A) (f := fun q => bareContacts G A q - 2) hpOut
  have hPC : bareContacts G A p = 11 := by
    have heq : A.filter (Bare G p) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
    change (A.filter (Bare G p)).card = 11
    rw [heq,hA11]
  have hLocal := ordinary_local_of_maximum_independent hAind (hA11.trans hAlpha.symm)
  have hEff : 74 ≤ effective G A := effective_floor_at_local_eleven c.fourFree c.no14 hAind hLocal hA11
  have hRaw := bareDegree_sum_eq_effective_add_excess hAind
  change (∑ x ∈ A, bareDegree G x) = effective G A +
    ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
  change M.card = 3 at hM3
  rw [hM3,hp1] at hExM
  rw [hp1] at hCap
  omega
#print axioms rank_eleven_three_small_hubs_impossible
end Erdos151.Order67
