import Order67ThirteenHighElevenMultipleHubThreeRange
/-! Multiple grade-eleven hubs consume the centre-row excess budget. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_three_hub_spoke_three_all_three
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM3 : (H.filter (fun x => bareDegree G x = 11)).card = 3)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3) :
    ∀ q ∈ H, bareDegree G q = 11 → spokes G H q = 3 := by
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
  have hHi := sum_le_sum (s := S) (fun x hx =>
    rank_eleven_pointwise_raw_deficit_cap c hH hAlpha (mem_filter.mp hx).1)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hHi
  have hLow := sum_le_sum (s := A \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hLowCard] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left,hEq] at hSplit
  have hCap : (∑ x ∈ A, bareDegree G x) + 5 * spokes G H p ≤ 106 := by omega
  have hqOut (q : Fin 67) (hq : q ∈ M.erase p) : q ∈ (univ \ A).erase p := by
    obtain ⟨hqp,hqM⟩ := mem_erase.mp hq
    have hqH := (mem_filter.mp hqM).1
    have hq11 := (mem_filter.mp hqM).2
    have hn := rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hpH hp11 hqH hq11
    have hqA : q ∉ A := fun h => hn (mem_filter.mp h).2
    exact mem_erase.mpr ⟨hqp,mem_sdiff.mpr ⟨mem_univ _,hqA⟩⟩
  have hEach (q : Fin 67) (hq : q ∈ M.erase p) :
      M.card + 4 - spokes G H p ≤ bareContacts G A q - 2 := by
    have hqM := mem_of_mem_erase hq
    have hqH := (mem_filter.mp hqM).1
    have hq11 := (mem_filter.mp hqM).2
    have hq4 := (rank_eleven_three_grade_eleven_spokes_range c hH hAlpha hM3 hqH hq11).2
    have hCommon := rank_eleven_grade_eleven_common_contacts_lower c hH hAlpha hpH hp11 hqH hq11
    have hsub : S ⊆ A := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    have hc := card_le_card (filter_subset_filter (Bare G q) hsub)
    change bareContacts G S q ≤ bareContacts G A q at hc
    change 9 + M.card ≤ bareContacts G S q + spokes G H p + spokes G H q at hCommon
    omega
  have hExM : (M.card - 1) * (M.card + 4 - spokes G H p) ≤
      ∑ q ∈ M.erase p, (bareContacts G A q - 2) := by
    have hh := sum_le_sum (s := M.erase p) (f := fun _ => M.card + 4 - spokes G H p) hEach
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
  rw [hM3,hp3] at hExM
  rw [hp3] at hCap
  have hExUB : (∑ q ∈ M.erase p, (bareContacts G A q - 2)) ≤ 8 := by omega
  intro q hqH hq11
  by_cases hqp : q = p
  · subst q
    exact hp3
  have hqM : q ∈ M.erase p := mem_erase.mpr ⟨hqp,mem_filter.mpr ⟨hqH,hq11⟩⟩
  have hEach4 (x : Fin 67) (hx : x ∈ M.erase p) : 4 ≤ bareContacts G A x - 2 := by
    have hx' := hEach x hx
    rw [hM3,hp3] at hx'
    omega
  have hRestCard : ((M.erase p).erase q).card = 1 := by
    rw [card_erase_of_mem hqM,card_erase_of_mem hpM,hM3]
  have hRest : 4 ≤ ∑ x ∈ (M.erase p).erase q, (bareContacts G A x - 2) := by
    have hh := sum_le_sum (s := (M.erase p).erase q) (f := fun _ => 4)
      (fun x hx => hEach4 x (mem_of_mem_erase hx))
    simpa [hRestCard] using hh
  have hSplitQ := sum_erase_add (s := M.erase p) (f := fun x => bareContacts G A x - 2) hqM
  have hqex : bareContacts G A q - 2 ≤ 4 := by omega
  have hCommon := rank_eleven_grade_eleven_common_contacts_lower c hH hAlpha hpH hp11 hqH hq11
  have hSub : S ⊆ A := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  have hContact := card_le_card (filter_subset_filter (Bare G q) hSub)
  change bareContacts G S q ≤ bareContacts G A q at hContact
  change 9 + M.card ≤ bareContacts G S q + spokes G H p + spokes G H q at hCommon
  have hqRange := rank_eleven_three_grade_eleven_spokes_range c hH hAlpha (by exact hM3) hqH hq11
  rw [hM3,hp3] at hCommon
  omega
#print axioms rank_eleven_three_hub_spoke_three_all_three
end Erdos151.Order67
