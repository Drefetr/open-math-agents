import Order67ThirteenHighElevenZeroSixSpokeRetentionCost

/-! A type-(9,6) high forces at least five grade-nine highs at rank eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit)

open Classical in
theorem rank_eleven_six_spoke_nine_six_step_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hStep : OrdinaryEnlargementStep G (bareRow G u) J) :
    OrdinaryLocal G J ∧
      (J ∩ H).card = 5 ∧ bareRow G u ∩ H ⊆ J ∧
      5 ≤ bareContacts G (J \ H) u ∧
      4 ≤ ((J ∩ H).filter (fun x => bareDegree G x = 9)).card ∧
      (∑ x ∈ J ∩ H, (6 - spokes G H x)) ≤ 3 := by
  let A := bareRow G u
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hAHi : (A ∩ H).card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hALo : (A \ H).card = 6 := by
    have := card_sdiff_add_card_inter A H
    omega
  have hLo : bareContacts G (A \ H) u = 6 := by
    change ((A \ H).filter (Bare G u)).card = 6
    rw [(filter_eq_self (s := A \ H)).mpr (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2),hALo]
  have hKeep (J : Finset (Fin 67)) (m : ℕ) (hLoss : (A \ J).card ≤ m) :
      9 ≤ bareContacts G J u + m := by
    have hPart := card_inter_add_card_sdiff A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have h := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J u at h
    omega
  have hRaw (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (huJ : u ∉ J) :
      effective G J + (bareContacts G J u - 2) ≤ 5 * J.card + 4 * (J ∩ H).card := by
    have hHi := sum_le_sum (s := J ∩ H) (g := fun _ => 9) (fun x hx => hGrade x (mem_inter.mp hx).2)
    rw [sum_const,smul_eq_mul] at hHi
    have hB := c.raw_partition_bound J
    have hPart := card_sdiff_add_card_inter J H
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
    have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
    omega
  change OrdinaryEnlargementStep G A J at hStep
  have hJ10 : J.card = 10 := by rw [hStep.size,hA9]
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hLoJ := rank_eleven_six_spoke_retained_low_contacts (G := G) (H := H) (u := u) 1 hStep.lost
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hLoc := rank_eleven_six_spoke_ten_local_of_four_retained_lows c hH hAlpha hSp
    (fun x hx => (hGrade x hx).trans (Nat.le_add_right _ _)) hu hJ hJ10 (by omega)
  have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  have hr := hRaw J hJ huJ
  have hk := hKeep J 1 hStep.lost
  have hWidth5 : (J ∩ H).card = 5 := by omega
  have hRetHi : A ∩ H ⊆ J := by
    intro x hx
    by_contra hn
    have hSub : (J ∩ H) ∩ A ⊆ (A ∩ H).erase x := by
      intro y hy
      obtain ⟨hyJ,hyH⟩ := mem_inter.mp (mem_inter.mp hy).1
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hyJ),mem_inter.mpr ⟨(mem_inter.mp hy).2,hyH⟩⟩
    have hPart := card_sdiff_add_card_inter (J ∩ H) A
    have hB := card_le_card hSub
    rw [card_erase_of_mem hx,hAHi] at hB
    have hAdded := (card_le_card (sdiff_subset_sdiff_left A (inter_subset_left : J ∩ H ⊆ J))).trans
      (enlargement_chain_bounds hChain).2.2
    omega
  have hD := rank_eleven_six_spoke_deficit (I := J) hSp
  have hMark := c.marked_budget hJ (mem_sdiff.mpr ⟨hu,huJ⟩)
  let P := (J ∩ H).filter (fun x => bareDegree G x = 9)
  have hProfile (x : Fin 67) (hx : x ∈ J ∩ H) : bareDegree G x ≤ 8 + (if x ∈ P then 1 else 0) := by
    have h := hGrade x (mem_inter.mp hx).2
    by_cases hb : bareDegree G x = 9
    · simp [P,hx,hb]
    simp [P,hb]
    omega
  have hSum := sum_le_sum hProfile
  have he : (J ∩ H).filter (fun x => x ∈ P) = P := by ext x; simp [P]
  rw [sum_add_distrib,←sum_filter,he,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hSum
  have hB := c.raw_partition_bound J
  have hPart := card_sdiff_add_card_inter J H
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hP4 : 4 ≤ P.card := by omega
  exact ⟨hLoc,hWidth5,hRetHi,by omega,hP4,by omega⟩

open Classical in
theorem rank_eleven_six_spoke_nine_six_ten_successor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      OrdinaryEnlargementStep G (bareRow G u) J ∧
      (J ∩ H).card = 5 ∧ bareRow G u ∩ H ⊆ J ∧
      5 ≤ bareContacts G (J \ H) u ∧
      4 ≤ ((J ∩ H).filter (fun x => bareDegree G x = 9)).card ∧
      (∑ x ∈ J ∩ H, (6 - spokes G H x)) ≤ 3 := by
  let A := bareRow G u
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hAHi : (A ∩ H).card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hALo : (A \ H).card = 6 := by
    have := card_sdiff_add_card_inter A H
    omega
  have hLo : bareContacts G (A \ H) u = 6 := by
    change ((A \ H).filter (Bare G u)).card = 6
    rw [(filter_eq_self (s := A \ H)).mpr (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2),hALo]
  have hKeep (J : Finset (Fin 67)) (m : ℕ) (hLoss : (A \ J).card ≤ m) :
      9 ≤ bareContacts G J u + m := by
    have hPart := card_inter_add_card_sdiff A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have h := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J u at h
    omega
  have hRaw (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (huJ : u ∉ J) :
      effective G J + (bareContacts G J u - 2) ≤ 5 * J.card + 4 * (J ∩ H).card := by
    have hHi := sum_le_sum (s := J ∩ H) (g := fun _ => 9) (fun x hx => hGrade x (mem_inter.mp hx).2)
    rw [sum_const,smul_eq_mul] at hHi
    have hB := c.raw_partition_bound J
    have hPart := card_sdiff_add_card_inter J H
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
    have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
    omega
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hNot : ¬OrdinaryLocal G A := by
    intro hLoc
    have hf : 52 ≤ effective G A := effective_floor_at_local_nine c.fourFree c.no14 hA hLoc hA9
    have hr := hRaw A hA huA
    have hk := hKeep A 0 (by simp)
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hA hNot
  obtain ⟨hLoc,hWidth5,hRetHi,hLow,hP4,hDef⟩ := rank_eleven_six_spoke_nine_six_step_profile
    c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep
  exact ⟨J,hJ,hLoc,hStep,hWidth5,hRetHi,hLow,hP4,hDef⟩

#print axioms rank_eleven_six_spoke_nine_six_step_profile
#print axioms rank_eleven_six_spoke_nine_six_ten_successor

open Classical in
theorem rank_eleven_six_spoke_nine_six_has_another
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6) :
    ∃ v ∈ H, v ≠ u ∧ bareDegree G v = 9 ∧ spokes G H v = 6 := by
  by_contra! hn
  obtain ⟨J,hJ,_,_,_,_,hLow,hP4,hD⟩ := rank_eleven_six_spoke_nine_six_ten_successor
    c hH hAlpha hSp hGrade hu hu9 hu6
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  let P := (J ∩ H).filter (fun x => bareDegree G x = 9)
  have hPH : P ⊆ J ∩ H := filter_subset _ _
  have hSum := sum_le_sum (s := P) (f := fun _ => 1) (g := fun x => 6 - spokes G H x)
    (by
      intro x hx
      obtain ⟨hxJH,hx9⟩ := mem_filter.mp hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxJH
      have hne : x ≠ u := fun h => huJ (h ▸ hxJ)
      have hxSp := hSp x hxH
      have h := (hn x hxH hne) hx9
      omega)
  rw [sum_const,smul_eq_mul,mul_one] at hSum
  have hSum' := sum_le_sum_of_subset_of_nonneg hPH (f := fun x => 6 - spokes G H x)
    (fun _ _ _ => Nat.zero_le _)
  change 4 ≤ P.card at hP4
  omega

#print axioms rank_eleven_six_spoke_nine_six_has_another

open Classical in
theorem rank_eleven_six_spoke_nine_six_step_high_sum
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J) :
    44 ≤ ∑ x ∈ J ∩ H, bareDegree G x := by
  obtain ⟨hLoc,h5,_,hLow,_,_⟩ := rank_eleven_six_spoke_nine_six_step_profile
    c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep
  let A := bareRow G u
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hJ10 : J.card = 10 := by rw [hStep.size,hA9]
  have hLeft := card_inter_add_card_sdiff A J
  have hLoss := hStep.lost
  change (A \ J).card ≤ 1 at hLoss
  have hR : A ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hRet := card_le_card hR
  change (A ∩ J).card ≤ bareContacts G J u at hRet
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hb := c.raw_partition_bound J
  have hPart := card_sdiff_add_card_inter J H
  omega

#print axioms rank_eleven_six_spoke_nine_six_step_high_sum
end Erdos151.Order67
