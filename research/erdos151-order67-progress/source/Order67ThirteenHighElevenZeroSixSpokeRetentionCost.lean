import Order67ThirteenHighElevenZeroSixSpokeBudget

/-! Retained low spokes and centered excess share the maximum-eleven raw budget. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_six_spoke_maximum_eleven_retention_cost
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x))
    (hu : u ∈ H \ I) (hI : G.IsIndepSet I) (hI11 : I.card = 11) :
    4 * bareContacts G (I \ H) u + (bareContacts G I u - 2) ≤ 9 := by
  let S := I ∩ H
  let d := ∑ x ∈ S, (6 - spokes G H x)
  have hCap := (rank_eleven_six_spoke_local_eleven_budget (u := u) c hH hAlpha hSp hI hI11).2
    hu
  change S.card + d + bareContacts G (I \ H) u ≤ 7 at hCap
  have hHi := sum_le_sum (s := S) (fun x hx => hGrade x (mem_inter.mp hx).2)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hHi
  change (∑ x ∈ S, bareDegree G x) ≤ S.card * 9 + d at hHi
  have hRawCap := c.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,(mem_sdiff.mp hu).2⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hf : 74 ≤ effective G I :=
    effective_floor_at_local_eleven c.fourFree c.no14 hI
      (ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)) hI11
  change _ ≤ 5 * (I \ H).card + ∑ x ∈ S, bareDegree G x at hRawCap
  omega


#print axioms rank_eleven_six_spoke_maximum_eleven_retention_cost

open Classical in
theorem rank_eleven_six_spoke_retained_low_contacts
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {u : Fin 67}
    (m : ℕ) (hLost : (I \ J).card ≤ m) :
    bareContacts G (I \ H) u ≤ bareContacts G (J \ H) u + m := by
  let C := (I \ H).filter (Bare G u)
  have hCI : C ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hLoss := (card_le_card (sdiff_subset_sdiff_left J hCI)).trans hLost
  have hPart := card_inter_add_card_sdiff C J
  have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
    intro x hx
    obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxL,hxB⟩ := mem_filter.mp hxC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxL).2⟩,hxB⟩
  have hCard := card_le_card hSub
  change (C ∩ J).card ≤ bareContacts G (J \ H) u at hCard
  change C.card ≤ _
  omega

open Classical in
theorem rank_eleven_six_spoke_ten_local_of_four_retained_lows
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hDef : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x))
    (hu : u ∈ H) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hLow : 4 ≤ bareContacts G (I \ H) u) : OrdinaryLocal G I := by
  by_contra hn
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hI hn
  have hJ11 : J.card = 11 := by rw [hStep.size,hI10]
  have hKept := rank_eleven_six_spoke_retained_low_contacts (G := G) (H := H) (u := u) 1 hStep.lost
  have huJ : u ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have h := rank_eleven_six_spoke_maximum_eleven_retention_cost c hH hAlpha hSp hDef
    (mem_sdiff.mpr ⟨hu,huJ⟩) hJ hJ11
  omega

#print axioms rank_eleven_six_spoke_ten_local_of_four_retained_lows
end Erdos151.Order67
