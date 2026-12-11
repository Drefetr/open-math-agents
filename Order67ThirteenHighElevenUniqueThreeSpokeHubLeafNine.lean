import Order67ThirteenHighElevenUniqueThreeSpokeHubLeafEleven

/-! Excluding the near ten makes the leaf's near nine impossible. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_eleven_unique_three_spoke_hub_no_leaf_nine_of_no_ten
    {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hNoTen : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = 10 →
      (J ∩ H).card ≤ 4 → 5 ≤ bareContacts G (J \ H) v → False)
    (hK : G.IsIndepSet K) (hK9 : K.card = 9)
    (hWidth : (K ∩ H).card ≤ 2) (hRet : 6 ≤ bareContacts G (K \ H) v) : False := by
  have hLocal : OrdinaryLocal G K := by
    by_contra h
    obtain ⟨J, hJ, hs⟩ := exists_ordinary_enlargement_step hK h
    have hg := enlargement_chain_high_count (H := H)
      (EnlargementChain.step hs.size hs.lost (.refl J))
    have hd := low_contacts_drop_at_most_one (H := H) v hs
    have hJ10 := hs.size.trans (by rw [hK9])
    exact hNoTen J hJ hJ10 (by omega) (by omega)
  have hf : 52 ≤ effective G K := effective_floor_at_local_nine ctx.fourFree ctx.no14 hK hLocal hK9
  have hvK := TwelveHighUpper.omitted_of_positive_low_contacts hK (by omega :
    0 < bareContacts G (K \ H) v)
  have hPart := bareContacts_partition (G := G) (I := K) (H := H) v
  have hRaw := bareDegree_sum_eq_effective_add_excess hK
  change (∑ x ∈ K, bareDegree G x) = effective G K + _ at hRaw
  have hEx := single_le_sum (s := univ \ K) (f := fun x => bareContacts G K x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvK⟩)
  have hGrade := (rank_eleven_unique_three_spoke_hub_residual ctx hH hAlpha hpH hp11 hp3 hUnique).1
  let T := K ∩ H
  have hHigh (x : Fin 67) (hx : x ∈ T) :
      bareDegree G x ≤ 9 + if x = p then 2 else 0 := by
    by_cases he : x = p
    · simp [he, hp11]
    · simpa [he] using hGrade x (mem_inter.mp hx).2 he
  have hSumHigh := sum_le_sum hHigh
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSumHigh
  have hBonus : (∑ x ∈ T, if x = p then 2 else 0) ≤ 2 := by
    rw [sum_ite_eq']
    split <;> omega
  have hLow := sum_le_sum (s := K \ H) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (show T ⊆ K from inter_subset_left)
  change (∑ x ∈ K \ (K ∩ H), bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hCard : (K \ H).card + T.card = K.card := card_sdiff_add_card_inter K H
  change T.card ≤ 2 at hWidth
  omega

open Classical in
theorem rank_eleven_unique_three_spoke_hub_leaf_nine_retains
    {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {v : Fin 67}
    (hv7 : spokes G H v = 7) (hLost : (bareRow G v \ K).card ≤ 1) :
    6 ≤ bareContacts G (K \ H) v := by
  let C := (ElevenHighThirteen.lows H).filter (Bare G v)
  have hC7 : C.card = 7 := hv7
  have hSub : C \ K ⊆ bareRow G v \ K := by
    intro x hx
    obtain ⟨hxC, hxK⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxC).2⟩, hxK⟩
  have hCount := card_le_card hSub
  have hPart := card_sdiff_add_card_inter C K
  have hRet := card_le_card (show C ∩ K ⊆ (K \ H).filter (Bare G v) from by
    intro x hx
    obtain ⟨hxC, hxK⟩ := mem_inter.mp hx
    obtain ⟨hxL, hvx⟩ := mem_filter.mp hxC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxK, (mem_sdiff.mp hxL).2⟩, hvx⟩)
  change (C ∩ K).card ≤ bareContacts G (K \ H) v at hRet
  omega

#print axioms rank_eleven_unique_three_spoke_hub_no_leaf_nine_of_no_ten
#print axioms rank_eleven_unique_three_spoke_hub_leaf_nine_retains
end Erdos151.Order67
