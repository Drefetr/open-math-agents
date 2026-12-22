import Order67ThirteenHighElevenUniqueSmallHubMarkedTen
/-! Excluding marked tens excludes narrow marked nines. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_eleven_unique_small_hub_no_leaf_nine
    {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hv7 : spokes G H v = 7) (hvp : Bare G p v)
    (hK : G.IsIndepSet K) (hK9 : K.card = 9)
    (hWidth : (K ∩ H).card ≤ 2) (hRet : 6 ≤ bareContacts G (K \ H) v) : False := by
  have hLocal : OrdinaryLocal G K := by
    by_contra h
    obtain ⟨J,hJ,hs⟩ := exists_ordinary_enlargement_step hK h
    have hg := enlargement_chain_high_count (H := H)
      (EnlargementChain.step hs.size hs.lost (.refl J))
    have hd := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) v hs
    have hJ10 := hs.size.trans (by rw [hK9])
    exact rank_eleven_unique_small_hub_no_leaf_ten
      c hH hAlpha hpH hp11 hp2 hUnique hvH hv7 hvp hJ hJ10 (by omega) (by omega)
  have hFloor : 52 ≤ effective G K := effective_floor_at_local_nine c.fourFree c.no14 hK hLocal hK9
  have hvK := TwelveHighUpper.omitted_of_positive_low_contacts hK (by omega :
    0 < bareContacts G (K \ H) v)
  have hRaw := bareDegree_sum_eq_effective_add_excess hK
  change (∑ x ∈ K, bareDegree G x) = effective G K +
    ∑ x ∈ univ \ K, (bareContacts G K x - 2) at hRaw
  have hEx := single_le_sum (s := univ \ K) (f := fun x => bareContacts G K x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvK⟩)
  let T := K ∩ H
  have hHigh (x : Fin 67) (hx : x ∈ T) :
      bareDegree G x ≤ 10 + if x = p then 1 else 0 := by
    by_cases he : x = p
    · simp [he,hp11]
    · simpa [he] using hUnique x (mem_inter.mp hx).2 he
  have hSumHigh := sum_le_sum hHigh
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hSumHigh
  have hLow := sum_le_sum (s := K \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (show T ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCard : (K \ H).card + T.card = K.card := card_sdiff_add_card_inter K H
  change T.card ≤ 2 at hWidth
  have hLowSub := card_le_card (filter_subset_filter (Bare G v) (sdiff_subset : K \ H ⊆ K))
  change bareContacts G (K \ H) v ≤ bareContacts G K v at hLowSub
  by_cases hpK : p ∈ K
  · have hpT : p ∈ T := mem_inter.mpr ⟨hpK,hpH⟩
    have hBonus : (∑ x ∈ T, if x = p then 1 else 0) = 1 := by rw [sum_ite_eq']; simp [hpT]
    have hpContact : p ∈ K.filter (Bare G v) := mem_filter.mpr ⟨hpK,flipBare hvp⟩
    have hpNot : p ∉ (K \ H).filter (Bare G v) := by
      intro h
      exact (mem_sdiff.mp (mem_filter.mp h).1).2 hpH
    have hs : insert p ((K \ H).filter (Bare G v)) ⊆ K.filter (Bare G v) :=
      insert_subset hpContact (filter_subset_filter _ sdiff_subset)
    have hc := card_le_card hs
    rw [card_insert_of_notMem hpNot] at hc
    change bareContacts G (K \ H) v + 1 ≤ bareContacts G K v at hc
    omega
  · have hpT : p ∉ T := fun h => hpK (mem_inter.mp h).1
    have hBonus : (∑ x ∈ T, if x = p then 1 else 0) = 0 := by rw [sum_ite_eq']; simp [hpT]
    omega
#print axioms rank_eleven_unique_small_hub_no_leaf_nine
end Erdos151.Order67
