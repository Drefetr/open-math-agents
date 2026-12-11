import Order67ThirteenHighElevenUniqueSmallHubMarkedHubSelected
/-! One selected exterior high cannot occur in a marked eleven-set. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open Classical in
theorem rank_eleven_unique_small_hub_no_leaf_eleven_one_exterior
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ11 : J.card = 11) (hWidth : (J ∩ H).card ≤ 6)
    (hLow : 4 ≤ bareContacts G (J \ H) v) (hpJ : p ∉ J)
    (hOne : (J ∩ (H \ insert p (H.filter (Bare G p)))).card = 1) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let T := J ∩ H
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by rw [hEmpty]; simp
  have hvJ : v ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts
    (G := G) (H := H) hJ (by omega)
  have hEff : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  have hMarked := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨hvH,hvJ⟩)
  simp [hEmpty,hJ11] at hMarked
  change effective G J + bareContacts G (J \ H) v + sevenDeficit G H J ≤ 81 at hMarked
  have hDef : sevenDeficit G H J ≤ 3 := by omega
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 8 + (if x ∈ W then 1 else 0) + (7 - spokes G H x) := by
    intro x hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
    by_cases hxW : x ∈ W
    · rw [if_pos hxW]
      exact rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hxH
    · rw [if_neg hxW]
      have hxS : x ∈ S := by
        by_contra hn
        exact hxW (mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hn⟩)
      have hUnique9 := hUnique x hxH hxp
      have hn10 := rank_eleven_unique_small_hub_no_old_ten c hH hAlpha hpH hp11 hp2 hUnique hxS
      by_cases hb : bareDegree G x = 9
      · have hn7 : spokes G H x ≠ 7 := fun he =>
          rank_eleven_unique_small_hub_no_old_A c hH hAlpha hpH hp11 hp2 hUnique hxS hb he
        have hc := c.spokesCap x hxH
        have hn8 : spokes G H x ≠ 8 := by
          intro he
          have hp : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,he⟩⟩
          omega
        omega
      · omega
  have hTfilter : T.filter (fun x => x ∈ W) = J ∩ W := by
    ext x
    simp only [T,W,S,mem_filter,mem_inter,mem_sdiff]
    tauto
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,hTfilter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hHigh
  change (∑ x ∈ T, bareDegree G x) ≤ T.card * 8 + (J ∩ W).card + sevenDeficit G H J at hHigh
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hPart
  rw [hJ11] at hPart
  have hSplit := sum_sdiff (f := bareDegree G) (show T ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  change (J ∩ W).card = 1 at hOne
  have hCap : (∑ x ∈ J, bareDegree G x) ≤ 55 + 3 * T.card + 4 := by omega
  have hTold : T \ W ⊆ S := by
    intro x hx
    obtain ⟨hxT,hxW⟩ := mem_sdiff.mp hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxT
    by_contra hn
    have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
    exact hxW (mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hn⟩)
  have hTpart := card_sdiff_add_card_inter T W
  have hInter : T ∩ W = J ∩ W := by ext x; simp [T,W,S, and_assoc, and_left_comm, and_comm]
  rw [hInter,hOne] at hTpart
  have hP : T.card - 1 ≤ bareContacts G J p := by
    have hsub : T \ W ⊆ J.filter (Bare G p) := by
      intro x hx
      have hxS := hTold hx
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1,(mem_filter.mp hxS).2⟩
    have hh := card_le_card hsub
    change (T \ W).card ≤ bareContacts G J p at hh
    omega
  have hV : 4 ≤ bareContacts G J v := by
    have hh := card_le_card (filter_subset_filter (Bare G v) (sdiff_subset : J \ H ⊆ J))
    change bareContacts G (J \ H) v ≤ bareContacts G J v at hh
    omega
  have hpv : p ≠ v := hvp.1.ne
  have hPair : ({p,v} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩))
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hpv),sum_singleton] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  change T.card ≤ 6 at hWidth
  omega
#print axioms rank_eleven_unique_small_hub_no_leaf_eleven_one_exterior
end Erdos151.Order67
