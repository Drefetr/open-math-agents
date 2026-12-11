import Order67ThirteenHighTwelveEightTenZeroDeficit

/-! A deficit-one terminal retaining an exterior neighbor chooses five family highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow spokeDeficit)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eight_ten_regular_terminal_with_exterior
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hvH : v ∈ H) (hy : y ∈ H \ eightTenHighs G H) (hyJ : y ∈ J)
    (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hJ6 : (J ∩ H).card = 6)
    (hRet : 6 ≤ bareContacts G (J \ H) v) (hTot : 8 ≤ bareContacts G J v)
    (hD : spokeDeficit G H J = 1) :
    (J ∩ eightTenHighs G H).card = 5 ∧ J ∩ H = insert y (J ∩ eightTenHighs G H) ∧
      bareDegree G y = 10 ∧ spokes G H y = 7 ∧ ∀ w ≠ v, bareContacts G J w ≤ 2 := by
  let P := eightTenHighs G H
  let S := J ∩ H
  let T := J ∩ P
  have hPH : P ⊆ H := filter_subset _ _
  obtain ⟨hyH,hyP⟩ := mem_sdiff.mp hy
  have hNoQ : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 7 :=
    fun x hx hb hc => rank_twelve_seven_eleven_impossible ctx hH hAlpha hx hb hc
  obtain ⟨_,hCount,_⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hvH hJ hJ12 hJ6 hRet hTot
  change 6 ≤ T.card + spokeDeficit G H J at hCount
  have hSub : insert y T ⊆ S := insert_subset (mem_inter.mpr ⟨hyJ,hyH⟩) (fun _ h =>
    mem_inter.mpr ⟨(mem_inter.mp h).1,hPH (mem_inter.mp h).2⟩)
  have hyNot : y ∉ T := fun h => hyP (mem_inter.mp h).2
  have h := card_le_card hSub
  rw [card_insert_of_notMem hyNot,show S.card = 6 from hJ6] at h
  have hFive : T.card = 5 := by omega
  have hEq : S = insert y T := (eq_of_subset_of_card_le hSub (by rw [card_insert_of_notMem hyNot,hFive]; exact hJ6.le)).symm
  have hCD : 8 - spokes G H y = 1 := by
    change (∑ x ∈ S, (8 - spokes G H x)) = 1 at hD
    rw [hEq,sum_insert hyNot,sum_eq_zero (fun x hx => by simp [(mem_filter.mp (mem_inter.mp hx).2).2.1]),add_zero] at hD
    exact hD
  have hy7 : spokes G H y = 7 := by omega
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  have hvJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hSum : (∑ x ∈ S, bareDegree G x) = bareDegree G y + 50 := by
    rw [hEq,sum_insert hyNot,
      show (∑ x ∈ T, bareDegree G x) = ∑ _x ∈ T, (10 : ℕ) from
        sum_congr rfl (fun x hx => (mem_filter.mp (mem_inter.mp hx).2).2.2),sum_const,smul_eq_mul,hFive]
  have hRawCap := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hRawCap
  have hCut := (card_sdiff_add_card_inter J H).trans hJ12
  rw [hSum] at hRawCap
  have hy18 := ctx.grade_add_spokes_le_eighteen (hAlpha ▸ (by decide : 12 ≤ 13)) hyH
  have hyNe : bareDegree G y ≠ 11 := fun h => hNoQ y hyH h hy7
  have hy10 : bareDegree G y = 10 := by omega
  exact ⟨hFive,hEq,hy10,hy7,rank_twelve_raw_ninety_center_saturates hJ hFloor (by omega) hTot⟩

open Classical in
theorem rank_twelve_eight_ten_regular_terminal
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hvH : v ∈ H) (hy : y ∈ H \ eightTenHighs G H) (hvy : Bare G v y)
    (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hJ6 : (J ∩ H).card = 6)
    (hKeep : bareRow G v ∩ H ⊆ J) (hRet : 6 ≤ bareContacts G (J \ H) v) (hTot : 8 ≤ bareContacts G J v)
    (hD : spokeDeficit G H J = 1) :
    (J ∩ eightTenHighs G H).card = 5 ∧ J ∩ H = insert y (J ∩ eightTenHighs G H) ∧
      bareDegree G y = 10 ∧ spokes G H y = 7 ∧ ∀ w ≠ v, bareContacts G J w ≤ 2 := by
  have hyJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvy⟩,(mem_sdiff.mp hy).1⟩)
  exact rank_twelve_eight_ten_regular_terminal_with_exterior ctx hH hAlpha hvH hy hyJ hJ hJ12 hJ6 hRet hTot hD

#print axioms rank_twelve_eight_ten_regular_terminal
end Erdos151.Order67
