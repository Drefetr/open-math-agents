import Order67ThirteenHighElevenUniqueThreeSpokeHubResidual
import Order67ThirteenHighElevenZeroSixSpokeRetentionCost

/-! A leaf of the unique three-spoke hub forbids narrow eleven-sets retaining four low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_eleven_unique_three_spoke_hub_leaf_no_eleven
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hv8 : bareDegree G v = 8)
    (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card ≤ 6) (hLow : 4 ≤ bareContacts G (J \ H) v) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let T := J ∩ H
  let d := fun x => 7 - spokes G H x
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  obtain ⟨hGrade,hNoA,_,_,_,hCols⟩ :=
    rank_eleven_unique_three_spoke_hub_residual c hH hAlpha hpH hp11 hp3 hUnique
  have hW4 : W.card = 4 := by
    have hS8 : S.card = 8 := by
      obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
      rw [hr] at h
      change S.card + spokes G H p = bareDegree G p at h
      omega
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    change (H \ insert p S).card = 4
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS,hS8,hH]
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hEff := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  change 74 ≤ effective G J at hEff
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by rw [hEmpty]; simp
  have hBudget := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨hvH,hvJ⟩)
  simp [hEmpty,hJ11] at hBudget
  change effective G J + bareContacts G (J \ H) v + sevenDeficit G H J ≤ 81 at hBudget
  have hDef : (∑ x ∈ T, d x) ≤ 3 := by change sevenDeficit G H J ≤ 3; omega
  have hpJ : p ∉ J := by
    intro h
    have hP := single_le_sum (s := T) (f := d) (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨h,hpH⟩)
    change (7 - spokes G H p) ≤ _ at hP
    omega
  have hSp (x : Fin 67) (hx : x ∈ H) : spokes G H x ≤ 7 := by
    have hc := c.spokesCap x hx
    by_contra! hn
    have hp : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩
    omega
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 8 + d x := by
    intro x hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    have hb := hGrade x hxH (fun he => hpJ (he ▸ hxJ))
    by_cases he : bareDegree G x = 9
    · have hn := hNoA x hxH he
      have hs := hSp x hxH
      dsimp [d]
      omega
    · omega
  have hHi := sum_le_sum hEach
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hHi
  have hLo := sum_le_sum (s := J \ H) (f := bareDegree G) (g := fun _ => 5)
    (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLo
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : T ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hSum
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = _ at hPart
  change T.card ≤ 6 at hWidth
  have hCap : (∑ x ∈ J, bareDegree G x) ≤ 76 := by omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hVOut : v ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,hvJ⟩
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) hVOut
  have hLC : bareContacts G (J \ H) v ≤ bareContacts G J v :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hpv : p ≠ v := fun he => by rw [←he,hp11] at hv8; omega
  have hPair : ({p,v} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩) (singleton_subset_iff.mpr hVOut)
  have hBoth := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hpv),sum_singleton] at hBoth
  have hT6 : T.card = 6 := by omega
  have hPS : (T ∩ S).card ≤ bareContacts G J p := by
    apply card_le_card
    intro x hx
    obtain ⟨hxT,hxS⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨(mem_inter.mp hxT).1,(mem_filter.mp hxS).2⟩
  have hS2 : (T ∩ S).card ≤ 2 := by omega
  have hOut : T \ S ⊆ W := by
    intro x hx
    obtain ⟨hxT,hxS⟩ := mem_sdiff.mp hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxT
    exact mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim (fun e => hpJ (e ▸ hxJ)) hxS⟩
  have hSPart := card_sdiff_add_card_inter T S
  have hEq : T \ S = W := eq_of_subset_of_card_le hOut (by omega)
  have hWJ : W ⊆ J := fun x hx => (mem_inter.mp (mem_sdiff.mp (hEq.symm ▸ hx)).1).1
  have hWInd : G.IsIndepSet W := fun x hx y hy => hJ (hWJ hx) (hWJ hy)
  have hWGrade (x : Fin 67) (hx : x ∈ W) : bareDegree G x ≤ 8 := by
    have hxH := (mem_sdiff.mp hx).1
    have hxp : x ≠ p := fun he => (mem_sdiff.mp hx).2 (he ▸ mem_insert_self _ _)
    have hb := hGrade x hxH hxp
    by_contra! hn
    have hx9 : bareDegree G x = 9 := by omega
    have hSub : H.filter (Bare G x) ⊆ S.filter (Bare G x) := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨?_,hxy⟩
      by_contra hyS
      have hyp : y ≠ p := by
        intro he
        have hxp' : Bare G x p := he ▸ hxy
        have hpx : Bare G p x :=
          ⟨hxp'.1.symm,fun ⟨z,hzp,hzx⟩ => hxp'.2 ⟨z,hzx,hzp⟩⟩
        exact (mem_sdiff.mp hx).2 (mem_insert_of_mem (mem_filter.mpr ⟨hxH,hpx⟩))
      have hyW : y ∈ W := mem_sdiff.mpr ⟨hyH,fun h => (mem_insert.mp h).elim hyp hyS⟩
      exact hWInd hx hyW hxy.1.ne hxy.1
    have hC := card_le_card hSub
    have hCol : (S.filter (Bare G x)).card = 2 := hCols x hx
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) x
    rw [hr] at h
    change (H.filter (Bare G x)).card + spokes G H x = _ at h
    have := hSp x hxH
    have := hNoA x hxH hx9
    omega
  have hFinal : ∀ x ∈ T, bareDegree G x ≤ 8 + if x ∈ S then 1 else 0 := by
    intro x hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    by_cases he : x ∈ S
    · simpa [he] using hGrade x hxH (fun h => hpJ (h ▸ hxJ))
    · simpa [he] using hWGrade x (hOut (mem_sdiff.mpr ⟨hx,he⟩))
  have hUlt := sum_le_sum hFinal
  rw [sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,sum_const,smul_eq_mul,mul_one] at hUlt
  rw [Finset.filter_mem_eq_inter] at hUlt
  change _ ≤ T.card * 8 + (T ∩ S).card at hUlt
  omega

#print axioms rank_eleven_unique_three_spoke_hub_leaf_no_eleven

open Classical in
theorem rank_eleven_unique_three_spoke_hub_leaf_ten_local
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hv8 : bareDegree G v = 8)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hWidth : (J ∩ H).card ≤ 4) (hLow : 5 ≤ bareContacts G (J \ H) v) :
    OrdinaryLocal G J := by
  by_contra hNonlocal
  obtain ⟨K,hK,hStep⟩ := exists_ordinary_enlargement_step hJ hNonlocal
  have hChain : EnlargementChain J K 1 := .step hStep.size hStep.lost (.refl K)
  have hWidthK := enlargement_chain_high_count (H := H) hChain
  have hLowK := rank_eleven_six_spoke_retained_low_contacts (G := G) (H := H) (u := v) 1 hStep.lost
  have hK11 : K.card = 11 := hStep.size.trans (by rw [hJ10])
  exact rank_eleven_unique_three_spoke_hub_leaf_no_eleven
    c hH hAlpha hpH hp11 hp3 hUnique hvH hv8 hK hK11 (by omega) (by omega)

#print axioms rank_eleven_unique_three_spoke_hub_leaf_ten_local
end Erdos151.Order67
