import Order67ThirteenHighElevenUniqueThreeSpokeHubLeafEleven
import Order67ThirteenHighTwelveNoEightCrossingCounts
/-! Selected-hub terminal bounds for the unique three-spoke rank-eleven case. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare neighbor_mem_of_full_contacts)

open Classical in
theorem rank_eleven_unique_three_spoke_hub_exterior_contacts_four_nines
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) :
    let S := H.filter (Bare G p)
    let W := H \ insert p S
    let F := S.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
    F.card = 4 ∧ ∀ x ∈ W, bareContacts G F x = 2 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let F := S.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  obtain ⟨_,_,hTypes,_,hF,hCols⟩ :=
    rank_eleven_unique_three_spoke_hub_residual c hH hAlpha hpH hp11 hp3 hUnique
  have hF' : F.card = 4 := hF
  refine ⟨hF', ?_⟩
  intro x hxW
  have hxH : x ∈ H := (mem_sdiff.mp hxW).1
  have hxP : x ≠ p := fun he => (mem_sdiff.mp hxW).2 (he ▸ mem_insert_self _ _)
  have hSet : F.filter (Bare G x) = S.filter (Bare G x) := by
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hyF, hxy⟩
      exact ⟨(mem_filter.mp hyF).1, hxy⟩
    · rintro ⟨hyS, hxy⟩
      have hyH : y ∈ H := (mem_filter.mp hyS).1
      rcases hTypes y hyS with hLeaf | hNine
      · obtain ⟨hd, hr⟩ := bare_row_cut (G := G) (H := H) y
        rw [hr] at hd
        change bareContacts G H y + spokes G H y = bareDegree G y at hd
        rw [hLeaf.1, hLeaf.2] at hd
        have hone : bareContacts G H y = 1 := by omega
        have hyp : Bare G y p := flipBare (mem_filter.mp hyS).2
        have hOne : bareContacts G ({p} : Finset (Fin 67)) y = 1 := by
          change (Finset.filter (Bare G y) {p}).card = 1
          have hlo : 0 < (Finset.filter (Bare G y) {p}).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_singleton_self _, hyp⟩⟩
          have hhi := card_le_card (filter_subset (Bare G y) ({p} : Finset (Fin 67)))
          simp only [card_singleton] at hhi
          omega
        have hxPin := neighbor_mem_of_full_contacts
          (show ({p} : Finset (Fin 67)) ⊆ H from singleton_subset_iff.mpr hpH)
          (by omega : bareContacts G H y ≤ bareContacts G {p} y)
          hxH (flipBare hxy)
        have : x = p := by simpa using hxPin
        exact (hxP this).elim
      · exact ⟨mem_filter.mpr ⟨hyS,hNine⟩, hxy⟩
  have hc := hCols x hxW
  change (S.filter (Bare G x)).card = 2 at hc
  change (F.filter (Bare G x)).card = 2
  rw [hSet]; exact hc

open Classical in
theorem rank_eleven_unique_three_spoke_hub_no_leaf_ten_p_selected
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hv8 : bareDegree G v = 8) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hWidth : (J ∩ H).card ≤ 4) (hLow : 5 ≤ bareContacts G (J \ H) v)
    (hpJ : p ∈ J) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let F := S.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  let T := J ∩ H
  let U := T.erase p
  have hProfile := rank_eleven_unique_three_spoke_hub_residual c hH hAlpha hpH hp11 hp3 hUnique
  obtain ⟨hF4,hWContact⟩ :=
    rank_eleven_unique_three_spoke_hub_exterior_contacts_four_nines c hH hAlpha hpH hp11 hp3 hUnique
  have hLoc := rank_eleven_unique_three_spoke_hub_leaf_ten_local c hH hAlpha hpH hp11 hp3
    hUnique hvH hv8 hJ hJ10 hWidth hLow
  have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hvJ : v ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts
    (G := G) (H := H) hJ (by omega)
  have hpT : p ∈ T := mem_inter.mpr ⟨hpJ,hpH⟩
  have hLowSet : (J \ H).filter (Bare G v) ⊆ J.filter (Bare G v) :=
    filter_subset_filter _ sdiff_subset
  have hpContact : p ∈ J.filter (Bare G v) := mem_filter.mpr ⟨hpJ, flipBare hvp⟩
  have hpNotLow : p ∉ (J \ H).filter (Bare G v) := by
    intro h
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 hpH
  have hInsert : insert p ((J \ H).filter (Bare G v)) ⊆ J.filter (Bare G v) :=
    insert_subset hpContact hLowSet
  have hRet := card_le_card hInsert
  rw [card_insert_of_notMem hpNotLow] at hRet
  change bareContacts G (J \ H) v + 1 ≤ bareContacts G J v at hRet
  have hVEx : 4 ≤ bareContacts G J v - 2 := by omega
  have hvOut : v ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,hvJ⟩
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) hvOut
  have hTEach : ∀ x ∈ U, bareDegree G x ≤ 9 := by
    intro x hx
    have hxT := mem_of_mem_erase hx
    exact hProfile.1 x (mem_inter.mp hxT).2 (ne_of_mem_erase hx)
  have hUSum : (∑ x ∈ U, bareDegree G x) ≤ 9 * U.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := U) hTEach
  have hTSplit := sum_erase_add (s := T) (f := bareDegree G) hpT
  change (∑ x ∈ U, bareDegree G x) + bareDegree G p = (∑ x ∈ T, bareDegree G x) at hTSplit
  have hUEq : U.card + 1 = T.card := by dsimp [U]; rw [card_erase_of_mem hpT]; have := card_pos.mpr ⟨p,hpT⟩; omega
  have hHighCap : (∑ x ∈ T, bareDegree G x) ≤ 9 * T.card + 2 := by rw [hp11] at hTSplit; omega
  have hLCardCap : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hSplit := sum_sdiff (f := bareDegree G) (show T ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCard := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hCard
  rw [hJ10] at hCard
  have hCap : (∑ x ∈ J, bareDegree G x) ≤ 52 + 4 * T.card := by omega
  have hT4 : T.card = 4 := by change T.card ≤ 4 at hWidth; omega
  have hU3 : U.card = 3 := by omega
  have hU_W : U ⊆ W := by
    intro x hx
    have hxT := mem_of_mem_erase hx
    have hxJ := (mem_inter.mp hxT).1
    have hxH := (mem_inter.mp hxT).2
    have hxp := ne_of_mem_erase hx
    have hxS : x ∉ S := by
      intro hxS
      have hpx := (mem_filter.mp hxS).2
      exact hJ hpJ hxJ hpx.1.ne hpx.1
    exact mem_sdiff.mpr ⟨hxH, fun h => (mem_insert.mp h).elim hxp hxS⟩
  have hFJ : F ⊆ univ \ J := by
    intro x hx
    have hxS := (mem_filter.mp hx).1
    have hpx := (mem_filter.mp hxS).2
    exact mem_sdiff.mpr ⟨mem_univ _,fun hxJ => hJ hpJ hxJ hpx.1.ne hpx.1⟩
  have hvF : v ∉ F := by intro h; have h9 := (mem_filter.mp h).2.1; omega
  have hFout : F ⊆ (univ \ J).erase v := by
    intro x hx
    exact mem_erase.mpr ⟨fun he => hvF (he ▸ hx),hFJ hx⟩
  have hpF : bareContacts G F p = 4 := by
    have heq : F.filter (Bare G p) = F := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp (mem_filter.mp hx).1).2
    change (F.filter (Bare G p)).card = 4
    rw [heq]; exact hF4
  have hUContact : (∑ x ∈ U, bareContacts G F x) = 6 := by
    calc
      _ = ∑ _x ∈ U, (2 : ℕ) := sum_congr rfl (fun x hx => hWContact x (hU_W hx))
      _ = 6 := by simp [hU3]
  have hTC : (∑ x ∈ T, bareContacts G F x) = 10 := by
    have h := sum_erase_add (s := T) (f := fun x => bareContacts G F x) hpT
    change (∑ x ∈ U, bareContacts G F x) + bareContacts G F p = _ at h
    omega
  have hCross : (∑ x ∈ F, bareContacts G T x) = 10 := by
    rw [sum_bareContacts_comm]
    exact hTC
  have hPoint (x : Fin 67) : bareContacts G T x ≤ bareContacts G J x :=
    card_le_card (filter_subset_filter _ inter_subset_left)
  have hContactSum : 10 ≤ ∑ x ∈ F, bareContacts G J x := by
    have h := sum_le_sum (s := F) (fun x _ => hPoint x)
    omega
  have hExF : 2 ≤ ∑ x ∈ F, (bareContacts G J x - 2) := by
    have hTerm : ∀ x ∈ F, bareContacts G J x ≤ (bareContacts G J x - 2) + 2 := by
      intro x hx; omega
    have hh := sum_le_sum (s := F) hTerm
    rw [sum_add_distrib, sum_const, smul_eq_mul, hF4] at hh
    omega
  have hExFOther := sum_le_sum_of_subset_of_nonneg (s := F) (t := (univ \ J).erase v)
    (f := fun x => bareContacts G J x - 2) hFout (fun _ _ _ => Nat.zero_le _)
  have hExSplit := sum_erase_add (s := univ \ J) (f := fun x => bareContacts G J x - 2) hvOut
  omega
#print axioms rank_eleven_unique_three_spoke_hub_no_leaf_ten_p_selected
#print axioms rank_eleven_unique_three_spoke_hub_exterior_contacts_four_nines
end Erdos151.Order67
