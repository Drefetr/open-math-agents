import Order67PEmptyFiveTenSevenTerminal

/-! Without mixed bare edges a five-hub branch cannot have a (10,7) center. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_five_no_mixed_raw_cap
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    (hJ : G.IsIndepSet J)
    (hn : J.card = 12) (ht : (J ∩ H).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    (J ∩ U).card = 4 → (∑ x ∈ J, bareDegree G x) ≤ 88 := by
  intro U hk
  let K := J ∩ U
  let S := J ∩ H
  have hK4 : K.card = 4 := hk
  have hU5 : U.card = 5 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  have hKS : K ⊆ S := fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,hUH (mem_inter.mp hx).2⟩
  have hPart := card_sdiff_add_card_inter U J
  rw [inter_comm U J,hU5,hk] at hPart
  obtain ⟨u,hOut⟩ := card_eq_one.mp (show (U \ J).card = 1 by omega)
  have huOut : u ∈ U \ J := hOut.symm ▸ mem_singleton_self u
  obtain ⟨huU,huJ⟩ := mem_sdiff.mp huOut
  have hRow (x : Fin 67) (hx : x ∈ K) : bareDegree G x ≤ 8 + bareContacts G ({u} : Finset _) x := by
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    have hxH := hUH hxU
    have hx8 := (mem_filter.mp hxU).2
    have hSub : H.filter (Bare G x) ⊆ ({u} : Finset _).filter (Bare G x) := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      have hyU : y ∈ U := by
        by_contra hyU
        exact hNoMixed x hxH hx8 y hyH (fun he => hyU (mem_filter.mpr ⟨hyH,he⟩)) hxy
      have hyJ : y ∉ J := fun hyJ => hJ hxJ hyJ hxy.1.ne hxy.1
      exact mem_filter.mpr ⟨hOut ▸ mem_sdiff.mpr ⟨hyU,hyJ⟩,hxy⟩
    have hLe := card_le_card hSub
    change bareContacts G H x ≤ bareContacts G ({u} : Finset _) x at hLe
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    omega
  have hSum := sum_le_sum hRow
  rw [sum_add_distrib,sum_const,smul_eq_mul,hK4,sum_bareContacts_comm K {u},sum_singleton] at hSum
  have hSC : (S \ K).card = 3 := by
    rw [card_sdiff_of_subset hKS,show S.card = 7 from ht,hK4]
  have hXSum := sum_le_sum (s := S \ K) (fun x hx =>
    noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (mem_inter.mp (mem_sdiff.mp hx).1).2)
  rw [sum_const,smul_eq_mul,hSC] at hXSum
  have hL5 : (J \ H).card = 5 := by have h := card_sdiff_add_card_inter J H; omega
  have hLowSum := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hL5] at hLowSum
  have hSplit := sum_sdiff (f := bareDegree G) hKS
  have hRaw := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRaw
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ J, bareDegree G x at hRaw
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have hu9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP huH hu8
  have hKHu : bareContacts G K u ≤ bareContacts G H u :=
    card_le_card (filter_subset_filter _ (hKS.trans inter_subset_right))
  obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) u
  omega

#print axioms noP_five_no_mixed_raw_cap

open Classical in
theorem noP_five_no_mixed_no_ten_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    {v : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7) (hv10 : bareDegree G v = 10) : False := by
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨J,m,hJ,hChain,hn,ht,hk,_,hRaw,_,_⟩ :=
    noP_five_ten_seven_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hv hv7 hv10
  have hA10 : (ManyHigh.bareRow G v).card = 10 := (TwelveHighUpper.bare_row_card v).trans hv10
  obtain ⟨hSize,_,hGain⟩ := enlargement_chain_bounds hChain
  have hm2 : m = 2 := by omega
  have hSub : J ∩ U ⊆ J \ ManyHigh.bareRow G v := by
    intro x hx
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    refine mem_sdiff.mpr ⟨hxJ,fun hxA => ?_⟩
    have hvx := (mem_filter.mp hxA).2
    exact hNoMixed x hxH hx8 v hv (by omega) ⟨hvx.1.symm,fun ⟨y,hxy,hvy⟩ => hvx.2 ⟨y,hvy,hxy⟩⟩
  have hBound := (card_le_card hSub).trans hGain
  change (J ∩ U).card = 4 ∨ (J ∩ U).card = 5 at hk
  have hk4 : (J ∩ U).card = 4 := by omega
  have hCap := noP_five_no_mixed_raw_cap hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hJ hn ht hk4
  omega

#print axioms noP_five_no_mixed_no_ten_seven
end Erdos151.Order67.ThirteenHighThirteen