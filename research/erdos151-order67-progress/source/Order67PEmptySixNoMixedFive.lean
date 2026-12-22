import Order67PEmptySixNoMixedCross

/-! The five-hub order-twelve terminal is impossible without mixed edges. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_six_no_mixed_five_hub_terminal_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ G.Adj u v)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ J)
    (hn : J.card = 12) (ht : (J ∩ H).card = 7) (hr : bareContacts G (J \ H) u = 5) :
    let U := H.filter fun y => spokes G H y = 8
    (J ∩ U).card = 5 → False := by
  intro U hk
  let K := J ∩ U
  let S := J ∩ H
  have hK5 : K.card = 5 := hk
  have hU6 : U.card = 6 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  have hKS : K ⊆ S := fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,hUH (mem_inter.mp hx).2⟩
  have hPart := card_sdiff_add_card_inter U J
  rw [inter_comm U J,hU6,hk] at hPart
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hOut : U \ J = {u} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨huU,huJ⟩))
    (by rw [card_singleton]; omega)).symm
  have hRow (x : Fin 67) (hx : x ∈ K) : bareDegree G x ≤ 8 + bareContacts G ({u} : Finset _) x := by
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    have hxH := hUH hxU
    have hx8 := (mem_filter.mp hxU).2
    have hSub : H.filter (Bare G x) ⊆ ({u} : Finset _).filter (Bare G x) := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      have hyU : y ∈ U := by
        by_contra hyU
        exact hNoMixed x hxH hx8 y hyH (fun he => hyU (mem_filter.mpr ⟨hyH,he⟩)) hxy.1
      have hyJ : y ∉ J := fun hyJ => hJ hxJ hyJ hxy.1.ne hxy.1
      exact mem_filter.mpr ⟨hOut ▸ mem_sdiff.mpr ⟨hyU,hyJ⟩,hxy⟩
    have hLe := card_le_card hSub
    change bareContacts G H x ≤ bareContacts G ({u} : Finset _) x at hLe
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    omega
  have hSum := sum_le_sum hRow
  rw [sum_add_distrib,sum_const,smul_eq_mul,hK5,sum_bareContacts_comm K {u},sum_singleton] at hSum
  have hSC : (S \ K).card = 2 := by
    rw [card_sdiff_of_subset hKS,show S.card = 7 from ht,hK5]
  have hXSum := sum_le_sum (s := S \ K) (fun x hx =>
    noP_six_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount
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
  have hUpper : (∑ x ∈ J, bareDegree G x) ≤ 85 + bareContacts G K u := by omega
  have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  change effective G J + (bareContacts G J u - 2) ≤ ∑ x ∈ J, bareDegree G x at hCenter
  have hContact : bareContacts G K u ≤ bareContacts G S u :=
    card_le_card (filter_subset_filter _ hKS)
  have hPart := bareContacts_partition (G := G) (I := J) (H := H) u
  change bareContacts G (J \ H) u + bareContacts G S u = bareContacts G J u at hPart
  omega

#print axioms noP_six_no_mixed_five_hub_terminal_impossible


open Classical in
theorem noP_six_no_mixed_hubs_high_isolated
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ G.Adj u v)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) :
    ¬ G.Adj u v := by
  intro huv
  have hMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G u)) : ¬ G.Adj v x :=
    fun hvx => (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩
  obtain ⟨J,hJ,hLocal,_,huJ,hn,ht,hr,hk,hBudget⟩ :=
    noP_six_no_mixed_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hNoMixed hu hu8 hv hMiss
  rcases hk with h4 | h5
  · rw [h4] at hBudget
    apply noP_six_no_mixed_four_hub_terminal_impossible hG hNo14 hH hLow hSpokes hAlpha
      hP hCount hNoMixed hu8 ht h4 (by omega)
    intro y hy hyU
    have hLe := single_le_sum (s := (H \ J).erase u)
      (f := fun x => 2 - bareContacts G (J ∩ H) x -
        (if x ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))
      (fun _ _ => Nat.zero_le _) hy
    simp only [if_neg hyU,Nat.sub_zero] at hLe
    omega
  · exact noP_six_no_mixed_five_hub_terminal_impossible hG hNo14 hH hLow hSpokes hAlpha
      hP hCount hNoMixed hJ hLocal hu hu8 huJ hn ht hr h5

#print axioms noP_six_no_mixed_hubs_high_isolated
end Erdos151.Order67.ThirteenHighThirteen
