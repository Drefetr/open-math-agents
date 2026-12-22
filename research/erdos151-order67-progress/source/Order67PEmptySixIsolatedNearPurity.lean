import Order67PEmptySixIsolatedDomination
import Order67PEmptySixIsolatedPurity

/-! Purity at the order-twelve near-hub terminal. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_isolated_near_terminal_at_most_one_impure
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hGrade : ∀ x, bareDegree G x ≤ 9)
    (hn : J.card = 12) (ht : (J ∩ H).card = 8)
    (hk : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hDef : (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 3)
    (hRaw : 86 ≤ ∑ x ∈ J, bareDegree G x) :
    ((J ∩ H).filter (fun x => ∃ y, G.Adj x y ∧ ¬ Bare G x y)).card ≤ 1 := by
  let U := H.filter fun y => spokes G H y = 8
  let K := J ∩ U
  let S := J ∩ H
  let T := S \ K
  let N := T.filter (fun x => bareDegree G x = 9)
  have hK5 : K.card = 5 := hk
  have hUH : U ⊆ H := filter_subset _ _
  have hKS : K ⊆ S := fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,hUH (mem_inter.mp hx).2⟩
  have hT3 : T.card = 3 := by
    change (S \ K).card = 3
    rw [card_sdiff_of_subset hKS,show S.card = 8 from ht,hK5]
  have hL4 : (J \ H).card = 4 := by have hh := card_sdiff_add_card_inter J H; omega
  have hHub (x : Fin 67) (hxH : x ∈ H) (hx8 : spokes G H x = 8) : bareDegree G x = 8 := by
    have hZero : bareContacts G H x = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun y hy =>
        hIso x hxH hx8 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    omega
  have hKsum : (∑ x ∈ K, bareDegree G x) = 40 := by
    have h := sum_congr (s₁ := K) rfl (fun x hx =>
      hHub x (hUH (mem_inter.mp hx).2) (mem_filter.mp (mem_inter.mp hx).2).2)
    rw [sum_const,smul_eq_mul,hK5] at h
    exact h
  have hLsum := sum_le_sum (s := J \ H) fun x hx => hLow x (mem_sdiff.mp hx).2
  rw [sum_const,smul_eq_mul,hL4] at hLsum
  have hSplit := sum_sdiff (f := bareDegree G) hKS
  have hFull := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hFull
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = ∑ x ∈ J, bareDegree G x at hFull
  change (∑ x ∈ T, bareDegree G x) + (∑ x ∈ K, bareDegree G x) = ∑ x ∈ S, bareDegree G x at hSplit
  have hSumT : 26 ≤ ∑ x ∈ T, bareDegree G x := by omega
  have hBound (x : Fin 67) : bareDegree G x ≤ 8 + (if bareDegree G x = 9 then 1 else 0) := by
    have := hGrade x
    split <;> omega
  have hSum := sum_le_sum (s := T) fun x _ => hBound x
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,hT3] at hSum
  change (∑ x ∈ T, bareDegree G x) ≤ 3 * 8 + N.card at hSum
  have hN2 : 2 ≤ N.card := by omega
  have hN6 (x : Fin 67) (hx : x ∈ N) : spokes G H x ≤ 6 := by
    obtain ⟨hxT,hx9⟩ := mem_filter.mp hx
    obtain ⟨hxS,hxK⟩ := mem_sdiff.mp hxT
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxS
    have hx8 : spokes G H x ≠ 8 := fun he =>
      hxK (mem_inter.mpr ⟨hxJ,mem_filter.mpr ⟨hxH,he⟩⟩)
    have hx7 : spokes G H x ≠ 7 := fun he => by
      have := noP_six_isolated_seven_spoke_degree_le_eight hG hNo14 hH hLow hSpokes
        hAlpha hP hCount hIso hGrade hxH he
      omega
    have := hSpokes x hxH
    omega
  have hNPure (x : Fin 67) (hx : x ∈ N) (y : Fin 67) (hxy : G.Adj x y) : Bare G x y := by
    have hOther : 0 < (N.erase x).card := by rw [card_erase_of_mem hx]; omega
    obtain ⟨z,hz⟩ := card_pos.mp hOther
    obtain ⟨hzx,hzN⟩ := mem_erase.mp hz
    have hxS := (mem_sdiff.mp (mem_filter.mp hx).1).1
    have hzS := (mem_sdiff.mp (mem_filter.mp hzN).1).1
    have hPair : ({x,z} : Finset (Fin 67)) ⊆ S := by simp [insert_subset_iff,hxS,hzS]
    let d := fun y : Fin 67 => 7 - spokes G H y
    have hLe := sum_le_sum_of_subset_of_nonneg hPair (f := d) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [hzx.symm]),sum_singleton] at hLe
    have h5 : 5 ≤ spokes G H x := by
      change (7 - spokes G H x) + (7 - spokes G H z) ≤ ∑ y ∈ S, (7 - spokes G H y) at hLe
      change (∑ y ∈ S, (7 - spokes G H y)) ≤ 3 at hDef
      have hz6 := hN6 z hzN
      omega
    exact noP_six_isolated_grade_nine_pure hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
      hGrade (mem_inter.mp hxS).2 (mem_filter.mp hx).2 h5 hxy
  have hSub : S.filter (fun x => ∃ y, G.Adj x y ∧ ¬ Bare G x y) ⊆ T \ N := by
    intro x hx
    obtain ⟨hxS,y,hxy,hn⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxS,?_⟩,fun hxN => hn (hNPure x hxN y hxy)⟩
    intro hxK
    obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hxK).2
    by_cases hy : y ∈ H
    · exact hIso x hxH hx8 y hy hxy
    · exact hn (noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP x hxH hx8 y hy hxy)
  have hh := card_le_card hSub
  rw [card_sdiff_of_subset (show N ⊆ T from filter_subset _ _),hT3] at hh
  exact hh.trans (by omega)

#print axioms noP_six_isolated_near_terminal_at_most_one_impure


open Classical in
theorem noP_six_isolated_near_nine_at_most_one_impure
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hGrade : ∀ x, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hI : G.IsIndepSet I) (hn : I.card = 9) (ht : (I ∩ H).card ≤ 2)
    (hr : 7 ≤ bareContacts G (I \ H) u) :
    ((I ∩ H).filter (fun x => ∃ y, G.Adj x y ∧ ¬ Bare G x y)).card ≤ 1 := by
  obtain ⟨J,_,_,_,h12,h8,h5,_,_,hDef,hRaw,hChain⟩ :=
    noP_six_isolated_near_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
      hGrade hu hu8 hI (by omega) (by omega) (by omega)
  rw [hn] at hChain
  have hh := enlargement_chain_high_count (H := H) hChain.toEnlargementChain
  have hLost : ((I ∩ H) \ J).card = 0 := by omega
  have hRetained : I ∩ H ⊆ J ∩ H := by
    intro x hx
    refine mem_inter.mpr ⟨?_,(mem_inter.mp hx).2⟩
    by_contra hxJ
    have hp : 0 < ((I ∩ H) \ J).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,hxJ⟩⟩
    omega
  exact (card_le_card (filter_subset_filter _ hRetained)).trans
    (noP_six_isolated_near_terminal_at_most_one_impure hG hNo14 hH hLow hSpokes hAlpha
      hP hCount hIso hGrade h12 h8 h5 hDef hRaw)

#print axioms noP_six_isolated_near_nine_at_most_one_impure
end Erdos151.Order67.ThirteenHighThirteen
