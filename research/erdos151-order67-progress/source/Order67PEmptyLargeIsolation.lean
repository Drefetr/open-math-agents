import Order67PEmptyLargeAProfiles
import Order67PEmptyIsolatedFinish

/-! The very large eight-spoke class is isolated inside the high graph. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_large_eight_spoke_highs_isolated
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hA : 11 ≤ (H.filter (fun v => spokes G H v = 8)).card) :
    ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v := by
  intro u hu hu8 v hv huv
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  obtain ⟨J,hJ,hLocal,_,huJ,hn10,hn13,ht,hr⟩ :=
    noP_eight_spoke_cone_terminal_keeps_high hG hNo14 hH hLow hSpokes hAlpha hP hu hu8 hv huv
  let S := J ∩ H
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let sh (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  have hUsub : U ⊆ H := filter_subset _ _
  have hX : X.card + U.card = 13 := by simpa [X,hH] using card_sdiff_add_card_eq_card hUsub
  have hS (hk : k = S.card) : S ⊆ U := by
    have hSub : J ∩ U ⊆ S :=
      fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hUsub (mem_inter.mp hx).2⟩
    have he : J ∩ U = S := eq_of_subset_of_card_le hSub (by change S.card ≤ k; omega)
    intro x hx
    exact (mem_inter.mp (he.symm ▸ hx)).2
  have hCost (hk : k = S.card) : 2 * X.card ≤ ∑ y ∈ (H \ J).erase u, sh y := by
    have hSub : X ⊆ (H \ J).erase u := by
      intro y hy
      obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hy
      exact mem_erase.mpr ⟨fun e => hyU (e.symm ▸ huU),
        mem_sdiff.mpr ⟨hyH,fun hyJ => hyU (hS hk (mem_inter.mpr ⟨hyJ,hyH⟩))⟩⟩
    calc
      _ = ∑ _y ∈ X, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ y ∈ X, sh y := by
        apply sum_le_sum
        intro y hy
        obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hy
        have hy8 : spokes G H y ≠ 8 := fun e => hyU (mem_filter.mpr ⟨hyH,e⟩)
        have hZero : bareContacts G S y = 0 := by
          unfold bareContacts
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hxS,hyx⟩ := mem_filter.mp hx
          obtain ⟨hxH,hx8⟩ := mem_filter.mp (hS hk hxS)
          exact noP_large_eight_spoke_no_mixed_high_edge hG hNo14 hH hLow hSpokes hAlpha
            hP hA hxH hx8 hyH hyx.1.symm hy8
        simp [sh,hyU,hZero]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
  have hBudget (f : ℕ) (hf : f ≤ effective G J) (hk : k = S.card) :
      f + U.card + r + 2 * X.card ≤ 5 * J.card + 27 + 2 * k := by
    have h := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hu huJ hf
    change f + U.card + r + _ + _ + (∑ y ∈ (H \ J).erase u, sh y) ≤
      5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * k at h
    rw [if_pos hu8] at h
    have := hCost hk
    omega
  change S.card + 17 ≤ 2 * J.card at ht
  change 17 ≤ J.card + r at hr
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · exact noP_large_eight_spoke_ten_profile_false hG hNo14 hH hLow hSpokes hAlpha hP hA
      hJ h hLocal hu hu8 huJ (by change S.card ≤ 3; omega) (by change 7 ≤ r; omega)
  · exact noP_large_eight_spoke_eleven_profile_false hG hNo14 hH hLow hSpokes hAlpha hP hA
      hJ h hLocal hu hu8 huJ (by change S.card ≤ 5; omega) (by change 6 ≤ r; omega)
  · obtain ⟨hk,ht',_,hr'⟩ := noP_large_eight_spoke_twelve_profile_survivor hG hNo14 hH
      hLow hSpokes hAlpha hP hA hJ h hLocal hu hu8 huJ
      (by change S.card ≤ 7; omega) (by change 5 ≤ r; omega)
    have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hb := hBudget 84 hf (hk.trans ht'.symm)
    change k = 7 at hk
    omega
  · obtain ⟨hU,ht',hk,hr',_,_⟩ := noP_large_eight_spoke_maximum_profile_survivor hG hNo14
      hH hLow hSpokes hAlpha hP hA hJ h hu hu8 huJ
      (by change S.card ≤ 9; omega) (by change 4 ≤ r; omega)
    have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    have hb := hBudget 95 hf (hk.trans ht'.symm)
    change k = 9 at hk
    change U.card = 11 at hU
    omega

#print axioms noP_large_eight_spoke_highs_isolated

end Erdos151.Order67.ThirteenHighThirteen
