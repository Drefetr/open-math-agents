import Order67PEmptyGradeCaps
import Order67PEmptyQualifyingTerminal

/-! In the nine- and ten-hub cases, absence of mixed edges forces hub isolation. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_spoke_highs_meet_spokes_of_no_mixed_edges
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : 9 ≤ (H.filter (fun y => spokes G H y = 8)).card)
    (hCountMax : (H.filter (fun y => spokes G H y = 8)).card ≤ 10)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H,
      spokes G H v ≠ 8 → ¬ G.Adj u v) :
    ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H,
      ∃ x ∈ (lows H).filter (Bare G u), G.Adj v x := by
  intro u hu hu8 v hv
  by_contra! hMiss
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  obtain ⟨hGrade,hNear⟩ := noP_grade_caps_of_nine_eight_spoke_highs
    hG hNo14 hH hLow hSpokes hAlpha hP hCount
  obtain ⟨J,hJ,hLocal,hvJ,hSize,ht,hr,_⟩ :=
    noP_eight_spoke_qualifying_terminal_with_width hG hNo14 hH hLow hSpokes hAlpha hP
      hGrade hNear hCount hu hu8 hv hMiss
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  let S := J ∩ H
  let Y := (H \ J).erase u
  let k := (J ∩ U).card
  let r := bareContacts G (J \ H) u
  let s := (J ∩ X).card
  let x := (X \ J).card
  have hSplit : S.card = k + s := by
    have hI : S ∩ U = J ∩ U := by
      ext z
      simp only [S,U,mem_inter,mem_filter]
      tauto
    have hD : S \ U = J ∩ X := by
      ext z
      simp only [S,X,mem_sdiff,mem_inter]
      tauto
    have h := card_sdiff_add_card_inter S U
    rw [hD,hI] at h
    change s + k = S.card at h
    omega
  have hX : x + s + U.card = 13 := by
    have hp := card_sdiff_add_card_inter X J
    rw [inter_comm X J] at hp
    change x + s = X.card at hp
    have hc : X.card + U.card = H.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  have hYsub : X \ J ⊆ Y := by
    intro y hy
    obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
    exact mem_erase.mpr ⟨fun he => hyU (he.symm ▸ huU),mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
  let short (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  have hCost : x * (2 - s) ≤ ∑ y ∈ Y, short y := by
    calc
      _ = ∑ _y ∈ X \ J, (2 - s) := by simp [x]
      _ ≤ ∑ y ∈ X \ J, short y := by
        apply sum_le_sum
        intro y hy
        obtain ⟨hyH,hyU⟩ := mem_sdiff.mp (mem_sdiff.mp hy).1
        have hy8 : spokes G H y ≠ 8 := fun h => hyU (mem_filter.mpr ⟨hyH,h⟩)
        have hSub : S.filter (Bare G y) ⊆ J ∩ X := by
          intro z hz
          obtain ⟨hzS,hyz⟩ := mem_filter.mp hz
          obtain ⟨hzJ,hzH⟩ := mem_inter.mp hzS
          have hzU : z ∉ U := fun h =>
            hNoMixed z hzH (mem_filter.mp h).2 y hyH hy8 hyz.1.symm
          exact mem_inter.mpr ⟨hzJ,mem_sdiff.mpr ⟨hzH,hzU⟩⟩
        have hLe : bareContacts G S y ≤ s := card_le_card hSub
        simp only [short,if_neg hyU,Nat.sub_zero]
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hYsub (fun _ _ _ => Nat.zero_le _)
  have hBudget (f : ℕ) (hf : f ≤ effective G J) :
      f + U.card + r + x * (2 - s) ≤ 5 * J.card + 27 + 2 * k := by
    have h := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hu huJ hf
    change f + U.card + r + _ + _ + (∑ y ∈ Y, short y) ≤
      5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * k at h
    rw [if_pos hu8] at h
    omega
  change S.card + 17 ≤ 2 * J.card at ht
  change 17 ≤ J.card + r at hr
  change 9 ≤ U.card at hCount
  change U.card ≤ 10 at hCountMax
  rcases hSize with h | h
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hb := hBudget 84 hf
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with hs | hs <;> simp [hs, Nat.mul_comm] at hb <;> omega
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    have hb := hBudget 95 hf
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with hs | hs <;> simp [hs, Nat.mul_comm] at hb <;> omega

#print axioms noP_eight_spoke_highs_meet_spokes_of_no_mixed_edges

open Classical in
theorem noP_eight_spoke_isolated_of_no_mixed_edges
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : 9 ≤ (H.filter (fun y => spokes G H y = 8)).card)
    (hCountMax : (H.filter (fun y => spokes G H y = 8)).card ≤ 10)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H,
      spokes G H v ≠ 8 → ¬ G.Adj u v) :
    ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v := by
  intro u hu hu8 v hv huv
  obtain ⟨x,hx,hvx⟩ := noP_eight_spoke_highs_meet_spokes_of_no_mixed_edges
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hCountMax hNoMixed u hu hu8 v hv
  exact (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩

#print axioms noP_eight_spoke_isolated_of_no_mixed_edges

end Erdos151.Order67.ThirteenHighThirteen
