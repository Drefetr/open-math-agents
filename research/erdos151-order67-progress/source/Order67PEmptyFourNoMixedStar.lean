import Order67PEmptyFourMissedTerminal
import Order67PEmptyEightIsolatedBudget

/-! The degree-eleven three-spoke star cannot coexist with four hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_four_no_mixed_star_forces_isolation
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    {u : Fin 67} (hu : u ∈ H) (hu3 : spokes G H u = 3) (hb : bareDegree G u = 11) :
    ∀ a ∈ H, spokes G H a = 8 → ∀ v ∈ H, ¬ G.Adj a v := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have h4 : U.card = 4 := hCount
  have huX : u ∈ X := mem_sdiff.mpr ⟨hu,fun hh => by have := (mem_filter.mp hh).2; omega⟩
  have hSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨w,hw1,hw2⟩ => h.2 ⟨w,hw2,hw1⟩⟩
  have hRow : H.filter (Bare G u) = X.erase u := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hxH,hux⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨hux.1.ne.symm,mem_sdiff.mpr ⟨hxH,fun hxU =>
        hNoMixed x hxH (mem_filter.mp hxU).2 u hu (by omega) (hSymm hux)⟩⟩
    · change (X.erase u).card ≤ bareContacts G H u
      have hX9 : X.card = 9 := by
        change (H \ U).card = 9
        rw [card_sdiff_of_subset (filter_subset _ _),hH,h4]
      rw [card_erase_of_mem huX,hX9]
      obtain ⟨_,hc⟩ := bare_row_cut (G := G) (H := H) u
      omega
  have hB8 (x : Fin 67) (hx : x ∈ X) (hxu : x ≠ u) : bareDegree G x ≤ 8 := by
    have hxH := (mem_sdiff.mp hx).1
    have hx8 := (mem_sdiff.mp hx).2
    have hSub : H.filter (Bare G x) ⊆ ({u} : Finset (Fin 67)) := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      have hyX : y ∈ X := mem_sdiff.mpr ⟨hyH,fun hyU =>
        hNoMixed y hyH (mem_filter.mp hyU).2 x hxH (fun h => hx8 (mem_filter.mpr ⟨hxH,h⟩)) (hSymm hxy)⟩
      by_contra hn
      have hyu : y ≠ u := fun h => hn (mem_singleton.mpr h)
      have hux : Bare G u x := (mem_filter.mp (hRow ▸ mem_erase.mpr ⟨hxu,hx⟩)).2
      have huy : Bare G u y := (mem_filter.mp (hRow ▸ mem_erase.mpr ⟨hyu,hyX⟩)).2
      exact hux.2 ⟨y,huy.1.symm,hxy.1.symm⟩
    have hle := (card_le_card hSub).trans (show ({u} : Finset (Fin 67)).card ≤ 1 by simp)
    change bareContacts G H x ≤ 1 at hle
    obtain ⟨_,hc⟩ := bare_row_cut (G := G) (H := H) x
    have hn8 : spokes G H x ≠ 8 := fun h => hx8 (mem_filter.mpr ⟨hxH,h⟩)
    have hSp := hSpokes x hxH
    omega
  intro a ha ha8 v hv hav
  have hMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G a)) : ¬ G.Adj v x :=
    fun hh => (mem_filter.mp hx).2.2 ⟨v,hav.symm,hh⟩
  obtain ⟨J,hJ,hLoc,hvJ,haJ,h⟩ :=
    noP_four_missed_high_exact_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount ha ha8 hv hMiss
  let S := J ∩ H
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  let d := ∑ x ∈ S, (7 - spokes G H x)
  have hk3 : k ≤ 3 := by
    have hh : J ∩ U ⊆ U.erase a := fun x hx =>
      mem_erase.mpr ⟨fun he => haJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hc := card_le_card hh
    rw [card_erase_of_mem (mem_filter.mpr ⟨ha,ha8⟩),h4] at hc
    exact hc
  have hRaw (b : ℕ) (hExtra : ∀ x ∈ S, x = u → bareDegree G x ≤ 8 + b) :
      B ≤ 5 * J.card + 3 * S.card + k + b := by
    have hEach (x : Fin 67) (hx : x ∈ S) :
        bareDegree G x ≤ 8 + (if x ∈ U then 1 else 0) + (if x = u then b else 0) := by
      have hxH := (mem_inter.mp hx).2
      by_cases hxU : x ∈ U
      · have h9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH (mem_filter.mp hxU).2
        rw [if_pos hxU]
        omega
      · by_cases hxE : x = u
        · rw [if_neg hxU,if_pos hxE,add_zero]
          exact hExtra x hx hxE
        · simpa [hxU,hxE] using hB8 x (mem_sdiff.mpr ⟨hxH,hxU⟩) hxE
    have he : S.filter (fun x => x ∈ U) = J ∩ U := by
      ext x
      simp only [S,U,mem_filter,mem_inter]
      tauto
    have hone : (∑ x ∈ S, (if x = u then b else 0)) ≤ b := by
      rw [←sum_filter,sum_const,smul_eq_mul]
      have hSub : S.filter (fun x => x = u) ⊆ {u} := fun x hx => mem_singleton.mpr (mem_filter.mp hx).2
      have hCard : (S.filter (fun x => x = u)).card ≤ 1 := by simpa using card_le_card hSub
      simpa using Nat.mul_le_mul_right b hCard
    have hS := sum_le_sum hEach
    rw [sum_add_distrib,sum_add_distrib,←sum_filter (p := fun x => x ∈ U),he,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hS
    change (∑ x ∈ S, bareDegree G x) ≤ S.card * 8 + k + _ at hS
    have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hL
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
    rw [sdiff_inter_self_left] at hSplit
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hPart
    omega
  rcases h with ⟨hn,ht,_,hLower,_⟩ | ⟨hn,ht,hr,_,hD⟩
  · have hUpper := hRaw 3 (fun x _ hx => by subst x; omega)
    have h78 : 78 ≤ B := by
      change (if Bare G a v then 79 else 78) ≤ B at hLower
      split at hLower <;> omega
    change S.card = 5 at ht
    omega
  · change d + _ + _ = 0 at hD
    have huS : u ∉ S := by
      intro hh
      have he := single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
        (fun _ _ => Nat.zero_le _) hh
      change 7 - spokes G H u ≤ d at he
      omega
    have hUpper := hRaw 0 (fun _ hx he => (huS (he ▸ hx)).elim)
    have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLoc hn
    have hC := effective_add_center_excess_le_raw (H := H) hJ haJ
    change effective G J + (bareContacts G (J \ H) a - 2) ≤ B at hC
    change S.card = 7 at ht
    omega

#print axioms noP_four_no_mixed_star_forces_isolation
end Erdos151.Order67.ThirteenHighThirteen