import Order67PEmptyFourMixedNoEleven
import Order67PEmptyFourMixedMatching

/-! Raw degree budgets for the remaining mixed four-hub case. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_mixed_raw_bounds
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let M := U.filter fun y => bareDegree G y = 9
    (∀ x ∈ H, bareDegree G x ≤ 10) ∧
    (∀ a ∈ H, bareDegree G a = 10 → spokes G H a = 7 → 3 ≤ M.card) ∧
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ v ∈ J ∧ u ∉ J ∧
      J ∩ U = U.erase u ∧ (J ∩ X).card = 4 ∧
      (∀ x ∈ J ∩ X, spokes G H x = 7) ∧
      (∀ x ∈ (H \ J).erase u, 2 ≤ bareContacts G (J ∩ H) x) ∧
      40 ≤ M.card + ∑ x ∈ J ∩ X, bareDegree G x := by
  intro U X M
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hU4 : U.card = 4 := hCount
  have hG10 (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 := by
    have h13 := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hn13 := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hx
    have hn12 := noP_four_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hx
    have hn11 := noP_four_mixed_no_eleven hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv hx
    omega
  have hUGrade (x : Fin 67) (hx : x ∈ U) :
      bareDegree G x = 8 + if x ∈ M then 1 else 0 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    have hHi := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8
    obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    rw [he'] at he
    by_cases h : bareDegree G x = 9
    · rw [if_pos (mem_filter.mpr ⟨hx,h⟩ : x ∈ M),h]
    · rw [if_neg (fun hxM : x ∈ M => h (mem_filter.mp hxM).2)]
      omega
  have hRaw (J : Finset (Fin 67)) :
      (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card +
        (8 * (J ∩ U).card + (J ∩ M).card) + ∑ x ∈ J ∩ X, bareDegree G x := by
    have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
      simpa [Nat.mul_comm] using
        (sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => hLow x (mem_sdiff.mp hx).2))
    have hUeq : (∑ x ∈ J ∩ U, bareDegree G x) = 8 * (J ∩ U).card + (J ∩ M).card := by
      calc
        _ = ∑ x ∈ J ∩ U, (8 + if x ∈ M then 1 else 0) :=
          sum_congr rfl fun x hx => hUGrade x (mem_inter.mp hx).2
        _ = _ := by
          rw [sum_add_distrib,←sum_filter]
          have he : (J ∩ U).filter (fun x => x ∈ M) = J ∩ M := by
            ext x
            simp only [mem_filter,mem_inter]
            exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
          rw [he]
          simp [Nat.mul_comm]
    have hSub : J ∩ U ⊆ J ∩ H := inter_subset_inter Subset.rfl (filter_subset _ _)
    have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
    have hSum' := sum_sdiff (f := bareDegree G) hSub
    have he : J \ (J ∩ H) = J \ H := by ext x; simp
    have he' : (J ∩ H) \ (J ∩ U) = J ∩ X := by ext x; simp [X]; tauto
    rw [he] at hSum
    rw [he'] at hSum'
    omega
  have hCards (J : Finset (Fin 67)) : (J \ H).card + (J ∩ H).card = J.card ∧
      (J ∩ X).card + (J ∩ U).card = (J ∩ H).card := by
    refine ⟨card_sdiff_add_card_inter J H,?_⟩
    have hSub : J ∩ U ⊆ J ∩ H := inter_subset_inter Subset.rfl (filter_subset _ _)
    have h := card_sdiff_add_card_eq_card hSub
    have he : (J ∩ H) \ (J ∩ U) = J ∩ X := by ext x; simp [X,U]; tauto
    rw [he] at h
    exact h
  refine ⟨hG10,?_,?_⟩
  · intro a ha ha10 ha7
    obtain ⟨J,m,_,_,hn,ht,hAll,_,hFloor,_,_,_⟩ :=
      noP_four_ten_seven_terminal_with_floor hG hNo14 hH hLow hSpokes hAlpha hP hCount ha ha7 ha10
    have hJU : J ∩ U = U := inter_eq_right.mpr hAll
    have ⟨hL,hX⟩ := hCards J
    have hSum := sum_le_sum (s := J ∩ X) (g := fun _ => 10)
      (fun x hx => hG10 x (mem_sdiff.mp (mem_inter.mp hx).2).1)
    simp only [sum_const,nsmul_eq_mul] at hSum
    rw [hJU,hU4] at hX
    have hX3 : (J ∩ X).card = 3 := by omega
    rw [hX3] at hSum
    change (∑ x ∈ J ∩ X, bareDegree G x) ≤ 30 at hSum
    have hBound := hRaw J
    rw [hJU,hU4] at hBound
    have hM := card_le_card (inter_subset_right : J ∩ M ⊆ M)
    omega
  · obtain ⟨J,hJ,hLoc,hvJ,huJ,hn,ht,hr,hJU,hSlack⟩ :=
      noP_four_mixed_leaf_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv
    change J ∩ U = U.erase u at hJU
    change (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) = 0 at hSlack
    have hJU3 : (J ∩ U).card = 3 := by rw [hJU,card_erase_of_mem huU,hU4]
    obtain ⟨hL,hX⟩ := hCards J
    have hX4 : (J ∩ X).card = 4 := by omega
    have hu9 : bareDegree G u = 9 := by
      have hHi := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP hu hu8
      have hp : 0 < bareContacts G H u := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,huv⟩⟩
      obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) u
      rw [he'] at he
      omega
    have huM : u ∈ M := mem_filter.mpr ⟨huU,hu9⟩
    have hMPos : 0 < M.card := card_pos.mpr ⟨u,huM⟩
    have hJM : J ∩ M ⊆ M.erase u := fun x hx =>
      mem_erase.mpr ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hCountM := card_le_card hJM
    rw [card_erase_of_mem huM] at hCountM
    have hFloor := effective_floor_at_local_twelve hG hNo14 hJ hLoc hn
    change 84 ≤ effective G J at hFloor
    have hRawFloor := TwelveHighUpper.effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
    simp only [sdiff_empty] at hRawFloor
    have hC : 6 ≤ bareContacts G J u := by
      have hSplit := card_sdiff_add_card_inter (J.filter (Bare G u)) H
      have he : J.filter (Bare G u) \ H = (J \ H).filter (Bare G u) := by ext x; simp; tauto
      rw [he] at hSplit
      have hp : 0 < ((J.filter (Bare G u)) ∩ H).card :=
        card_pos.mpr ⟨v,mem_inter.mpr ⟨mem_filter.mpr ⟨hvJ,huv⟩,hv⟩⟩
      change bareContacts G (J \ H) u + _ = bareContacts G J u at hSplit
      omega
    have hBound := hRaw J
    rw [hJU3] at hBound
    refine ⟨J,hJ,hvJ,huJ,hJU,hX4,?_,?_,?_⟩
    · intro x hx
      obtain ⟨hxJ,hxH,hxU⟩ := (mem_inter.mp hx).imp_right mem_sdiff.mp
      have hh := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
        (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hxJ,hxH⟩)
      have h₈ := hSpokes x hxH
      have hn₈ : spokes G H x ≠ 8 := fun he => hxU (mem_filter.mpr ⟨hxH,he⟩)
      omega
    · intro x hx
      have hxU : x ∉ U := by
        intro h
        have hh : x ∈ J ∩ U := hJU.symm ▸ mem_erase.mpr ⟨ne_of_mem_erase hx,h⟩
        exact (mem_sdiff.mp (mem_of_mem_erase hx)).2 (mem_inter.mp hh).1
      have hh := single_le_sum (s := (H \ J).erase u)
        (f := fun y => 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))
        (fun _ _ => Nat.zero_le _) hx
      rw [if_neg hxU] at hh
      omega
    · change 40 ≤ M.card + ∑ x ∈ J ∩ X, bareDegree G x
      omega

#print axioms noP_four_mixed_raw_bounds
end Erdos151.Order67.ThirteenHighThirteen
