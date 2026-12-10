import Order67ThirteenHighElevenLowIndependence

/-! Width and crossing bounds of a four-hub marked eleven terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_four_eights_terminal_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 4)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hJ : G.IsIndepSet J) (hn : J.card = 11)
    (hWidth : (J ∩ H).card = 5) (hRet : bareContacts G (J \ H) u = 6) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let S := J ∩ H
    let δ := ∑ x ∈ S, (7 - spokes G H x)
    J ∩ U = U.erase u ∧ (J ∩ X).card = 2 ∧ 3 ≤ δ ∧ δ ≤ 4 ∧
      48 ≤ (∑ x ∈ S, bareDegree G x) ∧
      (∀ x ∈ J ∩ U, bareDegree G x ≤ 9) ∧
      (δ = 4 → ∀ x ∈ (H \ J).erase u, x ∉ U → 2 ≤ bareContacts G S x) := by
  intro U X S δ
  let k := (J ∩ U).card
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have hJUS : J ∩ U ⊆ U.erase u := fun x hx =>
    mem_erase.mpr ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
  have hkHi := card_le_card hJUS
  rw [card_erase_of_mem huU,show U.card = 4 from hMany] at hkHi
  change k ≤ 4 - 1 at hkHi
  have hLoc := ordinary_local_of_maximum_independent hJ (hn.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc hn
  have hBudget := rank_eleven_marked_budget_with_shortages c hH hAlpha hJ huH huJ hFloor
  simp only [hu8,if_pos] at hBudget
  have hMono : bareContacts G (J \ H) u ≤ bareContacts G J u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hL := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  have hCards := card_sdiff_add_card_inter J H
  have h48 : 48 ≤ (∑ x ∈ S, bareDegree G x) := by
    change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSum
    omega
  have hU9 (x : Fin 67) (hx : x ∈ U) : bareDegree G x ≤ 9 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    have hb := rank_eleven_eight_spoke_high_contacts_le_one c hH hAlpha hxH hx8
    obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    rw [he'] at he
    omega
  have hSGrade (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 + (7 - spokes G H x) := by
    by_cases hxU : x ∈ U
    · have := hU9 x hxU
      omega
    · have hxH := (mem_inter.mp hx).2
      have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
      have h := rank_eleven_non_eight_grade_spoke_le_sixteen c hH hAlpha hxH hx8
      omega
  have hSRaw := sum_le_sum hSGrade
  rw [sum_add_distrib,sum_const,smul_eq_mul,show S.card = 5 from hWidth] at hSRaw
  change (∑ x ∈ S, bareDegree G x) ≤ 5 * 9 + δ at hSRaw
  have hδ3 : 3 ≤ δ := by omega
  change 74 + U.card + bareContacts G (J \ H) u + δ + _ + _ ≤ 5 * J.card + 26 + 1 + 2 * k at hBudget
  rw [show U.card = 4 from hMany,hRet,hn] at hBudget
  have hk3 : k = 3 := by omega
  have hδHi : δ ≤ 4 := by omega
  have hJU : J ∩ U = U.erase u := eq_of_subset_of_card_le hJUS (by
    rw [card_erase_of_mem huU,show U.card = 4 from hMany]
    exact hk3.ge)
  have hJX2 : (J ∩ X).card = 2 := by
    have hSub : J ∩ U ⊆ J ∩ H := inter_subset_inter Subset.rfl (filter_subset _ _)
    have hh := card_sdiff_add_card_eq_card hSub
    have he : (J ∩ H) \ (J ∩ U) = J ∩ X := by ext x; simp [X,U]; tauto
    rw [he,hWidth] at hh
    change (J ∩ X).card + k = 5 at hh
    omega
  refine ⟨hJU,hJX2,hδ3,hδHi,h48,fun x hx => hU9 x (mem_inter.mp hx).2,?_⟩
  intro hd x hx hxu
  change 74 + 4 + 6 + δ + bareRemainingExcess G H J u +
    (∑ y ∈ (H \ J).erase u, (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) ≤
      5 * 11 + 26 + 1 + 2 * k at hBudget
  have hh := single_le_sum (s := (H \ J).erase u)
    (f := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0))
    (fun _ _ => Nat.zero_le _) hx
  rw [if_neg hxu] at hh
  omega

#print axioms rank_eleven_four_eights_terminal_profile
end Erdos151.Order67
