import Order67PEmptyFourMixedLeafReduce
import Order67PEmptySevenMixedPair

/-! A grade-eleven mixed parent forces an exact local eleven and four attached leaves. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_active_eleven_leaf_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (huv : Bare G u v)
    (hv11 : bareDegree G v = 11) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    spokes G H v = 5 ∧ (∀ x ∈ U, bareDegree G x = 9) ∧
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      J.card = 11 ∧ (J ∩ H).card = 5 ∧ bareContacts G (J \ H) u = 6 ∧ (J ∩ U).card = 2 ∧
      (∀ x ∈ (J ∩ X).erase v, bareDegree G x = 10 ∧ spokes G H x = 7) ∧
      (∀ x ∈ (H \ J).erase u, bareContacts G (J ∩ H) x = if x ∈ U then 1 else 2) ∧
      (∀ x, x ≠ u → bareContacts G J x ≤ 2) := by
  intro U X
  have hv8 : spokes G H v ≠ 8 := by
    intro h
    have hb := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hv h
    omega
  obtain ⟨J,hJ,hLoc,hvJ,huJ,h⟩ :=
    noP_four_mixed_leaf_two_or_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun h => hv8 (mem_filter.mp h).2⟩
  have hvT : v ∈ J ∩ X := mem_inter.mpr ⟨hvJ,hvX⟩
  rcases h with ⟨hn,ht,hr,hk,hU9,hXType,hDCount,hCut,hOff⟩ | ⟨hn,ht,hr,hk,hD⟩
  swap
  · exfalso
    let d := ∑ x ∈ J ∩ H, (7 - spokes G H x)
    change d + _ + _ = 0 at hD
    have hh := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hvJ,hv⟩)
    change 7 - spokes G H v ≤ d at hh
    have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hv
    omega
  have hv5 : spokes G H v = 5 := by
    rcases hXType v hvT with h | h
    · have hh := h.1
      omega
    · exact h.2
  let D := (J ∩ X).filter fun x => bareDegree G x = 11
  have hD1 : D.card = 1 := by
    change D.card + 1 = (J ∩ U).card at hDCount
    change (J ∩ U).card = 2 at hk
    omega
  have hvD : v ∈ D := mem_filter.mpr ⟨hvT,hv11⟩
  have hOthers (x : Fin 67) (hx : x ∈ (J ∩ X).erase v) :
      bareDegree G x = 10 ∧ spokes G H x = 7 := by
    obtain ⟨hxv,hxT⟩ := mem_erase.mp hx
    rcases hXType x hxT with he | he
    · exact he
    · have hxD : x ∈ D := mem_filter.mpr ⟨hxT,he.1⟩
      exact (hxv (card_le_one.mp hD1.le x hxD v hvD)).elim
  have hAll9 (x : Fin 67) (hx : x ∈ U) : bareDegree G x = 9 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    have hCap := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8
    by_cases hxu : x = u
    · subst x
      obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) u
      have hh : 0 < bareContacts G H u := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,huv⟩⟩
      omega
    by_cases hxJ : x ∈ J
    · exact hU9 x (mem_inter.mpr ⟨hxJ,hx⟩)
    · have hR := hCut x (mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,hxJ⟩⟩)
      change bareContacts G (J ∩ H) x = if x ∈ U then 1 else 2 at hR
      rw [if_pos hx] at hR
      have hLe : bareContacts G (J ∩ H) x ≤ bareContacts G H x :=
        card_le_card (filter_subset_filter _ inter_subset_right)
      obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
      change spokes G H x = 8 at hx8
      omega
  exact ⟨hv5,hAll9,J,hJ,hLoc,hvJ,huJ,hn,ht,hr,hk,hOthers,hCut,hOff⟩

#print axioms noP_four_active_eleven_leaf_profile
end Erdos151.Order67.ThirteenHighThirteen
