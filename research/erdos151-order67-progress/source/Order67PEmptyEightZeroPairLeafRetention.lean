import Order67PEmptyEightBareSinglesK6Rows
import Order67PEmptyEightPairedOmissions

/-! Retention of leaves of unselected centres in zero-pair terminals. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem zero_pair_k5_retains_leaves_of_omitted_centers
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p : Fin 67}
    (hp : p ∈ J ∩ H) (hup : Bare G u p) :
    let U := H.filter fun y => spokes G H y = 8
    (∀ u ∈ U, bareContacts G H u = 1) →
    (∀ u ∈ U, ∀ v ∈ U, ¬Bare G u v) →
    u ∈ U → (J ∩ U).card = 5 →
    (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 10 ≤
      2 * (J ∩ U).card →
    ∀ w ∈ U, ∀ q ∈ H \ U, q ∉ J → Bare G w q → w ∈ J := by
  intro U hOne hNo hu h5 hBudget w hw q hq hqJ hwq
  have hUH : U ⊆ H := filter_subset _ _
  obtain ⟨r,_,hr,_⟩ := noP_eight_zero_pair_leaf_row hUH hOne hNo hw
  have hEq (x : Fin 67) (hx : x ∈ H) (hb : Bare G w x) : x = r := by
    have hm := mem_filter.mpr ⟨hx,hb⟩
    rw [hr] at hm
    exact mem_singleton.mp hm
  have hqr := hEq q (mem_sdiff.mp hq).1 hwq
  by_contra hwJ
  have hwu : w ≠ u := by
    intro he
    subst w
    exact hqJ (hqr.trans (hEq p (mem_inter.mp hp).2 hup).symm ▸ (mem_inter.mp hp).1)
  have hwOutside : w ∈ (H \ J).erase u := mem_erase.mpr ⟨hwu,mem_sdiff.mpr ⟨hUH hw,hwJ⟩⟩
  have hCross := (noP_eight_mixed_five_saturates h5 hBudget).2 w hwOutside
  have hEmpty : (J ∩ H).filter (Bare G w) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨⟨hxJ,hxH⟩,hb⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
    exact hqJ ((hEq x hxH hb).trans hqr.symm ▸ hxJ)
  simp [bareContacts,hEmpty,(mem_filter.mp hw).2] at hCross

open Classical in
theorem zero_pair_k6_double_retains_other_leaves
    {G : SimpleGraph (Fin 67)} {U H J : Finset (Fin 67)} {p : Fin 67}
    (hUH : U ⊆ H) (hOne : ∀ u ∈ U, bareContacts G H u = 1)
    (hNo : ∀ u ∈ U, ∀ v ∈ U, ¬Bare G u v)
    (hJ : G.IsIndepSet J) (hpJ : p ∈ J) (hpX : p ∈ H \ U)
    (hU : U.card = 8) (h6 : (J ∩ U).card = 6) (hp2 : bareContacts G U p = 2) :
    ∀ w ∈ U, ∀ q ∈ H \ U, q ≠ p → Bare G w q → w ∈ J := by
  have hP : (U.filter fun u => bareContacts G U u = 1).card = 2 * 0 := by
    suffices (U.filter fun u => bareContacts G U u = 1) = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨huU,hu1⟩ := mem_filter.mp hu
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (U.filter (Bare G u)).card from by change 0 < bareContacts G U u; rw [hu1]; decide)
    exact hNo u huU v (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have hCard := card_sdiff_add_card_inter U J
  rw [inter_comm U J,h6,hU] at hCard
  exact noP_eight_tight_hub_omissions_include_other_leaves hUH hOne hJ hpJ hpX hP (by omega)

#print axioms zero_pair_k5_retains_leaves_of_omitted_centers
#print axioms zero_pair_k6_double_retains_other_leaves
end Erdos151.Order67.ThirteenHighThirteen
