import Order67ThirteenHighTwelveLocalEndpoint

/-! Zero omitted-low excess bounds the low incidences of the selected highs. -/
namespace Erdos151.Order67.LocalEndpoint.Endpoint

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} (e : Endpoint G H I)

theorem selected_high_low_capacity (hEx : e.lowExcess = 0) {l : Fin 67} (hl : l ∈ lows H) :
    bareContacts G (e.J ∩ H) l ≤ 2 := by
  by_cases hlJ : l ∈ e.J
  · have hNone : (e.J ∩ H).filter (Bare G l) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxS,hlx⟩ := mem_filter.mp hx
      exact e.independent hlJ (mem_inter.mp hxS).1 hlx.1.ne hlx.1
    change ((e.J ∩ H).filter (Bare G l)).card ≤ 2
    rw [hNone,card_empty]
    decide
  · have hd := single_le_sum (s := lows H \ e.J) (f := fun l => bareContacts G e.J l - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hl,hlJ⟩)
    change bareContacts G e.J l - 2 ≤ e.lowExcess at hd
    have hLe : bareContacts G (e.J ∩ H) l ≤ bareContacts G e.J l :=
      card_le_card (filter_subset_filter _ inter_subset_left)
    omega

theorem low_capacity_with_private_sets (hH : H.card = 13) (hEx : e.lowExcess = 0)
    {D F : Finset (Fin 67)} (hD : D ⊆ lows H) (hF : F ⊆ lows H) (hDisj : Disjoint D F)
    (hAbsent : ∀ l ∈ D, bareContacts G (e.J ∩ H) l = 0)
    (hSingle : ∀ l ∈ F, bareContacts G (e.J ∩ H) l ≤ 1) :
    (∑ x ∈ e.J ∩ H, spokes G H x) + 2 * D.card + F.card ≤ 108 := by
  let S := e.J ∩ H
  let L := lows H
  have hL : L.card = 54 := by
    change ((univ : Finset (Fin 67)) \ H).card = 54
    rw [card_sdiff_of_subset (subset_univ H),card_univ,Fintype.card_fin,hH]
  have hEach (l : Fin 67) (hl : l ∈ L) :
      bareContacts G S l + (if l ∈ D then 2 else 0) + (if l ∈ F then 1 else 0) ≤ 2 := by
    by_cases hlD : l ∈ D
    · have hlF : l ∉ F := fun h => Finset.disjoint_left.mp hDisj hlD h
      rw [if_pos hlD,if_neg hlF,show bareContacts G S l = 0 from hAbsent l hlD]
    · by_cases hlF : l ∈ F
      · have h := hSingle l hlF
        change bareContacts G S l ≤ 1 at h
        simp [hlD,hlF]
        omega
      · simpa [hlD,hlF] using e.selected_high_low_capacity hEx hl
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr hD,inter_eq_right.mpr hF,
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,
    sum_bareContacts_comm L S,hL] at hSum
  change (∑ x ∈ S, spokes G H x) + D.card * 2 + F.card ≤ 54 * 2 at hSum
  change (∑ x ∈ S, spokes G H x) + 2 * D.card + F.card ≤ 108
  omega

#print axioms selected_high_low_capacity
#print axioms low_capacity_with_private_sets
end Erdos151.Order67.LocalEndpoint.Endpoint
