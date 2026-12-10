import Order67PEmptyEightBareSinglesK6Rows

/-! The two omitted singleton centres use all six-hub slack. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem zero_pair_bare_singles_double_k6_spokes
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {a b p u : Fin 67}
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (ht : (J ∩ H).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let S := J ∩ H
    u ∈ U → (J ∩ U).card = 6 → p ∈ J ∩ X →
    a ∈ X → b ∈ X → a ≠ b → a ≠ p → b ≠ p →
    bareContacts G U a = 1 → bareContacts G U b = 1 →
    ¬Bare G a p → ¬Bare G b p →
    (∑ x ∈ S, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) + 10 ≤
      2 * (J ∩ U).card →
    7 ≤ spokes G H p := by
  intro U X S hu hk hp ha hb hab hap hbp ha1 hb1 hpa hpb hBudget
  let W := (H \ J).erase u
  let d := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  obtain ⟨hJX,_,hδ,hRow⟩ := noP_eight_zero_pair_k6_rows hCount ht hk hp
  have hOutside (x : Fin 67) (hx : x ∈ X) (hxp : x ≠ p) : x ∈ W := by
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hx
    refine mem_erase.mpr ⟨fun h => hxU (h.symm ▸ hu),mem_sdiff.mpr ⟨hxH,?_⟩⟩
    intro hxJ
    have hh : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,hx⟩
    rw [hJX] at hh
    exact hxp (mem_singleton.mp hh)
  have hD (y : Fin 67) (hy : y ∈ X) (hy1 : bareContacts G U y = 1)
      (hn : ¬Bare G y p) : 1 ≤ d y := by
    have hh := hRow y
    change bareContacts G S y = (if Bare G y p then 1 else 0) + bareContacts G (J ∩ U) y at hh
    rw [if_neg hn] at hh
    have hU : bareContacts G (J ∩ U) y ≤ bareContacts G U y :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    have hyU : y ∉ U := (mem_sdiff.mp hy).2
    simp [d,hyU]
    omega
  have hPair : ({a,b} : Finset (Fin 67)) ⊆ W :=
    insert_subset (hOutside a ha hap) (singleton_subset_iff.mpr (hOutside b hb hbp))
  have hh := sum_le_sum_of_subset_of_nonneg (f := d) hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair hab] at hh
  have hda := hD a ha ha1 hpa
  have hdb := hD b hb hb1 hpb
  change (∑ x ∈ S, (7 - spokes G H x)) = 7 - spokes G H p at hδ
  change (∑ x ∈ S, (7 - spokes G H x)) + bareRemainingExcess G H J u +
    (∑ y ∈ W, d y) + 10 ≤ 2 * (J ∩ U).card at hBudget
  rw [hk,hδ] at hBudget
  omega

#print axioms zero_pair_bare_singles_double_k6_spokes
end Erdos151.Order67.ThirteenHighThirteen
