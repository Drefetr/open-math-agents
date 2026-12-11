import Order67ThirteenHighElevenZeroSixSpokeBudget

/-! The maximum-eleven effective budget retains shortages at omitted highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_six_spoke_unmarked_shortages
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hI : G.IsIndepSet I) :
    effective G I + (I ∩ H).card + (∑ x ∈ I ∩ H, (6 - spokes G H x)) +
      (∑ x ∈ H \ I, (2 - bareContacts G (I ∩ H) x)) ≤ 5 * I.card + 2 * H.card := by
  let S := I ∩ H
  let L := I \ H
  let W := H \ I
  let d := ∑ x ∈ S, (6 - spokes G H x)
  have h := bare_packing_marked_cap (H := H) ∅ hI (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  simp only [notMem_empty,if_false] at h
  rw [bareDegree_sum_eq_effective_add_excess hI] at h
  change effective G I + _ + (∑ x ∈ W, (2 - bareContacts G S x)) ≤
    5 * L.card + (∑ x ∈ S, spokes G H x) + 2 * W.card + _ at h
  have hD : (∑ x ∈ S, spokes G H x) + d = 6 * S.card := by
    unfold d
    rw [←sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, (6 : ℕ) := sum_congr rfl fun x hx => by
        have := hSp x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
  have hIpart := card_sdiff_add_card_inter I H
  change L.card + S.card = I.card at hIpart
  have hHpart := card_sdiff_add_card_inter H I
  rw [inter_comm H I] at hHpart
  change W.card + S.card = H.card at hHpart
  change effective G I + S.card + d + (∑ x ∈ W, (2 - bareContacts G S x)) ≤ _
  omega

#print axioms rank_eleven_six_spoke_unmarked_shortages
end Erdos151.Order67
