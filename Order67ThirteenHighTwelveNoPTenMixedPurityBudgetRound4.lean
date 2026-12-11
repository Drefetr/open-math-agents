import Order67ThirteenHighTwelveNoPTenMixedTerminalSaturatedRound4
/-! A local 10?12 successor cannot keep nine contacts at high width 3+2m. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open Classical in
theorem rank_twelve_no_p_ten_mixed_local_nine_contacts_impossible_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67} {m : Nat}
    (ctx : ManyHigh.Context G H) (hGrade : ∀ t ∈ H, bareDegree G t ≤ 9)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hSize : J.card = 10 + m)
    (hm : m ≤ 2) (hWidth : (J ∩ H).card ≤ 3 + 2 * m)
    (hpJ : p ∉ J) (hKeep : 9 ≤ bareContacts G J p + m) : False := by
  have hHigh : (∑ t ∈ J ∩ H, bareDegree G t) ≤ 9 * (J ∩ H).card := by
    have hh := sum_le_sum (s := J ∩ H) (fun t ht => hGrade t (mem_inter.mp ht).2)
    simpa [Nat.mul_comm] using hh
  have hLow : (∑ t ∈ J \ H, bareDegree G t) ≤ 5 * (J \ H).card := by
    have hh := sum_le_sum (s := J \ H) (fun t ht => ctx.lowGrade t (mem_sdiff.mp ht).2)
    simpa [Nat.mul_comm] using hh
  have hPart := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  have hCard := card_sdiff_add_card_inter J H
  have hRawCap : (∑ t ∈ J, bareDegree G t) ≤ 62 + 13 * m := by omega
  let E := univ \ J
  let f : Fin 67 → Nat := fun t => bareContacts G J t - 2
  have hpE : p ∈ E := mem_sdiff.mpr ⟨ mem_univ _,hpJ⟩
  have hpEx := single_le_sum (s := E) (f := f) (fun _ _ => Nat.zero_le _) hpE
  have hRawEq := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ t ∈ J, bareDegree G t) = (∑ t ∈ E, min (bareContacts G J t) 2) +
    (∑ t ∈ E, f t) at hRawEq
  change (bareContacts G J p - 2) ≤ ∑ t ∈ E, f t at hpEx
  interval_cases m
  · have hf := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal (by omega)
    change 63 ≤ ∑ t ∈ E, min (bareContacts G J t) 2 at hf
    omega
  · have hf := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal (by omega)
    change 74 ≤ ∑ t ∈ E, min (bareContacts G J t) 2 at hf
    omega
  · have hf := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal (by omega)
    change 84 ≤ ∑ t ∈ E, min (bareContacts G J t) 2 at hf
    omega
#print axioms rank_twelve_no_p_ten_mixed_local_nine_contacts_impossible_round4
end Erdos151.Order67
