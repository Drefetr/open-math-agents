import Order67ThirteenHighTwelveNoEightNineANoThreeTens

/-! A pure nine-grade six-high terminal spends all excess at its omitted A center. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hvH : v ∈ H) (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hJ11 : J.card = 11) (hWidth : (J ∩ H).card = 6)
    (hRet : 5 ≤ bareContacts G (J \ H) v) (hTotal : 7 ≤ bareContacts G J v)
    (hPure : ∀ x ∈ J ∩ H, bareDegree G x ≤ 9)
    (hzJ : z ∉ J) (hzv : z ≠ v) : bareContacts G J z ≤ 2 := by
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hHigh := sum_le_sum hPure
  rw [sum_const, smul_eq_mul, hWidth] at hHigh
  have hLow := sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({v,z} : Finset (Fin 67))) (t := univ \ J)
    (f := fun x => bareContacts G J x - 2)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
        . exact mem_sdiff.mpr ⟨mem_univ _, hvJ⟩
        . exact mem_sdiff.mpr ⟨mem_univ _, hzJ⟩)
    (by intros; omega)
  simp [Ne.symm hzv] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  omega

#print axioms rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess
end Erdos151.Order67
