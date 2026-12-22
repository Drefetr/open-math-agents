import Order67ThirteenHighTwelveNoEightNineATwoPDeficientAContacts

/-! A pure six-high terminal cannot contain a grade-eight high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (effective)

open Classical in
theorem rank_twelve_no_eight_a_terminal_pure_no_low_grade
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v z : Fin 67}
    (c : ManyHigh.Context G H)
    (hvH : v ∈ H) (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hJ11 : J.card = 11) (hWidth : (J ∩ H).card = 6)
    (hRet : 5 ≤ bareContacts G (J \ H) v) (hTotal : 7 ≤ bareContacts G J v)
    (hPure : ∀ x ∈ J ∩ H, bareDegree G x ≤ 9)
    (hzH : z ∈ H) (hzJ : z ∈ J) (hz8 : bareDegree G z ≤ 8) : False := by
  let T := J ∩ H
  have hzT : z ∈ T := mem_inter.mpr ⟨hzJ, hzH⟩
  have hOther : ∀ x ∈ T.erase z, bareDegree G x ≤ 9 := by
    intro x hx
    exact hPure x (mem_of_mem_erase hx)
  have hHigh := sum_le_sum hOther
  rw [sum_const, smul_eq_mul] at hHigh
  have hErase : (T.erase z).card = 5 := by rw [card_erase_of_mem hzT, hWidth]
  have hSplit := sum_erase_add T (fun x => bareDegree G x) hzT
  have hHighCap : (∑ x ∈ T, bareDegree G x) ≤ 53 := by omega
  have hLow := sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  change T.card = 6 at hWidth
  omega

#print axioms rank_twelve_no_eight_a_terminal_pure_no_low_grade
end Erdos151.Order67
