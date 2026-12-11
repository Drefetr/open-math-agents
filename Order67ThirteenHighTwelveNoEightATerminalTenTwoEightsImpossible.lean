import Order67ThirteenHighTwelveNoEightATerminalTenAndSevenImpossible

/-! A six-high A terminal cannot select grade ten and two grade-eight highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (effective)

open Classical in
theorem rank_twelve_no_eight_a_terminal_ten_and_two_eights_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {a p x y : Fin 67}
    (c : ManyHigh.Context G H)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6)
    (hRet : 5 ≤ bareContacts G (J \ H) a) (hTotal : 7 ≤ bareContacts G J a)
    (hpH : p ∈ H) (hpJ : p ∈ J) (hp10 : bareDegree G p = 10)
    (hxH : x ∈ H) (hxJ : x ∈ J) (hx8 : bareDegree G x ≤ 8) (hxp : x ≠ p)
    (hyH : y ∈ H) (hyJ : y ∈ J) (hy8 : bareDegree G y ≤ 8) (hyp : y ≠ p) (hyx : y ≠ x)
    (hOther : ∀ z ∈ (J ∩ H).erase p, bareDegree G z ≤ 9) : False := by
  let T := J ∩ H
  have hpT : p ∈ T := mem_inter.mpr ⟨hpJ,hpH⟩
  have hxT : x ∈ T := mem_inter.mpr ⟨hxJ,hxH⟩
  have hyT : y ∈ T := mem_inter.mpr ⟨hyJ,hyH⟩
  have hxE : x ∈ T.erase p := mem_erase.mpr ⟨hxp,hxT⟩
  have hyE : y ∈ (T.erase p).erase x := mem_erase.mpr ⟨hyx,mem_erase.mpr ⟨hyp,hyT⟩⟩
  have hOthers : ∀ z ∈ ((T.erase p).erase x).erase y, bareDegree G z ≤ 9 := by
    intro z hz; exact hOther z (mem_of_mem_erase (mem_of_mem_erase hz))
  have hHigh := sum_le_sum hOthers
  rw [sum_const, smul_eq_mul] at hHigh
  have hE1 : (T.erase p).card = 5 := by rw [card_erase_of_mem hpT, hWidth]
  have hE2 : ((T.erase p).erase x).card = 4 := by rw [card_erase_of_mem hxE, hE1]
  have hE3 : (((T.erase p).erase x).erase y).card = 3 := by rw [card_erase_of_mem hyE, hE2]
  have hS1 := sum_erase_add T (fun z => bareDegree G z) hpT
  have hS2 := sum_erase_add (T.erase p) (fun z => bareDegree G z) hxE
  have hS3 := sum_erase_add ((T.erase p).erase x) (fun z => bareDegree G z) hyE
  have hHighCap : (∑ z ∈ T, bareDegree G z) ≤ 53 := by omega
  have hLow := sum_le_sum (s := J \ H) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hCards
  have hPart := sum_sdiff (f := fun z => bareDegree G z) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ z ∈ J \ H, bareDegree G z) + (∑ z ∈ T, bareDegree G z) = _ at hPart
  have haJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) a)
  have hEx := single_le_sum (s := univ \ J) (f := fun z => bareContacts G J z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, haJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ z ∈ J, bareDegree G z) = effective G J + _ at hRaw
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  change T.card = 6 at hWidth
  omega

#print axioms rank_twelve_no_eight_a_terminal_ten_and_two_eights_impossible
end Erdos151.Order67
