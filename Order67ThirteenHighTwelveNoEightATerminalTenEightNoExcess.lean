import Order67ThirteenHighTwelveNoEightPATerminalSelectsLowHighDegree

/-! A six-high A terminal cannot select a 10 and a 7 when other highs are at most 9. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (effective)

open Classical in
theorem rank_twelve_no_eight_a_terminal_ten_and_eight_no_extra_excess
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {a p x y : Fin 67}
    (c : ManyHigh.Context G H)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6)
    (hRet : 5 ≤ bareContacts G (J \ H) a) (hTotal : 7 ≤ bareContacts G J a)
    (hpH : p ∈ H) (hpJ : p ∈ J) (hp10 : bareDegree G p = 10)
    (hxH : x ∈ H) (hxJ : x ∈ J) (hx7 : bareDegree G x ≤ 8) (hxp : x ≠ p)
    (hOther : ∀ z ∈ (J ∩ H).erase p, bareDegree G z ≤ 9)
    (hyJ : y ∉ J) (hya : y ≠ a) : bareContacts G J y ≤ 2 := by
  let T := J ∩ H
  have hpT : p ∈ T := mem_inter.mpr ⟨hpJ,hpH⟩
  have hxT : x ∈ T := mem_inter.mpr ⟨hxJ,hxH⟩
  have hxErase : x ∈ T.erase p := mem_erase.mpr ⟨hxp,hxT⟩
  have hOthers : ∀ z ∈ (T.erase p).erase x, bareDegree G z ≤ 9 := by
    intro z hz; exact hOther z (mem_of_mem_erase hz)
  have hHigh := sum_le_sum hOthers
  rw [sum_const, smul_eq_mul] at hHigh
  have hEraseP : (T.erase p).card = 5 := by rw [card_erase_of_mem hpT, hWidth]
  have hEraseX : ((T.erase p).erase x).card = 4 := by rw [card_erase_of_mem hxErase, hEraseP]
  have hSplitP := sum_erase_add T (fun z => bareDegree G z) hpT
  have hSplitX := sum_erase_add (T.erase p) (fun z => bareDegree G z) hxErase
  have hHighCap : (∑ z ∈ T, bareDegree G z) ≤ 54 := by omega
  have hLow := sum_le_sum (s := J \ H) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hCards
  have hPart := sum_sdiff (f := fun z => bareDegree G z) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ z ∈ J \ H, bareDegree G z) + (∑ z ∈ T, bareDegree G z) = _ at hPart
  have haJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) a)
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({a,y} : Finset (Fin 67))) (t := univ \ J)
    (f := fun z => bareContacts G J z - 2)
    (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
        . exact mem_sdiff.mpr ⟨mem_univ _, haJ⟩
        . exact mem_sdiff.mpr ⟨mem_univ _, hyJ⟩)
    (by intros; omega)
  simp [Ne.symm hya] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ z ∈ J, bareDegree G z) = effective G J + _ at hRaw
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  change T.card = 6 at hWidth
  omega

#print axioms rank_twelve_no_eight_a_terminal_ten_and_eight_no_extra_excess
end Erdos151.Order67
