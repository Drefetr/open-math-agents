import Order67ThirteenHighTwelveNoEightNineSevenLocalTenDCrossings

/-! At most one unmarked omitted high can have only one crossing. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (markedShortage)

open Classical in
theorem rank_twelve_no_eight_nine_seven_local_ten_at_most_one_single_crossing
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card = 4) (hRet : 6 ≤ bareContacts G (I \ H) v)
    (hTotal : 8 ≤ bareContacts G I v) :
    (((H \ I).erase v).filter (fun y => bareContacts G (I ∩ H) y = 1)).card ≤ 1 := by
  let O := (H \ I).erase v
  let X := O.filter (fun y => bareContacts G (I ∩ H) y = 1)
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hvO : v ∈ H \ I := mem_sdiff.mpr ⟨ hvH, hvI ⟩
  have hCard := card_sdiff_add_card_inter H I
  have hInter := card_le_card (show H ∩ I ⊆ I from inter_subset_right)
  have hOpos : O.Nonempty := by
    apply card_pos.mp
    change 0 < ((H \ I).erase v).card
    rw [card_erase_of_mem hvO]
    omega
  obtain ⟨ y, hy ⟩ := hOpos
  have hyv := ne_of_mem_erase hy
  have hyHI := mem_of_mem_erase hy
  have hBudget := rank_twelve_no_eight_nine_seven_local_ten_crossing_budget c hH hAlpha hSpokes
    hvH hI hLocal hI10 hWidth hRet hTotal (mem_sdiff.mp hyHI).1 (mem_sdiff.mp hyHI).2 hyv
  have hShort : markedShortage G H I v ≤ 1 := hBudget.2.2
  have hSum := sum_le_sum_of_subset_of_nonneg (s := X) (t := O)
    (f := fun z => 2 - bareContacts G (I ∩ H) z) (filter_subset _ _) (by intros; omega)
  have hXsum : (∑ z ∈ X, (2 - bareContacts G (I ∩ H) z)) = X.card := by
    calc
      _ = ∑ _z ∈ X, (1 : Nat) := by
        apply sum_congr rfl
        intro z hz
        have he := (mem_filter.mp hz).2
        omega
      _ = X.card := by simp
  rw [hXsum] at hSum
  change X.card ≤ 1
  change X.card ≤ markedShortage G H I v at hSum
  omega

#print axioms rank_twelve_no_eight_nine_seven_local_ten_at_most_one_single_crossing
end Erdos151.Order67
