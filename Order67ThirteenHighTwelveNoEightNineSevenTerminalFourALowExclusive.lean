import Order67ThirteenHighTwelveNoEightNineSevenTerminalFourASaturation

/-! ⟩etained low spokes in a four-A terminal belong to no other high row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_no_eight_nine_seven_terminal_four_a_low_exclusive
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v l y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hvH : v ∈ H) (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hRet : 5 ≤ bareContacts G (J \ H) v)
    (hTotal : 7 ≤ bareContacts G J v)
    (hFour : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 4)
    (hlJ : l ∈ J) (hlLow : l ∉ H) (hvl : Bare G v l)
    (hyH : y ∈ H) (hyv : y ≠ v) : ¬ Bare G y l := by
  intro hyl
  have hSat := rank_twelve_no_eight_nine_seven_terminal_four_a_saturated c hH hAlpha hSpokes
    hvH hJ hLocal hJ11 hWidth hRet hTotal hFour
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  by_cases hyJ : y ∈ J
  . have hylNe : y ≠ l := fun he => hlLow (he ▸ hyH)
    exact (hJ hyJ hlJ hylNe) hyl.1
  . have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ z ∈ J, bareDegree G z) = effective G J + _ at hRaw
    have hExPair := sum_le_sum_of_subset_of_nonneg (s := ({v,y} : Finset (Fin 67))) (t := univ \ J)
      (f := fun z => bareContacts G J z - 2)
      (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
    simp [Ne.symm hyv] at hExPair
    have hyTotal : bareContacts G J y ≤ 2 := by
      have hRawEq := hSat.2.1
      have hvTotal := hSat.2.2.2.1
      omega
    have hyHigh := hSat.2.2.2.2 y (mem_sdiff.mpr ⟨ hyH, hyJ ⟩) hyv
    let X := (J ∩ H).filter (Bare G y)
    have hX2 : X.card = 2 := hyHigh
    have hlNot : l ∉ X := by
      intro hlX
      exact hlLow (mem_inter.mp (mem_filter.mp hlX).1).2
    have hSub : insert l X ⊆ J.filter (Bare G y) := by
      intro z hz
      simp only [mem_insert] at hz
      rcases hz with rfl | hz
      . exact mem_filter.mpr ⟨ hlJ, hyl ⟩
      . have hzX := mem_filter.mp hz
        exact mem_filter.mpr ⟨ (mem_inter.mp hzX.1).1, hzX.2 ⟩
    have hc := card_le_card hSub
    rw [card_insert_of_notMem hlNot, hX2] at hc
    change 3 ≤ bareContacts G J y at hc
    omega

#print axioms rank_twelve_no_eight_nine_seven_terminal_four_a_low_exclusive
end Erdos151.Order67
