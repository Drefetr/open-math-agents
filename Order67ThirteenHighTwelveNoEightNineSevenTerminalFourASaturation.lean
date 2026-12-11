import Order67ThirteenHighTwelveNoEightNineSevenTerminalFourAProfile

/-! Four-A terminals saturate deficit, excess and high crossing budgets. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_no_eight_nine_seven_terminal_four_a_saturated
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hvH : v ∈ H) (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hRet : 5 ≤ bareContacts G (J \ H) v)
    (hTotal : 7 ≤ bareContacts G J v)
    (hFour : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 4) :
    (∑ z ∈ J ∩ H, (7 - spokes G H z)) = 2 ∧
    (∑ z ∈ J, bareDegree G z) = 79 ∧ bareContacts G (J \ H) v = 5 ∧ bareContacts G J v = 7 ∧
    (∀ y ∈ H \ J, y ≠ v → bareContacts G (J ∩ H) y = 2) := by
  let S := J ∩ H
  let A := S.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let Q := S \ A
  have hA4 : A.card = 4 := hFour
  obtain ⟨ x, y, hxy, hPair, hTypes ⟩ :=
    rank_twelve_no_eight_nine_seven_terminal_four_a_profile c hH hAlpha hSpokes
      hvH hJ hLocal hJ11 hWidth hRet hTotal hFour
  change Q = {x,y} at hPair
  have hPairDef : (∑ z ∈ Q, (7 - spokes G H z)) = 2 := by
    rw [hPair]
    rcases hTypes with hp | hp | hp <;> simp [hxy, hp.2.1, hp.2.2.2, hp.2.2.1] <;> omega
  have hDom := sum_le_sum_of_subset_of_nonneg (s := Q) (t := S)
    (f := fun z => 7 - spokes G H z) sdiff_subset (by intros; omega)
  have hDeltaCap := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hJ hJ11 hRet
  change (∑ z ∈ S, (7 - spokes G H z)) ≤ 2 at hDeltaCap
  have hDelta : (∑ z ∈ S, (7 - spokes G H z)) = 2 := by omega
  have hAsum : (∑ z ∈ A, bareDegree G z) = 36 := by
    calc
      _ = ∑ _z ∈ A, (9 : Nat) := sum_congr rfl (fun z hz => (mem_filter.mp hz).2.1)
      _ = 36 := by simp [hA4]
  have hQsum : (∑ z ∈ Q, bareDegree G z) = 18 := by
    rw [hPair]
    rcases hTypes with hp | hp | hp <;> simp [hxy, hp.1, hp.2.2.1] <;> omega
  have hHighPart := sum_sdiff (f := bareDegree G) (show A ⊆ S from filter_subset _ _)
  change (∑ z ∈ Q, bareDegree G z) + (∑ z ∈ A, bareDegree G z) = ∑ z ∈ S, bareDegree G z at hHighPart
  have hLow := sum_le_sum (s := J \ H) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hCards
  have hPart := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ z ∈ J \ H, bareDegree G z) + (∑ z ∈ S, bareDegree G z) = _ at hPart
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hEx := single_le_sum (s := univ \ J) (f := fun z => bareContacts G J z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hvJ ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ z ∈ J, bareDegree G z) = effective G J + _ at hRaw
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  change S.card = 6 at hWidth
  have hRawEq : (∑ z ∈ J, bareDegree G z) = 79 := by omega
  have hRetEq : bareContacts G (J \ H) v = 5 := by
    have hc := card_le_card (filter_subset (Bare G v) (J \ H))
    change bareContacts G (J \ H) v ≤ (J \ H).card at hc
    omega
  have hTotalEq : bareContacts G J v = 7 := by omega
  have hBudget := c.marked_budget hJ (mem_sdiff.mpr ⟨ hvH, hvJ ⟩)
  change effective G J + bareContacts G (J \ H) v + spokeDeficit G H J + markedShortage G H J v ≤
    5 * J.card + 2 * H.card + S.card at hBudget
  have hDef : spokeDeficit G H J = S.card + ∑ z ∈ S, (7 - spokes G H z) := by
    unfold spokeDeficit
    change (∑ z ∈ S, (8 - spokes G H z)) = _
    calc
      _ = ∑ z ∈ S, (1 + (7 - spokes G H z)) := by
        apply sum_congr rfl
        intro z hz
        have hs := hSpokes z (mem_inter.mp hz).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hDef, hJ11, hH, hDelta, hRetEq] at hBudget
  have hShort : markedShortage G H J v = 0 := by omega
  refine ⟨ hDelta, hRawEq, hRetEq, hTotalEq, ?_ ⟩
  intro y hy hyv
  have hyH := (mem_sdiff.mp hy).1
  have hyJ := (mem_sdiff.mp hy).2
  have hTerm := single_le_sum (s := (H \ J).erase v) (f := fun z => 2 - bareContacts G S z)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ hyv, hy ⟩)
  change 2 - bareContacts G S y ≤ markedShortage G H J v at hTerm
  rw [hShort] at hTerm
  have hExPair := sum_le_sum_of_subset_of_nonneg (s := ({v,y} : Finset (Fin 67))) (t := univ \ J)
    (f := fun z => bareContacts G J z - 2)
    (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
  simp [Ne.symm hyv] at hExPair
  have hSub := card_le_card (filter_subset_filter (Bare G y) (show S ⊆ J from inter_subset_left))
  change bareContacts G S y ≤ bareContacts G J y at hSub
  change bareContacts G S y = 2
  omega

#print axioms rank_twelve_no_eight_nine_seven_terminal_four_a_saturated
end Erdos151.Order67
