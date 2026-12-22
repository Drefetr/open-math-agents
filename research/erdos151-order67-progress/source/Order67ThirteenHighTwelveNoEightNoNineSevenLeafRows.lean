import Order67ThirteenHighTwelveNoEightNoNineSevenNear

/-! A maximum twelve-set retaining two low spokes exhausts the rank-twelve budget. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_no_eight_no_nine_seven_leaf_row
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ w ∈ H, spokes G H w ≤ 7)
    (hNoA : ∀ w ∈ H, spokes G H w = 7 → bareDegree G w ≤ 8)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card ≤ 8) (hRet : 2 ≤ bareContacts G (I \ H) v) :
    (I ∩ H).card = 8 ∧
    (∀ w ∈ I ∩ H, bareDegree G w = 8 ∧ spokes G H w = 7) ∧
    bareContacts G (I ∩ H) v = 0 ∧
    ∀ w ∈ (H \ I).erase v, bareContacts G (I ∩ H) w = 2 := by
  let S := I ∩ H
  change S.card ≤ 8 at hWidth
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega :
    0 < bareContacts G (I \ H) v)
  have hvOut : v ∈ H \ I := mem_sdiff.mpr ⟨hvH, hvI⟩
  have hf : 84 ≤ effective G I := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
    (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hShare := thirteen_high_twelve_marked_deficit_budget ctx hH hAlpha hSp hI hI12 hvOut
  change bareContacts G (I \ H) v + (∑ w ∈ S, (7 - spokes G H w)) ≤ 2 at hShare
  have hAllSeven (w : Fin 67) (hw : w ∈ S) : spokes G H w = 7 := by
    have h := single_le_sum (s := S) (f := fun w => 7 - spokes G H w) (fun _ _ => Nat.zero_le _) hw
    have := hSp w (mem_inter.mp hw).2
    omega
  have hHigh (w : Fin 67) (hw : w ∈ S) : bareDegree G w ≤ 8 :=
    hNoA w (mem_inter.mp hw).2 (hAllSeven w hw)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hRaw
  have hUpper := independent_bare_sum_high_low_cap ctx.lowGrade (I := I) (r := 8) hHigh
  have hWidthSplit : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  change (∑ w ∈ I, bareDegree G w) ≤ 5 * (I \ H).card + 8 * S.card at hUpper
  have hCard : S.card = 8 := by omega
  have hExZero : (∑ w ∈ univ \ I, (bareContacts G I w - 2)) = 0 := by omega
  have hCap (w : Fin 67) (hwI : w ∉ I) : bareContacts G I w ≤ 2 := by
    have h := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hwI⟩)
    omega
  have hZero : bareContacts G (I ∩ H) v = 0 := by
    have hPart := bareContacts_partition (G := G) (I := I) (H := H) v
    have hTop := hCap v hvI
    omega
  refine ⟨hCard, ?_, hZero, ?_⟩
  · intro w hw
    refine ⟨?_, hAllSeven w hw⟩
    have hl := hHigh w hw
    have hRest := sum_le_sum (s := S.erase w) (fun a ha => hHigh a (mem_of_mem_erase ha))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hw, hCard] at hRest
    have hSplit := sum_erase_add S (bareDegree G) hw
    have hLow := sum_le_sum (s := I \ H) (fun a ha => ctx.lowGrade a (mem_sdiff.mp ha).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hPart := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
    change (∑ a ∈ I \ (I ∩ H), bareDegree G a) + (∑ a ∈ S, bareDegree G a) = _ at hPart
    rw [sdiff_inter_self_left] at hPart
    omega
  · intro w hw
    have hwI := (mem_sdiff.mp (mem_of_mem_erase hw)).2
    have hPart := bareContacts_partition (G := G) (I := I) (H := H) w
    change _ + bareContacts G S w = _ at hPart
    have hHi := hCap w hwI
    have hDef : ManyHigh.spokeDeficit G H I = S.card := by
      unfold ManyHigh.spokeDeficit
      change (∑ w ∈ S, (8 - spokes G H w)) = S.card
      calc
        _ = ∑ _w ∈ S, (1 : ℕ) := sum_congr rfl (by intro w hw; rw [hAllSeven w hw])
        _ = _ := by simp
    have hMarked := ctx.marked_budget hI hvOut
    rw [hDef, hI12, hH, hCard] at hMarked
    have hShort := single_le_sum (s := (H \ I).erase v) (f := fun w => 2 - bareContacts G S w)
      (fun _ _ => Nat.zero_le _) hw
    change 2 - bareContacts G S w ≤ ManyHigh.markedShortage G H I v at hShort
    change bareContacts G S w = 2
    omega

#print axioms rank_twelve_no_eight_no_nine_seven_leaf_row

open Classical in
theorem rank_twelve_no_eight_no_nine_seven_leaf_maximum
    {G : SimpleGraph (Fin 67)} {H B : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ w ∈ H, spokes G H w ≤ 7) (hB : ∀ w ∈ H, bareDegree G w ≤ 9)
    (hNoA : ∀ w ∈ H, spokes G H w = 7 → bareDegree G w ≤ 8)
    (hvH : v ∈ H) (hv7 : spokes G H v = 7)
    (hInd : G.IsIndepSet B) (hNonlocal : ¬ OrdinaryLocal G B) (hB8 : B.card = 8)
    (hWidth : (B ∩ H).card = 0) (hRet : 6 ≤ bareContacts G (B \ H) v) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 12 ∧
      (I ∩ H).card ≤ 8 ∧ 2 ≤ bareContacts G (I \ H) v := by
  have hStepData {I K : Finset (Fin 67)} (s : OrdinaryEnlargementStep G I K) :
      K.card = I.card + 1 ∧ (K ∩ H).card ≤ (I ∩ H).card + 2 ∧
        bareContacts G (I \ H) v ≤ bareContacts G (K \ H) v + 1 := by
    have hWidth := enlargement_chain_high_count (H := H)
      (EnlargementChain.step s.size s.lost (.refl K))
    have hRet := low_contacts_drop_at_most_one (H := H) v s
    exact ⟨s.size, by omega, by omega⟩
  let hLocalBad := fun {I : Finset (Fin 67)} =>
    rank_twelve_no_eight_no_nine_seven_local_near_impossible (J := I)
      ctx hH hAlpha hSp hB hNoA hvH hv7
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hInd hNonlocal
  obtain ⟨hI9, hIWidth, hIRet⟩ := hStepData hStep
  have hINonlocal : ¬ OrdinaryLocal G I :=
    fun h => hLocalBad hI h (Or.inl ⟨by omega, by omega, by omega⟩)
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hINonlocal
  obtain ⟨hJ10, hJWidth, hJRet⟩ := hStepData hStep
  have hJNonlocal : ¬ OrdinaryLocal G J :=
    fun h => hLocalBad hJ h (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hJNonlocal
  obtain ⟨hK11, hKWidth, hKRet⟩ := hStepData hStep
  have hKNonlocal : ¬ OrdinaryLocal G K :=
    fun h => hLocalBad hK h (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
  obtain ⟨L, hL, hStep⟩ := exists_ordinary_enlargement_step hK hKNonlocal
  obtain ⟨hL12, hLWidth, hLRet⟩ := hStepData hStep
  exact ⟨L, hL, by omega, by omega, by omega⟩

#print axioms rank_twelve_no_eight_no_nine_seven_leaf_maximum
end Erdos151.Order67
