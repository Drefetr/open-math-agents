import Order67ThirteenHighTwelveNoEightNoPAImpossible

/-! Retained exclusive low bound in rank-twelve A terminals. -/
namespace Erdos151.Order67
open Finset SimpleGraph
variable {n : Nat} {G : SimpleGraph (Fin n)}

theorem rank_twelve_no_eight_exclusive_budget_of_marked_eleven (deficitBound : ℕ)
    {I H : Finset (Fin n)} {mark : Fin n}
    (hI : G.IsIndepSet I) (hICard : I.card = 11)
    (hHCard : H.card = 13) (hMark : mark ∈ H)
    (hOld : ∀ l ∈ I \ H, Bare G mark l)
    (hLow : ∀ l ∈ I \ H, bareDegree G l ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 7)
    (hDeficit : deficitBound ≤ ∑ x ∈ I ∩ H, (7 - bareContacts G (univ \ H) x))
    (hFloor : 74 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2) :
    2 * (I \ H).card + deficitBound ≤
      7 + ((I \ H).filter (fun l => bareContacts G H l = 1)).card := by
  classical
  let L := I \ H
  let S := I ∩ H
  let Y := H \ I
  have hLCard : L.card + S.card = 11 := by
    have hSize := card_sdiff_add_card_inter I H
    change L.card + S.card = I.card at hSize
    exact hSize.trans hICard
  have hYCard : Y.card + S.card = 13 := by
    have hSize := card_sdiff_add_card_inter H I
    rw [inter_comm H I] at hSize
    change Y.card + S.card = H.card at hSize
    exact hSize.trans hHCard
  have hSpokeSum :
      (∑ x ∈ S, bareContacts G (univ \ H) x) +
        ∑ x ∈ S, (7 - bareContacts G (univ \ H) x) = 7 * S.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, (7 : ℕ) := sum_congr rfl fun x hx => by
        have := hSpokes x hx
        omega
      _ = 7 * S.card := by simp [Nat.mul_comm]
  have hBudget := effective_sum_add_low_contacts_to_highs_le (G := G) hI hLow
  change (∑ y ∈ univ \ I, min (bareContacts G I y) 2) +
      ∑ y ∈ Y, bareContacts G L y ≤
    5 * L.card + (∑ x ∈ S, bareContacts G (univ \ H) x) + 2 * Y.card at hBudget
  have hDeficit' : deficitBound ≤ ∑ x ∈ S, (7 - bareContacts G (univ \ H) x) := hDeficit
  have hTotal : deficitBound + (∑ l ∈ L, bareContacts G H l) ≤ 7 := by
    have hAll : (∑ y ∈ Y, bareContacts G L y) = ∑ y ∈ H, bareContacts G L y := by
      apply sum_subset sdiff_subset
      intro y hy hyOut
      have hyI : y ∈ I := by
        by_contra h
        exact hyOut (mem_sdiff.mpr ⟨hy, h⟩)
      unfold bareContacts
      rw [card_eq_zero, filter_eq_empty_iff]
      intro l hl hBare
      exact hI hyI (mem_sdiff.mp hl).1 hBare.1.ne hBare.1
    rw [sum_bareContacts_comm, ← hAll]
    omega
  let oneContact (l : Fin n) := bareContacts G H l = 1
  have hPointwise (l : Fin n) (hl : l ∈ L) :
      1 + (if oneContact l then 0 else 1) ≤ bareContacts G H l := by
    have hBare := hOld l hl
    have hPositive : 0 < bareContacts G H l := by
      exact card_pos.mpr ⟨mark, mem_filter.mpr
        ⟨hMark, ⟨hBare.1.symm, fun ⟨w, hwl, hwm⟩ => hBare.2 ⟨w, hwm, hwl⟩⟩⟩⟩
    by_cases h : oneContact l
    · simpa only [if_pos h, add_zero] using (Nat.succ_le_of_lt hPositive)
    · have hNot : bareContacts G H l ≠ 1 := h
      simp only [h, if_false]
      omega
  have hCount : deficitBound + (L.card + (L.filter fun l => ¬ oneContact l).card) ≤ 7 := by
    have hSum := (Nat.add_le_add_left (sum_le_sum (s := L) hPointwise) deficitBound).trans hTotal
    have hIndicators : (∑ l ∈ L, if oneContact l then (0 : ℕ) else 1) =
        (L.filter fun l => ¬ oneContact l).card := by
      calc
        _ = ∑ l ∈ L, if ¬ oneContact l then (1 : ℕ) else 0 :=
          sum_congr rfl fun l _ => by by_cases h : oneContact l <;> simp [h]
        _ = ∑ _l ∈ L.filter (fun l => ¬ oneContact l), (1 : ℕ) := by rw [sum_filter]
        _ = _ := by simp
    rwa [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hIndicators] at hSum
  have hSplit := card_filter_add_card_filter_not (s := L) oneContact
  change 2 * L.card + deficitBound ≤ 7 + (L.filter oneContact).card
  omega

theorem rank_twelve_no_eight_exclusive_of_marked_eleven (deficitBound : ℕ)
    {I H : Finset (Fin n)} {mark : Fin n}
    (hI : G.IsIndepSet I) (hICard : I.card = 11) (hHighCard : (I ∩ H).card = 6)
    (hHCard : H.card = 13) (hMark : mark ∈ H)
    (hOld : ∀ l ∈ I \ H, Bare G mark l)
    (hLow : ∀ l ∈ I \ H, bareDegree G l ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 7)
    (hDeficit : deficitBound ≤ ∑ x ∈ I ∩ H, (7 - bareContacts G (univ \ H) x))
    (hFloor : 74 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2) :
    3 + deficitBound ≤ ((I \ H).filter (fun l => bareContacts G H l = 1)).card := by
  have hCard := card_sdiff_add_card_inter I H
  have h := rank_twelve_no_eight_exclusive_budget_of_marked_eleven deficitBound hI hICard
    hHCard hMark hOld hLow hSpokes hDeficit hFloor
  omega


#print axioms rank_twelve_no_eight_exclusive_of_marked_eleven
#print axioms rank_twelve_no_eight_exclusive_budget_of_marked_eleven

open Classical in
theorem rank_twelve_no_eight_exclusive_of_eleven_retaining_four
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67} (d : ℕ)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hpH : p ∈ H)
    (hSp : ∀ v ∈ H, ElevenHighThirteen.spokes G H v ≤ 7)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hJ7 : (J ∩ H).card = 7) (hRet : 4 ≤ bareContacts G (J \ H) p)
    (hDef : d ≤ ∑ v ∈ J ∩ H, (7 - ElevenHighThirteen.spokes G H v)) :
    1 + d ≤ (TwelveHighUpper.exclusiveLows G H p).card := by
  have hLow4 : (J \ H).card = 4 := by
    have h := card_sdiff_add_card_inter J H
    omega
  have hOld (l : Fin 67) (hl : l ∈ J \ H) : Bare G p l := by
    have he : (J \ H).filter (Bare G p) = J \ H := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      change (J \ H).card ≤ bareContacts G (J \ H) p
      omega
    exact (mem_filter.mp (he.symm ▸ hl)).2
  have hf : 74 ≤ ElevenHighThirteen.effective G J :=
    effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
  have hBudget := rank_twelve_no_eight_exclusive_budget_of_marked_eleven d hJ hJ11 hH hpH
    hOld (fun l hl => ctx.lowGrade l (mem_sdiff.mp hl).2)
    (fun v hv => hSp v (mem_inter.mp hv).2) hDef hf
  have hSub : ((J \ H).filter (fun l => bareContacts G H l = 1)) ⊆
      TwelveHighUpper.exclusiveLows G H p := by
    have symm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
      ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩
    intro l hl
    obtain ⟨hlJ, hOne⟩ := mem_filter.mp hl
    have hpl := hOld l hlJ
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hlJ).2⟩, hpl, ?_⟩
    intro y hyH hyl
    have hpF : p ∈ H.filter (Bare G l) := mem_filter.mpr ⟨hpH, symm hpl⟩
    have hyF : y ∈ H.filter (Bare G l) := mem_filter.mpr ⟨hyH, symm hyl⟩
    exact card_le_one.mp (by change bareContacts G H l ≤ 1; omega) y hyF p hpF
  have := card_le_card hSub
  omega

#print axioms rank_twelve_no_eight_exclusive_of_eleven_retaining_four
end Erdos151.Order67
