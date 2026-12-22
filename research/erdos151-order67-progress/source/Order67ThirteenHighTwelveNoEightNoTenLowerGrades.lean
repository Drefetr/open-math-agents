import Order67ThirteenHighTwelveNoEightATerminalPureNoLowGrade
import Order67ThirteenHighTwelveNoEightNoNineSevenNear

/-! A terminal at a (9,7) high bounds the number of highs below grade nine. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_no_eight_no_ten_a_high_neighbor_grade_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hyH : y ∈ H) (hay : Bare G a y) : bareDegree G y = 9 := by
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal ctx hH hAlpha hSp haH ha9 ha7
  have hyJ := hKeep (show y ∈ bareRow G a ∩ H from
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hay⟩, hyH⟩)
  have hyLe := hB y hyH
  by_contra! h
  exact rank_twelve_no_eight_a_terminal_pure_no_low_grade ctx haH hJ hLocal
    hJ11 hWidth hRet hTotal (fun v hv => hB v (mem_inter.mp hv).2) hyH hyJ (by omega)

open Classical in
theorem rank_twelve_no_eight_no_ten_a_lower_grade_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) :
    let D := H.filter (fun v => bareDegree G v ≤ 8)
    D.card ≤ 3 ∧
    (2 ≤ D.card → ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card = 6 ∧ (bareRow G a ∩ H) ⊆ J ∧
      5 ≤ bareContacts G (J \ H) a ∧ 7 ≤ bareContacts G J a ∧
      let N := (J ∩ H).filter (fun v => spokes G H v ≠ 7)
      N.card = 2 ∧ (∀ v ∈ N, bareDegree G v = 9 ∧ spokes G H v = 6) ∧
      ∀ v ∈ D, ∀ w ∈ N, Bare G v w) := by
  intro D
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal ctx hH hAlpha hSp haH ha9 ha7
  let S := J ∩ H
  let N := S.filter (fun v => spokes G H v ≠ 7)
  let δ := ∑ v ∈ S, (7 - spokes G H v)
  have hPure (v : Fin 67) (hv : v ∈ S) : bareDegree G v ≤ 9 :=
    hB v (mem_inter.mp hv).2
  have hNine (v : Fin 67) (hv : v ∈ S) : bareDegree G v = 9 := by
    have hLe := hPure v hv
    by_contra! h
    obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
    exact rank_twelve_no_eight_a_terminal_pure_no_low_grade ctx haH hJ hLocal hJ11
      hWidth hRet hTotal hPure hvH hvJ (by omega)
  have haJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega :
    0 < bareContacts G (J \ H) a)
  have hDOut : D ⊆ (H \ J).erase a := by
    intro v hv
    obtain ⟨hvH, hv8⟩ := mem_filter.mp hv
    refine mem_erase.mpr ⟨fun h => by rw [h] at hv8; omega, mem_sdiff.mpr ⟨hvH, ?_⟩⟩
    intro hvJ
    have := hNine v (mem_inter.mpr ⟨hvJ, hvH⟩)
    omega
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
  have hBudget := ctx.marked_budget hJ (mem_sdiff.mpr ⟨haH, haJ⟩)
  have hDef : spokeDeficit G H J = S.card + δ := by
    unfold spokeDeficit
    change (∑ v ∈ S, (8 - spokes G H v)) = _
    calc
      _ = ∑ v ∈ S, (1 + (7 - spokes G H v)) := by
        apply sum_congr rfl
        intro v hv
        have := hSp v (mem_inter.mp hv).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp [δ]
  change effective G J + bareContacts G (J \ H) a + spokeDeficit G H J +
    markedShortage G H J a ≤ 5 * J.card + 2 * H.card + S.card at hBudget
  rw [hDef, hH, hJ11] at hBudget
  have hDShort : (∑ v ∈ D, (2 - bareContacts G S v)) ≤ markedShortage G H J a :=
    sum_le_sum_of_subset_of_nonneg hDOut (fun _ _ _ => Nat.zero_le _)
  have hNSub : N ⊆ S := filter_subset _ _
  have hNCard : N.card ≤ δ := by
    calc
      _ = ∑ _v ∈ N, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ N, (7 - spokes G H v) := by
        apply sum_le_sum
        intro v hv
        obtain ⟨hvS, hv7⟩ := mem_filter.mp hv
        have := hSp v (mem_inter.mp hvS).2
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hNSub (fun _ _ _ => Nat.zero_le _)
  have hDFilter (v : Fin 67) (hv : v ∈ D) : S.filter (Bare G v) = N.filter (Bare G v) := by
    refine Subset.antisymm ?_ (filter_subset_filter _ hNSub)
    intro w hw
    obtain ⟨hwS, hvw⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hwS, ?_⟩, hvw⟩
    intro hw7
    have hwH := (mem_inter.mp hwS).2
    obtain ⟨hvH, hv8⟩ := mem_filter.mp hv
    have hwv : Bare G w v := ⟨hvw.1.symm, fun ⟨z, hzw, hzv⟩ => hvw.2 ⟨z, hzv, hzw⟩⟩
    have := rank_twelve_no_eight_no_ten_a_high_neighbor_grade_nine ctx hH hAlpha hSp hB
      hwH (hNine w hwS) hw7 hvH hwv
    omega
  have hCrossEq : (∑ v ∈ D, bareContacts G S v) = ∑ v ∈ N, bareContacts G D v := by
    rw [← sum_bareContacts_comm D N]
    exact sum_congr rfl fun v hv => congrArg Finset.card (hDFilter v hv)
  have hSupply : (∑ v ∈ N, bareContacts G D v) ≤ 2 * N.card + δ := by
    have hLe : ∀ v ∈ N, bareContacts G D v ≤ 2 + (7 - spokes G H v) := by
      intro v hv
      have hvS := hNSub hv
      have hv9 := hNine v hvS
      have hvSp := hSp v (mem_inter.mp hvS).2
      obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) v
      have hm := card_le_card (filter_subset_filter (Bare G v) (show D ⊆ H from filter_subset _ _))
      change bareContacts G D v ≤ bareContacts G H v at hm
      omega
    have hSum := sum_le_sum hLe
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
    have hDel : (∑ v ∈ N, (7 - spokes G H v)) ≤ δ :=
      sum_le_sum_of_subset_of_nonneg hNSub (fun _ _ _ => Nat.zero_le _)
    omega
  have hNeed : 2 * D.card ≤
      (∑ v ∈ D, bareContacts G S v) + ∑ v ∈ D, (2 - bareContacts G S v) := by
    rw [← sum_add_distrib]
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := D) (f := fun _ => (2 : ℕ)) (g := fun v => bareContacts G S v + (2 - bareContacts G S v))
        (fun _ _ => by omega))
  refine ⟨by omega, fun hD2 => ?_⟩
  have hCapped (v : Fin 67) (hv : v ∈ D) : bareContacts G S v ≤ N.card := by
    change (S.filter (Bare G v)).card ≤ N.card
    rw [hDFilter v hv]
    exact card_filter_le _ _
  have hN2 : N.card = 2 := by
    have hDelta : δ ≤ 2 := by omega
    by_contra hn
    have hCost : D.card * (2 - N.card) ≤ ∑ v ∈ D, (2 - bareContacts G S v) := by
      simpa using (sum_le_sum (s := D) (f := fun _ => 2 - N.card)
        (g := fun v => 2 - bareContacts G S v) (fun v hv => Nat.sub_le_sub_left (hCapped v hv) 2))
    have hNLe : N.card ≤ 1 := by omega
    interval_cases hc : N.card <;> simp at hCost <;> omega
  have hDelta2 : δ = 2 := by omega
  refine ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal, hN2, ?_, ?_⟩
  · intro v hv
    have hvS := hNSub hv
    have hv9 := hNine v hvS
    have hSpCap := hSp v (mem_inter.mp hvS).2
    have hv7 := (mem_filter.mp hv).2
    have hOne : (N.erase v).card = 1 := by rw [card_erase_of_mem hv, hN2]
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (N.erase v).card by omega)
    have hwN := mem_of_mem_erase hw
    have hwSpCap := hSp w (mem_inter.mp (hNSub hwN)).2
    have hw7 := (mem_filter.mp hwN).2
    have hTwo := sum_le_sum_of_subset_of_nonneg (s := ({v, w} : Finset _)) (t := S)
      (f := fun t => 7 - spokes G H t)
      (insert_subset (hNSub hv) (singleton_subset_iff.mpr (hNSub hwN)))
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using (mem_erase.mp hw).1.symm), sum_singleton] at hTwo
    change (7 - spokes G H v) + (7 - spokes G H w) ≤ δ at hTwo
    exact ⟨hv9, by omega⟩
  · intro v hv w hw
    have hShort := single_le_sum (s := D) (f := fun v => 2 - bareContacts G S v)
      (fun _ _ => Nat.zero_le _) hv
    have he : N.filter (Bare G v) = N := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      rw [← hDFilter v hv, hN2]
      change 2 ≤ bareContacts G S v
      omega
    exact (mem_filter.mp (show w ∈ N.filter (Bare G v) by rw [he]; exact hw)).2

open Classical in
theorem rank_twelve_no_eight_no_ten_at_most_three_lower_grades
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) :
    (H.filter (fun v => bareDegree G v ≤ 8)).card ≤ 3 :=
  (rank_twelve_no_eight_no_ten_a_lower_grade_profile ctx hH hAlpha hSp hB haH ha9 ha7).1

#print axioms rank_twelve_no_eight_no_ten_a_high_neighbor_grade_nine
#print axioms rank_twelve_no_eight_no_ten_a_lower_grade_profile
#print axioms rank_twelve_no_eight_no_ten_at_most_three_lower_grades
end Erdos151.Order67
