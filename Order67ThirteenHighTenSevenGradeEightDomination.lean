import Order67ThirteenHighTenSevenGradeNineSpoke
import Order67ThirteenHighTenLowPureNine

/-!
# Thirteen highs at independence ten: the `(7,8)` bare neighbourhood dominates

Extracted from `thirteen_ten_seven_spoke_grade_eight_pure`.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes swap_two
  ordinaryContacts fiber_card_le_two four_clique_absurd)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_seven_spoke_grade_eight_dominates
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v : Fin 67} (_hv : v ∈ H) (hc : spokes G H v = 7) (hb : bareDegree G v = 8) :
    ∀ x ∉ univ.filter (Bare G v), ∃ a ∈ univ.filter (Bare G v), G.Adj x a := by
  classical
  let A := univ.filter (Bare G v)
  have hA8 : A.card = 8 := by simpa [A, bareDegree] using hb
  have hAind : G.IsIndepSet A := by
    intro p hp q hq hpq hAdj
    exact (mem_filter.mp hp).2.2 ⟨q, (mem_filter.mp hq).2.1.symm, hAdj.symm⟩
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hAH1 : (A ∩ H).card ≤ 1 := by
    have hsplit := bare_grade_spoke_split (G := G) (H := H) v
    have hbc : bareContacts G H v = 1 := by omega
    have hEq : A ∩ H = H.filter (Bare G v) := by
      ext y
      simp only [A, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    rw [hEq]
    simpa [bareContacts] using hbc.le
  intro x hxA
  by_contra hmiss
  push Not at hmiss
  have hvx : v ≠ x := by
    intro h
    obtain ⟨a, ha⟩ := card_pos.mp (by rw [hA8]; omega)
    exact hmiss a ha (h ▸ (mem_filter.mp ha).2.1)
  have hvJ : v ∉ insert x A := by
    intro h
    rcases mem_insert.mp h with rfl | h
    exacts [hvx rfl, hvA h]
  have hJ : G.IsIndepSet (insert x A : Finset (Fin 67)) :=
    indep_insert_of_misses hAind hmiss
  have hJ9 : (insert x A).card = 9 := by rw [card_insert_of_notMem hxA, hA8]
  have hKeep : 8 ≤ bareContacts G (insert x A) v := by
    have hsub : A ⊆ (insert x A).filter (Bare G v) := fun a ha =>
      mem_filter.mpr ⟨mem_insert_of_mem ha, (mem_filter.mp ha).2⟩
    have := card_le_card hsub
    change 8 ≤ ((insert x A).filter (Bare G v)).card
    omega
  have hWidthJ : ((insert x A) ∩ H).card ≤ 2 := by
    have hsub : (insert x A) ∩ H ⊆ insert x (A ∩ H) := by
      intro y hy
      obtain ⟨hyJ, hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyJ with rfl | hyA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hyA, hyH⟩)
    have hle := card_insert_le x (A ∩ H)
    have := card_le_card hsub
    omega
  have hBJ : (∑ y ∈ insert x A, bareDegree G y) ≤ 53 := by
    have hHighSum : (∑ y ∈ (insert x A) ∩ H, bareDegree G y) ≤
        9 * ((insert x A) ∩ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := (insert x A) ∩ H) (fun y hy => hB y (mem_inter.mp hy).2)
    have hLowSum : (∑ y ∈ (insert x A) \ H, bareDegree G y) ≤
        5 * ((insert x A) \ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := (insert x A) \ H) (fun y hy => hLow y (mem_sdiff.mp hy).2)
    have hCut := sum_sdiff (f := bareDegree G)
      (show (insert x A) ∩ H ⊆ insert x A from inter_subset_left)
    rw [sdiff_inter_self_left] at hCut
    have hcard : ((insert x A) \ H).card + ((insert x A) ∩ H).card = 9 := by
      rw [card_sdiff_add_card_inter]; exact hJ9
    omega
  have hNonlocal : ¬ OrdinaryLocal G (insert x A) := by
    intro hLoc
    have hFloor := effective_floor_at_local_nine hG hNo14 hJ hLoc hJ9
    have hSumEqJ : effective G (insert x A) +
        (∑ z ∈ univ \ (insert x A), (bareContacts G (insert x A) z - 2)) =
        ∑ y ∈ insert x A, bareDegree G y := by
      have hRaw := bareDegree_sum_eq_effective_add_excess hJ
      change (∑ y ∈ insert x A, bareDegree G y) = effective G (insert x A) +
        ∑ z ∈ univ \ (insert x A), (bareContacts G (insert x A) z - 2) at hRaw
      exact hRaw.symm
    have hCharge := single_le_sum (s := univ \ (insert x A))
      (f := fun z => bareContacts G (insert x A) z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvJ⟩)
    have hexJ : 6 ≤ ∑ z ∈ univ \ (insert x A), (bareContacts G (insert x A) z - 2) := by
      omega
    have hEffJ : effective G (insert x A) ≤ 47 := by omega
    have h52 : 52 ≤ 47 := le_trans hFloor hEffJ
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hNonlocal
  have hK10 : K.card = 10 := by rw [hStep.size, hJ9]
  have hKlocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloorK := effective_floor_at_local_ten hG hNo14 hK hKlocal hK10
  have hWidthK : (K ∩ H).card ≤ 4 := by
    have := AtMostFiveHigh.step_high_bound (H := H) hStep
    omega
  have hKeepK : 7 ≤ bareContacts G K v := by
    have hsub2 : A \ K ⊆ (insert x A) \ K := by
      intro y hy
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩
    have hlost : (A \ K).card ≤ 1 := (card_le_card hsub2).trans hStep.lost
    have hpart := card_sdiff_add_card_inter A K
    have hinter : (A ∩ K).card ≤ (K.filter (Bare G v)).card := by
      apply card_le_card
      intro y hy
      exact mem_filter.mpr ⟨(mem_inter.mp hy).2, (mem_filter.mp (mem_inter.mp hy).1).2⟩
    rw [hA8] at hpart
    change 7 ≤ (K.filter (Bare G v)).card
    omega
  have hBK : (∑ y ∈ K, bareDegree G y) ≤ 66 := by
    have hHighSum : (∑ y ∈ K ∩ H, bareDegree G y) ≤ 9 * (K ∩ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := K ∩ H) (fun y hy => hB y (mem_inter.mp hy).2)
    have hLowSum : (∑ y ∈ K \ H, bareDegree G y) ≤ 5 * (K \ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := K \ H) (fun y hy => hLow y (mem_sdiff.mp hy).2)
    have hCut := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
    rw [sdiff_inter_self_left] at hCut
    have hcardK : (K \ H).card + (K ∩ H).card = 10 := by
      rw [card_sdiff_add_card_inter]; exact hK10
    omega
  have huK : v ∉ K := by
    intro hvK
    have hpos : 0 < (K.filter (Bare G v)).card := by
      simpa [bareContacts] using (show 0 < bareContacts G K v by omega)
    obtain ⟨c, hc'⟩ := card_pos.mp hpos
    exact hK hvK (mem_filter.mp hc').1 (mem_filter.mp hc').2.1.ne (mem_filter.mp hc').2.1
  have hEffK : effective G K ≤ 61 := by
    have hSumEqK : effective G K + (∑ z ∈ univ \ K, (bareContacts G K z - 2)) =
        ∑ y ∈ K, bareDegree G y := by
      have hRaw := bareDegree_sum_eq_effective_add_excess hK
      change (∑ y ∈ K, bareDegree G y) = effective G K +
        ∑ z ∈ univ \ K, (bareContacts G K z - 2) at hRaw
      exact hRaw.symm
    have hCharge := single_le_sum (s := univ \ K) (f := fun z => bareContacts G K z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huK⟩)
    have hexK : 5 ≤ ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by omega
    omega
  have h63 : 63 ≤ 61 := le_trans hFloorK hEffK
  omega
#print axioms thirteen_ten_seven_spoke_grade_eight_dominates

end

end Erdos151.Order67.ElevenHighThirteen