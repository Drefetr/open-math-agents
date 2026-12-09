import Order67ThirteenHighTenSevenGradeNineSpoke
import Order67ThirteenHighTenLowPureNine

/-!
# Thirteen highs at independence ten: a `(7,8)` seven-spoke high is pure

Let `v` be a high with seven low bare spokes and bare degree eight, under a global
bare-degree bound of nine.  Then every neighbour of `v` is bare to `v`:

* low neighbours are bare by the low-purity lemma
  `ten_low_pure_of_eight_bare_of_seven_le_spokes`;
* if a high neighbour `z` were non-bare, take a common neighbour `w` of `v,z`.
  The full bare neighbourhood `A` of `v` dominates `G` (a missed vertex would
  produce a forbidden nine/ten successor retaining at least six of the seven low
  spokes).  Both `z` and `w` miss the seven low spokes, so domination forces them
  to be adjacent to the unique high bare neighbour `a` of `v`.  Then
  `{v,a,z,w}` is a `K_4`, a contradiction.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes swap_two
  ordinaryContacts fiber_card_le_two four_clique_absurd)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A `(7,8)` high is pure: every neighbour is bare. -/
theorem thirteen_ten_seven_spoke_grade_eight_pure
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v : Fin 67} (_hv : v ∈ H) (hc : spokes G H v = 7) (hb : bareDegree G v = 8) :
    ∀ z, G.Adj v z → Bare G v z := by
  classical
  have hLowPure :=
    Erdos151.Order67.ThirteenHighTen.ten_low_pure_of_eight_bare_of_seven_le_spokes
      hG hNo14 hAlpha hLow hb (by omega)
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
  -- the full bare neighbourhood dominates
  have hDom : ∀ x ∉ A, ∃ a ∈ A, G.Adj x a := by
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
  -- now rule out a non-bare high neighbour
  intro z hvz
  by_cases hzH : z ∈ H
  · by_contra hNB
    have hNB' : ∃ w, G.Adj w v ∧ G.Adj w z := by
      by_contra h
      exact hNB ⟨hvz, h⟩
    obtain ⟨w, hwv, hwz⟩ := hNB'
    have hzNotA : z ∉ A := fun h => hNB (mem_filter.mp h).2
    have hwNotA : w ∉ A := fun h =>
      (mem_filter.mp h).2.2 ⟨z, hvz.symm, hwz.symm⟩
    have hzLow : ∀ c ∈ A, c ∉ H → ¬ G.Adj z c := by
      intro c hcA hcLow hzc
      exact (mem_filter.mp hcA).2.2 ⟨z, hvz.symm, hzc⟩
    have hwLow : ∀ c ∈ A, c ∉ H → ¬ G.Adj w c := by
      intro c hcA hcLow hwc
      exact (mem_filter.mp hcA).2.2 ⟨w, hwv, hwc⟩
    obtain ⟨a, haA, hza⟩ := hDom z hzNotA
    obtain ⟨b, hbA, hwb⟩ := hDom w hwNotA
    have haH : a ∈ H := by
      by_contra haLow
      exact hzLow a haA haLow hza
    have hbH : b ∈ H := by
      by_contra hbLow
      exact hwLow b hbA hbLow hwb
    have hab : a = b := by
      by_contra hne
      have h2 : 2 ≤ (A ∩ H).card := by
        have hsub : ({a, b} : Finset (Fin 67)) ⊆ A ∩ H := by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          exacts [mem_inter.mpr ⟨haA, haH⟩, mem_inter.mpr ⟨hbA, hbH⟩]
        have hc2 : ({a, b} : Finset (Fin 67)).card = 2 := by
          rw [card_insert_of_notMem (by simpa using hne), card_singleton]
        have := card_le_card hsub
        omega
      omega
    subst hab
    exact four_clique_absurd hG hvz hwv.symm hwz.symm
      ((mem_filter.mp haA).2.1).symm hza.symm hwb.symm
  · exact hLowPure z hzH hvz

#print axioms thirteen_ten_seven_spoke_grade_eight_pure

end

end Erdos151.Order67.ElevenHighThirteen
