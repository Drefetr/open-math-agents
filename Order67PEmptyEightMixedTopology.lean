import Order67PEmptyEightMixedGrade

/-! A mixed ordinary edge forces a mixed bare edge. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_ordinary_mixed_forces_bare_mixed
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 8)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    ∃ x ∈ H.filter (fun y => spokes G H y = 8),
      ∃ y ∈ H \ H.filter (fun y => spokes G H y = 8), Bare G x y := by
  by_contra hNoEx
  let U := H.filter (fun y => spokes G H y = 8)
  let X := H \ U
  have hUcard : U.card = 8 := hCount
  have hXsub : X ⊆ H := sdiff_subset
  have hXcard : X.card = 5 := by
    have h := card_sdiff_of_subset (filter_subset _ _ : U ⊆ H)
    rw [hH,hUcard] at h
    exact h
  have hGrade := noP_eight_mixed_grade_caps hG hNo14 hH hLow hSpokes
    hAlpha hP hCount hu hu8 hv hv8 huv
  obtain ⟨hMax,hSeven⟩ := hGrade
  have hNoBare : ∀ x ∈ U, ∀ y ∈ X, ¬ Bare G x y := by
    intro x hx y hy hxy
    exact hNoEx ⟨x,hx,y,hy,hxy⟩
  have hMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G u)) : ¬ G.Adj v x := by
    have hux := (mem_filter.mp hx).2
    intro hvx
    exact hux.2 ⟨v,huv.symm,hvx⟩
  obtain ⟨J,hJ,hLocal,hvJ,huJ,h12,hWidth,hr,hSlack⟩ :=
    noP_eight_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hv hMiss
  let S := J ∩ H
  let A := J ∩ X
  let Y := X \ J
  let k := (J ∩ U).card
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let E := bareRemainingExcess G H J u
  let D := ∑ y ∈ (H \ J).erase u,
    (2 - bareContacts G S y - (if y ∈ U then 1 else 0))
  change δ + E + D + 10 ≤ 2 * k at hSlack
  have hS : S.card = 7 := by omega
  have hSU : S ∩ U = J ∩ U := by
    ext z
    simp only [S,U,mem_inter,mem_filter]
    tauto
  have hPartS := card_sdiff_add_card_inter S U
  rw [hSU] at hPartS
  have hSA : S \ U = A := by
    ext z
    simp only [S,A,X,mem_inter,mem_sdiff]
    tauto
  rw [hSA] at hPartS
  have hAcard : A.card + k = 7 := by change A.card + k = S.card at hPartS; omega
  have hPartX := card_sdiff_add_card_inter X J
  rw [inter_comm X J] at hPartX
  have hYcard : Y.card + A.card = 5 := by
    change Y.card + A.card = X.card at hPartX
    rw [hXcard] at hPartX
    exact hPartX
  have hYsub : Y ⊆ (H \ J).erase u := by
    intro y hy
    obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
    apply mem_erase.mpr
    refine ⟨?_,mem_sdiff.mpr ⟨hXsub hyX,hyJ⟩⟩
    intro heq
    subst y
    exact (mem_sdiff.mp hyX).2 (mem_filter.mpr ⟨hu,hu8⟩)
  have hContacts (y : Fin 67) (hy : y ∈ Y) :
      bareContacts G S y = bareContacts G A y := by
    have hyX := (mem_sdiff.mp hy).1
    have hyU : y ∉ U := (mem_sdiff.mp hyX).2
    change (S.filter (Bare G y)).card = (A.filter (Bare G y)).card
    congr 1
    ext z
    simp only [mem_filter]
    constructor
    · rintro ⟨hzS,hzy⟩
      have hzH := (mem_inter.mp hzS).2
      by_cases hzU : z ∈ U
      · have hRev : Bare G z y := ⟨hzy.1.symm,by
          rintro ⟨w,hwz,hwy⟩
          exact hzy.2 ⟨w,hwy,hwz⟩⟩
        exact False.elim (hNoBare z hzU y hyX hRev)
      · exact ⟨mem_inter.mpr ⟨(mem_inter.mp hzS).1,mem_sdiff.mpr ⟨hzH,hzU⟩⟩,hzy⟩
    · rintro ⟨hzA,hzy⟩
      exact ⟨mem_inter.mpr ⟨(mem_inter.mp hzA).1,hXsub (mem_inter.mp hzA).2⟩,hzy⟩
  have hShortY :
      (∑ y ∈ Y, (2 - bareContacts G S y)) ≤ 2 * k - 10 := by
    have hSub := sum_le_sum_of_subset_of_nonneg hYsub
      (f := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0))
      (fun _ _ _ => Nat.zero_le _)
    have hD : D ≤ 2 * k - 10 := by omega
    have hEq (y : Fin 67) (hy : y ∈ Y) :
        2 - bareContacts G S y =
          2 - bareContacts G S y - (if y ∈ U then 1 else 0) := by
      have hyU : y ∉ U := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
      simp [hyU]
    have hSumEq := sum_congr rfl hEq
    calc
      _ = ∑ y ∈ Y, (2 - bareContacts G S y - (if y ∈ U then 1 else 0)) := hSumEq
      _ ≤ D := hSub
      _ ≤ 2 * k - 10 := hD
  have hShortCross : 2 * Y.card ≤
      (∑ y ∈ Y, bareContacts G S y) + (∑ y ∈ Y, (2 - bareContacts G S y)) := by
    have hEach (y : Fin 67) (hy : y ∈ Y) :
        2 ≤ bareContacts G S y + (2 - bareContacts G S y) := by omega
    have h := sum_le_sum hEach
    rw [sum_const,smul_eq_mul,sum_add_distrib,Nat.mul_comm Y.card 2] at h
    exact h
  have hCrossEq : (∑ x ∈ A, bareContacts G Y x) =
      ∑ y ∈ Y, bareContacts G A y := sum_bareContacts_comm A Y
  have hContactSum : (∑ y ∈ Y, bareContacts G S y) =
      ∑ y ∈ Y, bareContacts G A y := by
    apply sum_congr rfl
    intro y hy
    exact hContacts y hy
  have hYsubH : Y ⊆ H := fun y hy => hXsub ((mem_sdiff.mp hy).1)
  have hIntoA : (∑ y ∈ Y, bareContacts G A y) ≤
      ∑ x ∈ A, bareContacts G H x := by
    rw [← hCrossEq]
    apply sum_le_sum
    intro x hx
    exact card_le_card (filter_subset_filter (Bare G x) hYsubH)
  have hSplit (x : Fin 67) :
      bareDegree G x = spokes G H x + bareContacts G H x := by
    have h := bareContacts_partition (G := G) (I := (univ : Finset (Fin 67)))
      (H := H) x
    rw [univ_inter] at h
    change bareContacts G (univ : Finset (Fin 67)) x =
      bareContacts G (univ \ H) x + bareContacts G H x
    exact h.symm
  have hAContacts : (∑ x ∈ A, bareContacts G H x) ≤
      ∑ x ∈ A, (bareDegree G x - spokes G H x) := by
    apply sum_le_sum
    intro x hx
    rw [hSplit x]
    omega
  have hABound : (∑ x ∈ A, (bareDegree G x - spokes G H x)) ≤
      if k = 5 then 4 else 5 := by
    by_cases hk5 : k = 5
    · have hδ : δ = 0 := by omega
      have hEach (x : Fin 67) (hx : x ∈ A) :
          bareDegree G x - spokes G H x ≤ 2 := by
        have hxX := (mem_inter.mp hx).2
        have hxH := (mem_sdiff.mp hxX).1
        have hxS : x ∈ S := mem_inter.mpr ⟨(mem_inter.mp hx).1,hxH⟩
        have hxNot8 : spokes G H x ≠ 8 := fun he => (mem_sdiff.mp hxX).2 (mem_filter.mpr ⟨hxH,he⟩)
        have hxSp : spokes G H x = 7 := by
          have hs := single_le_sum (s := S) (f := fun z => 7 - spokes G H z)
            (fun _ _ => Nat.zero_le _) hxS
          change 7 - spokes G H x ≤ δ at hs
          simp only [δ] at hs
          have hcap := hSpokes x hxH
          omega
        have hbx := hSeven x hxH (by omega)
        rw [hxSp]
        omega
      have hSum := sum_le_sum hEach
      have hCardA : A.card = 2 := by omega
      simpa [hCardA,hk5] using hSum
    · have hkRange : k ≤ 7 := by omega
      by_cases hk6 : k = 6
      · have hδ : δ ≤ 2 := by omega
        have hCardA : A.card = 1 := by omega
        obtain ⟨x,hAx⟩ := card_eq_one.mp hCardA
        have hx : x ∈ A := by rw [hAx]; simp
        have hxX := (mem_inter.mp hx).2
        have hxH := (mem_sdiff.mp hxX).1
        have hxS : x ∈ S := mem_inter.mpr ⟨(mem_inter.mp hx).1,hxH⟩
        have hs := single_le_sum (s := S) (f := fun z => 7 - spokes G H z)
          (fun _ _ => Nat.zero_le _) hxS
        change 7 - spokes G H x ≤ δ at hs
        simp only [δ] at hs
        have hxSp : 5 ≤ spokes G H x := by omega
        have hxB := hMax x hxH
        have hSplitx := hSplit x
        have hEach : bareDegree G x - spokes G H x ≤ 5 := by omega
        have hSum : (∑ z ∈ A, (bareDegree G z - spokes G H z)) ≤ ∑ z ∈ A, (5 : ℕ) :=
          sum_le_sum (fun z hz => by
            have hzx : z = x := by simpa [hAx] using hz
            subst z
            exact hEach)
        simpa [hCardA,hk6] using hSum
      · have hk7 : k = 7 := by omega
        have hCardA : A.card = 0 := by omega
        have : A = ∅ := card_eq_zero.mp hCardA
        simp [this]
  have hBound : (∑ y ∈ Y, bareContacts G S y) ≤
      if k = 5 then 4 else 5 := hContactSum ▸ (hIntoA.trans hAContacts).trans hABound
  have hCases : k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hCases with hk5 | hk6 | hk7
  · have hYsize : Y.card = 3 := by omega
    have := hShortCross
    rw [hYsize] at this
    have hShort := hShortY
    rw [hk5] at hShort
    have hBound' := hBound
    simp [hk5] at hBound'
    rw [hContactSum] at this
    omega
  · have hYsize : Y.card = 4 := by omega
    have := hShortCross
    rw [hYsize] at this
    have hShort := hShortY
    rw [hk6] at hShort
    have hBound' := hBound
    simp [hk6] at hBound'
    rw [hContactSum] at this
    omega
  · have hYsize : Y.card = 5 := by omega
    have := hShortCross
    rw [hYsize] at this
    have hShort := hShortY
    rw [hk7] at hShort
    have hBound' := hBound
    simp [hk7] at hBound'
    rw [hContactSum] at this
    omega

#print axioms noP_eight_ordinary_mixed_forces_bare_mixed

/-- The terminal at each mixed leaf restricts the leaf count and the number
of bare pairs among the eight-spoke highs. -/
theorem eight_mixed_leaf_pairs_le_two
    {m : ℕ} {leaf : Fin 5 → ℕ}
    (hMixed : ∃ p, 0 < leaf p)
    (hTerminal : ∀ p, 0 < leaf p →
      (leaf p + m ≤ 2 ∨ ∃ q, leaf p + leaf q + m = 3)) :
    m ≤ 2 := by
  by_contra hm
  obtain ⟨p,hp⟩ := hMixed
  rcases hTerminal p hp with hSix | ⟨q,hFive⟩ <;> omega

set_option maxHeartbeats 1000000
/-- The integer leaf degree profiles after the pair count is known. -/
theorem eight_mixed_leaf_profile_arithmetic
    {m n0 n1 n2 : ℕ}
    (hm : m ≤ 2) (hCenters : n0 + n1 + n2 = 5)
    (hLeaves : 2 * m + n1 + 2 * n2 = 8) :
    (m = 0 ∧ ((n0 = 1 ∧ n1 = 0 ∧ n2 = 4) ∨ (n0 = 0 ∧ n1 = 2 ∧ n2 = 3))) ∨
    (m = 1 ∧ ((n0 = 2 ∧ n1 = 0 ∧ n2 = 3) ∨ (n0 = 1 ∧ n1 = 2 ∧ n2 = 2) ∨
      (n0 = 0 ∧ n1 = 4 ∧ n2 = 1))) ∨
    (m = 2 ∧ ((n0 = 3 ∧ n1 = 0 ∧ n2 = 2) ∨ (n0 = 2 ∧ n1 = 2 ∧ n2 = 1) ∨
      (n0 = 1 ∧ n1 = 4 ∧ n2 = 0))) := by
  omega

#print axioms eight_mixed_leaf_pairs_le_two
#print axioms eight_mixed_leaf_profile_arithmetic

end Erdos151.Order67.ThirteenHighThirteen
