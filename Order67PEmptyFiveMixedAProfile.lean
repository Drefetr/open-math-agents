import Order67PEmptyFiveMixedMatching
import Order67PEmptyFiveTenSevenTerminal

/-! Exceptional-hub input forces an exact center profile at every A-terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical

/-- If there are at least two degree-eight eight-spoke hubs, any grade-(10,7)
center terminal selects four U and three X, exactly one chosen U is exceptional,
and all selected X have grade ten and seven spokes. -/
theorem noP_five_mixed_A_terminal_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    (hMixed : ∃ u ∈ H.filter (fun y => spokes G H y = 8),
      ∃ p ∈ H \ (H.filter (fun y => spokes G H y = 8)), Bare G u p)
    (hExceptional : ((H.filter fun y => spokes G H y = 8).filter
      fun y => bareDegree G y = 8).card ≥ 2)
    {a : Fin 67} (ha : a ∈ H) (ha7 : spokes G H a = 7)
    (ha10 : bareDegree G a = 10) :
    ∃ J K Y : Finset (Fin 67),
        G.IsIndepSet J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧
        K = J ∩ (H.filter fun y => spokes G H y = 8) ∧ K.card = 4 ∧
        Y = (J ∩ H) \ K ∧ Y.card = 3 ∧
        (K.filter fun y => bareDegree G y = 8).card = 1 ∧
        (∀ x ∈ Y, bareDegree G x = 10) ∧
        (∀ x ∈ Y, spokes G H x = 7) ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J a +
          (∑ y ∈ (H \ J).erase a,
            (2 - bareContacts G (J ∩ H) y -
              (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 8 ≤
          2 * K.card := by
  obtain ⟨J, m, hJ, hChain, h12, hWidth, hk, hRet, hB90, hKeep, hSlack⟩ :=
    noP_five_ten_seven_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount ha ha7 ha10
  let U := H.filter fun y => spokes G H y = 8
  let K := J ∩ U
  let S := J ∩ H
  let Y := S \ K
  let Z := J \ H
  have hMiss : (U \ J).card = 5 - K.card := by
    have hPart := card_sdiff_add_card_inter U J
    have hInter : U ∩ J = K := by
      ext x
      simp [K, and_comm]
    have hUcard : U.card = 5 := by simpa [U] using hCount
    rw [hInter, hUcard] at hPart
    omega
  have hExIn : (K.filter fun y => bareDegree G y = 8).card ≥ 2 - (U \ J).card := by
    let E := U.filter fun y => bareDegree G y = 8
    have hPart := card_sdiff_add_card_inter E J
    have hEsub : E \ J ⊆ U \ J := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hx).1).1,
        (mem_sdiff.mp hx).2⟩
    have hLe := card_le_card hEsub
    have hEq : E ∩ J = K.filter fun y => bareDegree G y = 8 := by
      ext x
      simp only [mem_inter, mem_filter]
      simp [E, K, U, and_left_comm, and_assoc, and_comm]
    rw [hEq] at hPart
    have hEcard : E.card ≥ 2 := by simpa [E, U] using hExceptional
    rw [hMiss]
    omega
  have hLowCard : Z.card = 5 := by
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + (J ∩ H).card = J.card at hPart
    have hPart' : Z.card + 7 = 12 := by simpa [Z, h12, hWidth] using hPart
    have : Z.card + 7 = 12 := hPart'
    omega
  have hYcard : Y.card = 7 - K.card := by
    have hPart := card_sdiff_add_card_inter S K
    have hSub : K ⊆ S := by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
        (mem_filter.mp (mem_inter.mp hx).2).1⟩
    have hInter : S ∩ K = K := inter_eq_right.mpr hSub
    have hScard : S.card = 7 := by simpa [S] using hWidth
    rw [hInter, hScard] at hPart
    dsimp [Y]
    omega
  have hGradeU (x : Fin 67) (hx : x ∈ K) : bareDegree G x ≤ 9 := by
    have hxH := (mem_filter.mp (mem_inter.mp hx).2).1
    have hx8 := (mem_filter.mp (mem_inter.mp hx).2).2
    exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8
  have hGradeX (x : Fin 67) (hx : x ∈ Y) : bareDegree G x ≤ 10 := by
    have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
    exact noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
  have hLowSum : (∑ x ∈ Z, bareDegree G x) ≤ 25 := by
    have hh := sum_le_sum (s := Z) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul, hLowCard] at hh
    exact hh
  have hKSum : (∑ x ∈ K, bareDegree G x) ≤ 9 * K.card -
      (K.filter fun y => bareDegree G y = 8).card := by
    have hOneException :
        (∑ x ∈ K, (if bareDegree G x = 8 then 1 else 0)) =
          (K.filter fun y => bareDegree G y = 8).card := by
      rw [← sum_filter]
      simp
    have hEach (x : Fin 67) (hx : x ∈ K) :
        bareDegree G x + (if bareDegree G x = 8 then 1 else 0) ≤ 9 := by
      have h := hGradeU x hx
      by_cases he : bareDegree G x = 8 <;> simp [he] <;> omega
    have hh := sum_le_sum hEach
    rw [sum_add_distrib, hOneException, sum_const, smul_eq_mul] at hh
    omega
  have hYSum : (∑ x ∈ Y, bareDegree G x) ≤ 10 * Y.card := by
    have hh := sum_le_sum hGradeX
    rw [sum_const, smul_eq_mul] at hh
    calc
      _ ≤ Y.card * 10 := hh
      _ = 10 * Y.card := Nat.mul_comm _ _
  have hSplit1 :
      (∑ x ∈ Z, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
        ∑ x ∈ J, bareDegree G x := by
    have hh := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    rw [sdiff_inter_self_left] at hh
    exact hh
  have hSplit2 :
      (∑ x ∈ K, bareDegree G x) + (∑ x ∈ Y, bareDegree G x) =
        ∑ x ∈ S, bareDegree G x := by
    have hSub : K ⊆ S := by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
        (mem_filter.mp (mem_inter.mp hx).2).1⟩
    have hh := sum_sdiff (f := bareDegree G) hSub
    simpa [Y, add_comm] using hh
  have hTotalUB : (∑ x ∈ J, bareDegree G x) ≤
      25 + (9 * K.card - (K.filter fun y => bareDegree G y = 8).card) + 10 * Y.card := by
    rw [← hSplit1, ← hSplit2]
    omega
  have hk4 : K.card = 4 := by
    rcases hk with hk4 | hk5
    · exact hk4
    · have hEx5 : (K.filter fun y => bareDegree G y = 8).card ≥ 2 := by
        have hMiss0 : (U \ J).card = 0 := by rw [hMiss, hk5]
        rw [hMiss0] at hExIn
        exact hExIn
      have hBound : (∑ x ∈ J, bareDegree G x) ≤ 88 := by
        rw [hYcard, hk5] at hTotalUB
        omega
      omega
  have hY3 : Y.card = 3 := by rw [hYcard, hk4]
  have hEx1 : (K.filter fun y => bareDegree G y = 8).card = 1 := by
    have heLower := hExIn
    have hMiss1 : (U \ J).card = 1 := by rw [hMiss, hk4]
    rw [hMiss1] at heLower
    have hUpper : (∑ x ∈ J, bareDegree G x) ≤
        25 + (36 - (K.filter fun y => bareDegree G y = 8).card) + 30 := by
      rw [hY3] at hTotalUB
      simpa [hk4, Nat.mul_comm] using hTotalUB
    omega
  have hYeq : (∑ x ∈ Y, bareDegree G x) = 30 := by
    have hTotalEq :
        (∑ x ∈ Z, bareDegree G x) + (∑ x ∈ K, bareDegree G x) +
          (∑ x ∈ Y, bareDegree G x) = (∑ x ∈ J, bareDegree G x) := by
      calc
        _ = (∑ x ∈ Z, bareDegree G x) +
            ((∑ x ∈ K, bareDegree G x) + (∑ x ∈ Y, bareDegree G x)) := by
          exact Nat.add_assoc _ _ _
        _ = (∑ x ∈ Z, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := by rw [hSplit2]
        _ = ∑ x ∈ J, bareDegree G x := hSplit1
    have hTotalLB : 90 ≤
        (∑ x ∈ Z, bareDegree G x) + (∑ x ∈ K, bareDegree G x) +
          (∑ x ∈ Y, bareDegree G x) := by rw [hTotalEq]; exact hB90
    have hUpperY := hYSum
    rw [hY3] at hUpperY
    have hUpperK : (∑ x ∈ K, bareDegree G x) ≤ 35 := by
      rw [hk4, hEx1] at hKSum
      omega
    omega
  have hEachY (x : Fin 67) (hx : x ∈ Y) : bareDegree G x = 10 := by
    have hdef : (∑ z ∈ Y, (10 - bareDegree G z)) = 0 := by
      have hEach (z : Fin 67) (hz : z ∈ Y) :
          (10 - bareDegree G z) + bareDegree G z = 10 := by
        have hg := hGradeX z hz
        omega
      have heq := sum_congr rfl hEach
      rw [sum_add_distrib] at heq
      rw [sum_const, smul_eq_mul, hY3, hYeq] at heq
      omega
    have hs := single_le_sum (s := Y) (f := fun z => 10 - bareDegree G z)
      (fun _ _ => Nat.zero_le _) hx
    rw [hdef] at hs
    have hg := hGradeX x hx
    omega
  have hDeltaZero : (∑ x ∈ S, (7 - spokes G H x)) = 0 := by
    have h0 := hSlack
    change (∑ x ∈ S, (7 - spokes G H x)) + bareRemainingExcess G H J a +
      (∑ y ∈ (H \ J).erase a,
        (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 8 ≤
      2 * K.card at h0
    rw [hk4] at h0
    omega
  have hEachSpoke (x : Fin 67) (hx : x ∈ Y) : spokes G H x = 7 := by
    have hxS : x ∈ S := (mem_sdiff.mp hx).1
    have hs := single_le_sum (s := S) (f := fun z => 7 - spokes G H z)
      (fun _ _ => Nat.zero_le _) hxS
    rw [hDeltaZero] at hs
    have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
    have hc := hSpokes x hxH
    have hxNotU : spokes G H x ≠ 8 := by
      intro h8
      have hxU : x ∈ U := mem_filter.mpr ⟨hxH, h8⟩
      exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_inter.mp hxS).1, hxU⟩)
    omega
  refine ⟨J, K, Y, hJ, h12, hWidth, rfl, hk4, rfl, hY3, hEx1, hEachY, hEachSpoke, ?_⟩
  simpa [K, U] using hSlack

#print axioms noP_five_mixed_A_terminal_profile
end Erdos151.Order67.ThirteenHighThirteen
