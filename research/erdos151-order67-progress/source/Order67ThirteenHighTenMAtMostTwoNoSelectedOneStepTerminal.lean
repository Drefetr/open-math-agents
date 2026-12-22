import Order67ThirteenHighTenMAtMostTwoNoSelectedPinnedTerminal
import Order67ThirteenHighTenMAtMostTwoNoSelectedOneStepFiber
import Order67ThirteenHighTenSevenGradeEightSlots
import Order67ThirteenHighTenSevenGradeEightDomination

/-! The one-step branch of the pinned second terminal must retain its unique
high mate. The fiber lemma then identifies the two entering high anchors. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_no_selected_one_step_terminal_fiber
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    {z w : Fin 67} (hzH : z ∈ H) (hwH : w ∈ H)
    (hz7 : spokes G H z = 7) (hz8 : bareDegree G z = 8)
    (hzw : Bare G z w)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hChain : EnlargementChain (bareRow G z) J 1)
    (hKeep : 7 ≤ bareContacts G J z)
    (hWidth : w ∈ J ∨ (J ∩ H).card ≤ 2) :
    w ∈ J ∧
      ∃ x ∈ bareRow G z \ J, ∃ y₁ ∈ J \ bareRow G z,
        ∃ y₂ ∈ J \ bareRow G z,
          y₁ ≠ y₂ ∧ J \ bareRow G z = {y₁, y₂} ∧
          y₁ ∈ H ∧ y₂ ∈ H ∧ G.Adj x y₁ ∧ G.Adj x y₂ := by
  have hJSize : J.card = (bareRow G z).card + 1 :=
    (enlargement_chain_bounds hChain).1
  have hA : (bareRow G z).card = 8 :=
    (Erdos151.Order67.TwelveHighUpper.bare_row_card z).trans hz8
  have hJ9 : J.card = 9 := by rw [hJSize, hA]
  have hzJ : z ∉ J := by
    intro hzIn
    have hPos : 0 < bareContacts G J z := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by simpa [bareContacts] using hPos)
    have hxJ := (Finset.mem_filter.mp hx).1
    have hzx := (Finset.mem_filter.mp hx).2
    have hxne : z ≠ x := hzx.1.ne
    exact hJ hzIn hxJ hxne hzx.1
  have hwJ : w ∈ J := by
    rcases hWidth with hwJ | hSmall
    · exact hwJ
    · exfalso
      exact thirteen_ten_nine_impossible_w2_k7 hG hNo14 hAlpha hLow hB
        hJ hJ9 hzJ hSmall (by omega)
  have hFiber := thirteen_ten_grade_eight_one_step_fiber
    hG hNo14 hAlpha hLow hB hzH hwH hz7 hz8 hzw hJ hChain hJ9
  exact ⟨hwJ, hFiber⟩

#print axioms thirteen_ten_no_selected_one_step_terminal_fiber

open Classical in
theorem thirteen_ten_mle2_no_selected_pinned_terminal_split
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card = 2) :
    ∃ z ∈ H.filter (fun x => spokes G H x = 7),
      ∃ w ∈ K ∩ H, ∃ J : Finset (Fin 67), ∃ m : ℕ,
        bareDegree G z = 8 ∧ Bare G z w ∧ bareDegree G w = 8 ∧
        G.IsIndepSet J ∧ OrdinaryLocal G J ∧
        EnlargementChain (bareRow G z) J m ∧
        ((m = 1 ∧ w ∈ J ∧
          ∃ x ∈ bareRow G z \ J, ∃ y₁ ∈ J \ bareRow G z,
            ∃ y₂ ∈ J \ bareRow G z,
              y₁ ≠ y₂ ∧ J \ bareRow G z = {y₁, y₂} ∧
              y₁ ∈ H ∧ y₂ ∈ H ∧ G.Adj x y₁ ∧ G.Adj x y₂) ∨ m = 2) := by
  obtain ⟨z, hzM, w, hwT, J, m, hz8, hzw, hw8, hJ, hLocal, hChain,
      hmCase, hARetain, hCRetain, hWidthJ, hwSpokes, hWKeep, hNoWKeep⟩ :=
    thirteen_ten_mle2_no_selected_pinned_second_terminal
      hG hNo14 hAlpha hLow hB hH hSpokes hK hK10 hv hv6 hWidth hKeep hSum hNoSel hm
  refine ⟨z, hzM, w, hwT, J, m, hz8, hzw, hw8, hJ, hLocal, hChain, ?_⟩
  rcases hmCase with hmOne | hmTwo
  · left
    subst m
    have hFiber := thirteen_ten_no_selected_one_step_terminal_fiber
      hG hNo14 hAlpha hLow hB (mem_filter.mp hzM).1 (mem_inter.mp hwT).2
      (mem_filter.mp hzM).2 hz8 hzw hJ hChain (by omega) hWidthJ
    exact ⟨rfl, hFiber.1, hFiber.2⟩
  · exact Or.inr hmTwo

#print axioms thirteen_ten_mle2_no_selected_pinned_terminal_split

open Classical in
theorem thirteen_ten_one_step_lost_anchor_low_fiber_le_one
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    {z w : Fin 67} (hzH : z ∈ H) (hwH : w ∈ H)
    (hz7 : spokes G H z = 7) (hz8 : bareDegree G z = 8)
    (hzw : Bare G z w)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hChain : EnlargementChain (bareRow G z) J 1)
    (hKeep : 7 ≤ bareContacts G J z)
    (hWidth : w ∈ J ∨ (J ∩ H).card ≤ 2) :
    ∃ x ∈ bareRow G z \ J,
      2 ≤ (AtMostFiveHigh.fiber G (bareRow G z)
        (H \ bareRow G z) x).card ∧
      (AtMostFiveHigh.fiber G (bareRow G z)
        (AtMostFiveHigh.lows H \ bareRow G z) x).card ≤ 1 := by
  obtain ⟨hwJ, x, hx, y₁, hy₁, y₂, hy₂, hNe, hGain, hy₁H, hy₂H,
      hxy₁, hxy₂⟩ := thirteen_ten_no_selected_one_step_terminal_fiber
    hG hNo14 hAlpha hLow hB hzH hwH hz7 hz8 hzw hJ hChain hKeep hWidth
  let A := bareRow G z
  have hA8 : A.card = 8 :=
    (Erdos151.Order67.TwelveHighUpper.bare_row_card z).trans hz8
  have hJ9 : J.card = 9 := by
    rw [(enlargement_chain_bounds hChain).1, hA8]
  have hLostCard : (A \ J).card = 1 := by
    have hAparts := card_sdiff_add_card_inter A J
    have hJparts := card_sdiff_add_card_inter J A
    have hInter : (A ∩ J).card = (J ∩ A).card := by simp [inter_comm]
    have hGainCard : (J \ A).card = 2 := by rw [hGain]; simp [hNe]
    rw [hA8] at hAparts
    rw [hJ9] at hJparts
    rw [hGainCard] at hJparts
    rw [hInter.symm] at hJparts
    omega
  have hLost : A \ J = {x} := by
    obtain ⟨a, hEq⟩ := card_eq_one.mp hLostCard
    have haMem : a ∈ A \ J := by rw [hEq]; simp
    have hxMem : x ∈ A \ J := by simpa [A] using hx
    have hax : a = x := by
      by_contra hne
      have hsub : ({a, x} : Finset (Fin 67)) ⊆ A \ J := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact haMem
        · exact hxMem
      have hpair : ({a, x} : Finset (Fin 67)).card = 2 := by simp [hne]
      have htwo : 2 ≤ (A \ J).card := by rw [← hpair]; exact card_le_card hsub
      omega
    rw [hEq, hax]
  have hFilter (y : Fin 67) (hyJ : y ∈ J \ A) (hAdj : G.Adj x y) :
      A.filter (G.Adj y) = {x} := by
    have hya : G.Adj y x := hAdj.symm
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨haA, hya'⟩
      have haJ : a ∉ J := by
        intro haJ
        have hne : y ≠ a := by
          intro he
          subst a
          exact (Finset.mem_sdiff.mp hyJ).2 haA
        exact hJ (Finset.mem_sdiff.mp hyJ).1 haJ hne hya'
      have hax : a = x := by
        have : a ∈ A \ J := Finset.mem_sdiff.mpr ⟨haA, haJ⟩
        simpa [hLost] using this
      exact hax
    · intro hax
      subst a
      exact ⟨(Finset.mem_sdiff.mp hx).1, hya⟩
  have hFiber₁ : y₁ ∈ AtMostFiveHigh.fiber G A (H \ A) x := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨hy₁H, (Finset.mem_sdiff.mp hy₁).2⟩, ?_⟩
    simp [AtMostFiveHigh.fiber, hFilter y₁ hy₁ hxy₁]
  have hFiber₂ : y₂ ∈ AtMostFiveHigh.fiber G A (H \ A) x := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨hy₂H, (Finset.mem_sdiff.mp hy₂).2⟩, ?_⟩
    simp [AtMostFiveHigh.fiber, hFilter y₂ hy₂ hxy₂]
  have hYne : y₁ ≠ y₂ := hNe
  have hHighTwo : 2 ≤ (AtMostFiveHigh.fiber G A (H \ A) x).card := by
    have hsubset : ({y₁, y₂} : Finset (Fin 67)) ⊆ AtMostFiveHigh.fiber G A (H \ A) x := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hFiber₁
      · exact hFiber₂
    have hcard : ({y₁, y₂} : Finset (Fin 67)).card = 2 := by simp [hYne]
    rw [← hcard]
    exact Finset.card_le_card hsubset
  have hSlots := thirteen_ten_seven_spoke_grade_eight_high_slots
    hG hNo14 hAlpha hLow hB hzH hwH hz7 hz8 hzw
  have hL2 := hSlots.1 x (Finset.mem_sdiff.mp hx).1
  have hLtwo := hSlots.2.1 x (Finset.mem_sdiff.mp hx).1
  let L := (AtMostFiveHigh.fiber G A (AtMostFiveHigh.lows H \ A) x).card
  have hLbound : L ≤ 2 := by simpa [L, A, bareRow] using hL2
  have hLnotTwo : L ≠ 2 := by
    intro hEq
    have hZero := hLtwo (by simpa [L, A, bareRow] using hEq)
    have hHighTwo' : 2 ≤ (AtMostFiveHigh.fiber G
        (univ.filter (Bare G z)) (H \ univ.filter (Bare G z)) x).card := by
      simpa [A, bareRow] using hHighTwo
    rw [hZero] at hHighTwo'
    omega
  have hLleOne : L ≤ 1 := by omega
  exact ⟨x, hx, hHighTwo, hLleOne⟩

#print axioms thirteen_ten_one_step_lost_anchor_low_fiber_le_one

open Classical in
theorem thirteen_ten_one_step_lost_anchor_fiber_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    {z w : Fin 67} (hzH : z ∈ H) (hwH : w ∈ H)
    (hz7 : spokes G H z = 7) (hz8 : bareDegree G z = 8)
    (hzw : Bare G z w)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hChain : EnlargementChain (bareRow G z) J 1)
    (hKeep : 7 ≤ bareContacts G J z)
    (hWidth : w ∈ J ∨ (J ∩ H).card ≤ 2) :
    ∃ x ∈ bareRow G z \ J,
      ((AtMostFiveHigh.fiber G (bareRow G z)
          (AtMostFiveHigh.lows H \ bareRow G z) x).card = 0 ∧
        2 ≤ (AtMostFiveHigh.fiber G (bareRow G z)
          (H \ bareRow G z) x).card) ∨
      ((AtMostFiveHigh.fiber G (bareRow G z)
          (AtMostFiveHigh.lows H \ bareRow G z) x).card = 1 ∧
        (AtMostFiveHigh.fiber G (bareRow G z)
          (H \ bareRow G z) x).card = 2) := by
  obtain ⟨x, hx, hHigh, hLowFiber⟩ :=
    thirteen_ten_one_step_lost_anchor_low_fiber_le_one
      hG hNo14 hAlpha hLow hB hzH hwH hz7 hz8 hzw hJ hChain hKeep hWidth
  have hSlots := thirteen_ten_seven_spoke_grade_eight_high_slots
    hG hNo14 hAlpha hLow hB hzH hwH hz7 hz8 hzw
  have hLowCap := hSlots.1 x (Finset.mem_sdiff.mp hx).1
  have hOneCap := hSlots.2.2.1 x (Finset.mem_sdiff.mp hx).1
  by_cases hZero : (AtMostFiveHigh.fiber G (bareRow G z)
      (AtMostFiveHigh.lows H \ bareRow G z) x).card = 0
  · exact ⟨x, hx, Or.inl ⟨hZero, hHigh⟩⟩
  · have hOne : (AtMostFiveHigh.fiber G (bareRow G z)
        (AtMostFiveHigh.lows H \ bareRow G z) x).card = 1 := by omega
    have hHighUpper := hOneCap (by simpa [bareRow] using hOne)
    have hHighUpper' : (AtMostFiveHigh.fiber G (bareRow G z)
        (H \ bareRow G z) x).card ≤ 2 := by
      simpa [bareRow] using hHighUpper
    have hHighEq : (AtMostFiveHigh.fiber G (bareRow G z)
        (H \ bareRow G z) x).card = 2 := by omega
    exact ⟨x, hx, Or.inr ⟨hOne, hHighEq⟩⟩

#print axioms thirteen_ten_one_step_lost_anchor_fiber_profile

end

end Erdos151.Order67.ElevenHighThirteen
