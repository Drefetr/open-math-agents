import Order67ThirteenHighTenSevenGradeEightDomination
import Order67ThirteenHighTenSevenGradeEightSlots
import Order67OrdinaryEnlargement
import Order67ManyHighUpperGrades

/-! A one-step local successor of a `(7,8)` bare row replaces one old anchor
by two high vertices in its common ordinary-neighbor fiber. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
open AtMostFiveHigh (fiber)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_grade_eight_one_step_fiber
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    {z u : Fin 67} (hzH : z ∈ H) (huH : u ∈ H)
    (hz7 : spokes G H z = 7) (hz8 : bareDegree G z = 8) (hzu : Bare G z u)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hChain : EnlargementChain (bareRow G z) J 1) (hJ9 : J.card = 9) :
    ∃ x ∈ bareRow G z \ J, ∃ y₁ ∈ J \ bareRow G z, ∃ y₂ ∈ J \ bareRow G z,
      y₁ ≠ y₂ ∧ J \ bareRow G z = {y₁, y₂} ∧
      y₁ ∈ H ∧ y₂ ∈ H ∧ G.Adj x y₁ ∧ G.Adj x y₂ := by
  let A := bareRow G z
  have hA8 : A.card = 8 := by simpa [A, bareRow, bareDegree] using hz8
  have hDom := thirteen_ten_seven_spoke_grade_eight_dominates
    hG hNo14 hAlpha hLow hB hzH hz7 hz8
  have hLostLe : (A \ J).card ≤ 1 := (enlargement_chain_bounds hChain).2.1
  have hSize : J.card = A.card + 1 := (enlargement_chain_bounds hChain).1
  have hLostPos : 0 < (A \ J).card := by
    by_contra hn
    have hLost0 : (A \ J).card = 0 := by omega
    have hEmpty : A \ J = ∅ := card_eq_zero.mp hLost0
    have hSub : A ⊆ J := by
      intro a ha
      by_contra haJ
      have hmem : a ∈ A \ J := mem_sdiff.mpr ⟨ha, haJ⟩
      have hFalse : False := by simpa [hEmpty] using hmem
      exact hFalse.elim
    have hInter : (A ∩ J).card = 8 := by
      have hEq : A ∩ J = A := by
        ext a
        simp only [Finset.mem_inter]
        constructor
        · exact And.left
        · intro ha
          exact ⟨ha, hSub ha⟩
      simpa [hEq] using hA8
    have hGain : (J \ A).card = 1 := by
      have hAparts := card_sdiff_add_card_inter A J
      have hJparts := card_sdiff_add_card_inter J A
      have hInter' : (J ∩ A).card = 8 := by simpa [inter_comm] using hInter
      rw [hInter, hA8] at hAparts
      rw [hInter', hJ9] at hJparts
      omega
    obtain ⟨y, hyEq⟩ := card_eq_one.mp hGain
    have hy : y ∈ J \ A := by rw [hyEq]; simp
    have hyA : y ∉ A := (mem_sdiff.mp hy).2
    obtain ⟨a, haA, hya⟩ := hDom y hyA
    have haJ := hSub haA
    have hay : a ≠ y := by
      intro he
      subst a
      exact hyA haA
    exact hJ haJ (mem_sdiff.mp hy).1 hay hya.symm
  have hLostOne : (A \ J).card = 1 := by omega
  have hGainTwo : (J \ A).card = 2 := by
    have hAparts := card_sdiff_add_card_inter A J
    have hJparts := card_sdiff_add_card_inter J A
    have hInterEq : (J ∩ A).card = (A ∩ J).card := by simp [inter_comm]
    rw [hA8] at hAparts
    rw [hJ9] at hJparts
    omega
  obtain ⟨x, hxEq⟩ := card_eq_one.mp hLostOne
  have hx : x ∈ A \ J := by rw [hxEq]; simp
  obtain ⟨y₁, y₂, hyNe, hyEq⟩ := card_eq_two.mp hGainTwo
  have hy₁ : y₁ ∈ J \ A := by rw [hyEq]; simp
  have hy₂ : y₂ ∈ J \ A := by rw [hyEq]; simp
  have hAnchor (y : Fin 67) (hy : y ∈ J \ A) : G.Adj y x := by
    obtain ⟨a, haA, hya⟩ := hDom y (mem_sdiff.mp hy).2
    have haNotJ : a ∉ J := by
      intro haJ
      have hay : a ≠ y := by
        intro he
        subst a
        exact (mem_sdiff.mp hy).2 haA
      exact hJ haJ (mem_sdiff.mp hy).1 hay hya.symm
    have haLost : a ∈ A \ J := mem_sdiff.mpr ⟨haA, haNotJ⟩
    have hax : a = x := by simpa [hxEq] using haLost
    simpa [hax] using hya
  have hFilter (y : Fin 67) (hy : y ∈ J \ A) : A.filter (G.Adj y) = {x} := by
    have hya : G.Adj y x := hAnchor y hy
    have hFilterEq : A.filter (G.Adj y) = {x} := by
      ext a
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨haA, hay⟩
        have haNotJ : a ∉ J := by
          intro haJ
          have hay' : a ≠ y := by
            intro he
            subst a
            exact (mem_sdiff.mp hy).2 haA
          exact hJ haJ (mem_sdiff.mp hy).1 hay' hay.symm
        have haLost : a ∈ A \ J := mem_sdiff.mpr ⟨haA, haNotJ⟩
        simpa [hxEq] using haLost
      · intro hax
        subst a
        exact ⟨(mem_sdiff.mp hx).1, hya⟩
    exact hFilterEq
  have hSlots := thirteen_ten_seven_spoke_grade_eight_low_slots
    hG hNo14 hAlpha hLow hB hzH huH hz7 hz8 hzu
  obtain ⟨hClique, hCross⟩ := hSlots
  have hy₁H : y₁ ∈ H := by
    by_contra hy₁notH
    have hy₁Low : y₁ ∈ lows H \ A := by
      simp [lows, hy₁notH, (mem_sdiff.mp hy₁).2]
    have hy₁FiberRaw : y₁ ∈ fiber G A (lows H \ A) x := by
      have hy₁W : y₁ ∈ lows H \ A := by
        simp [lows, hy₁notH, (mem_sdiff.mp hy₁).2]
      simp [fiber, hy₁W, hFilter y₁ hy₁]
    have hy₁Fiber : y₁ ∈ fiber G (univ.filter (Bare G z))
        (lows H \ univ.filter (Bare G z)) x := by
      simpa [A, bareRow] using hy₁FiberRaw
    by_cases hy₂H : y₂ ∈ H
    · have hy₂High : y₂ ∈ H \ A := by
        exact mem_sdiff.mpr ⟨hy₂H, (mem_sdiff.mp hy₂).2⟩
      have hy₂W : y₂ ∈ H \ A := mem_sdiff.mpr ⟨hy₂H, (mem_sdiff.mp hy₂).2⟩
      have hy₂FiberRaw : y₂ ∈ fiber G A (H \ A) x := by
        simp [fiber, hy₂W, hFilter y₂ hy₂]
      have hy₂Fiber : y₂ ∈ fiber G (univ.filter (Bare G z))
          (H \ univ.filter (Bare G z)) x := by
        simpa [A, bareRow] using hy₂FiberRaw
      have hadj := hCross x (by simpa [A, bareRow] using (mem_sdiff.mp hx).1)
        y₁ hy₁Fiber y₂ hy₂Fiber hyNe
      exact hJ (mem_sdiff.mp hy₁).1 (mem_sdiff.mp hy₂).1 hyNe hadj
    · have hy₂Low : y₂ ∈ lows H \ A := by
        simp [lows, hy₂H, (mem_sdiff.mp hy₂).2]
      have hy₂W : y₂ ∈ lows H \ A := by
        simp [lows, hy₂H, (mem_sdiff.mp hy₂).2]
      have hy₂FiberRaw : y₂ ∈ fiber G A (lows H \ A) x := by
        simp [fiber, hy₂W, hFilter y₂ hy₂]
      have hy₂Fiber : y₂ ∈ fiber G (univ.filter (Bare G z))
          (lows H \ univ.filter (Bare G z)) x := by
        simpa [A, bareRow] using hy₂FiberRaw
      have hxA : x ∈ univ.filter (Bare G z) := by
        simpa [A, bareRow] using (mem_sdiff.mp hx).1
      have hadj := hClique x hxA hy₁Fiber hy₂Fiber hyNe
      exact hJ (mem_sdiff.mp hy₁).1 (mem_sdiff.mp hy₂).1 hyNe hadj
  have hy₂H : y₂ ∈ H := by
    by_contra hy₂notH
    have hy₂Low : y₂ ∈ lows H \ A := by
      simp [lows, hy₂notH, (mem_sdiff.mp hy₂).2]
    have hy₂W : y₂ ∈ lows H \ A := by
      simp [lows, hy₂notH, (mem_sdiff.mp hy₂).2]
    have hy₂FiberRaw : y₂ ∈ fiber G A (lows H \ A) x := by
      simp [fiber, hy₂W, hFilter y₂ hy₂]
    have hy₂Fiber : y₂ ∈ fiber G (univ.filter (Bare G z))
        (lows H \ univ.filter (Bare G z)) x := by
      simpa [A, bareRow] using hy₂FiberRaw
    have hy₁W : y₁ ∈ H \ A := mem_sdiff.mpr ⟨hy₁H, (mem_sdiff.mp hy₁).2⟩
    have hy₁FiberRaw : y₁ ∈ fiber G A (H \ A) x := by
      simp [fiber, hy₁W, hFilter y₁ hy₁]
    have hy₁Fiber : y₁ ∈ fiber G (univ.filter (Bare G z))
        (H \ univ.filter (Bare G z)) x := by
      simpa [A, bareRow] using hy₁FiberRaw
    have hxA : x ∈ univ.filter (Bare G z) := by
      simpa [A, bareRow] using (mem_sdiff.mp hx).1
    have hadj := hCross x hxA y₂ hy₂Fiber y₁ hy₁Fiber hyNe.symm
    exact hJ (mem_sdiff.mp hy₂).1 (mem_sdiff.mp hy₁).1 hyNe.symm hadj
  have hAdj₁ : G.Adj x y₁ := (hAnchor y₁ hy₁).symm
  have hAdj₂ : G.Adj x y₂ := (hAnchor y₂ hy₂).symm
  exact ⟨x, hx, y₁, hy₁, y₂, hy₂, hyNe, hyEq, hy₁H, hy₂H, hAdj₁, hAdj₂⟩

#print axioms thirteen_ten_grade_eight_one_step_fiber

end

end Erdos151.Order67.ElevenHighThirteen
