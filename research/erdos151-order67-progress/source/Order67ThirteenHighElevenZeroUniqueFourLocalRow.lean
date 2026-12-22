import Order67ThirteenHighElevenZeroUniqueFourBlocker

/-! The local ten-row at a (10,6) spoke forces two more (10,6) highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_low_spoke_local_row_has_two_D
    {G : SimpleGraph (Fin 67)} {H A U : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hpH : p ∈ H) (hsH : s ∈ H)
    (hp11 : bareDegree G p = 11) (hp4 : spokes G H p ≤ 4)
    (hs10 : bareDegree G s = 10) (hs6 : spokes G H s = 6)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hArow : A = bareRow G s) (hLocal : OrdinaryLocal G A)
    (hSupport : A ∩ H = insert p U) (hpU : p ∉ U) (hU3 : U.card = 3) :
    (∀ x ∈ U, bareDegree G x = 10) ∧
      2 ≤ (U.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)).card := by
  let I := isolates G H
  have hIempty : I = ∅ := card_eq_zero.mp hZero
  have hAindep : G.IsIndepSet A := by rw [hArow]; exact TwelveHighUpper.bare_row_independent s
  have hA10 : A.card = 10 := by
    rw [hArow]
    exact TwelveHighUpper.bare_row_card s |>.trans hs10
  have hsA : s ∉ A := by
    intro h
    rw [hArow] at h
    exact (mem_filter.mp h).2.1.ne rfl
  have hQcard : (A ∩ H).card = 4 := by
    rw [hSupport]
    simp [hU3, hpU]
  have hLowCard : (A \ H).card = 6 := by
    have hh := card_sdiff_add_card_inter A H
    change (A \ H).card + (A ∩ H).card = A.card at hh
    omega
  have hCenter : bareContacts G A s = 10 := by
    change (A.filter (Bare G s)).card = 10
    rw [show A.filter (Bare G s) = A from filter_eq_self.mpr (by
      intro x hx
      rw [hArow] at hx
      exact (mem_filter.mp hx).2)]
    exact hA10
  have hLowContact : bareContacts G (A \ H) s = 6 := by
    have hEq : bareContacts G (A \ H) s = spokes G H s := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      rw [hArow]
      congr 1
      ext x
      simp only [bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hEff : 63 ≤ effective G A :=
    effective_floor_at_local_ten c.fourFree c.no14 hAindep hLocal hA10
  have hEx := single_le_sum (s := univ \ A)
    (f := fun x => bareContacts G A x - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ s, hsA⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hAindep
  change (∑ x ∈ A, bareDegree G x) = effective G A +
    ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
  have hRawLower : 71 ≤ ∑ x ∈ A, bareDegree G x := by
    have hCenterEx : bareContacts G A s - 2 = 8 := by rw [hCenter]
    have hExLower : 8 ≤ ∑ x ∈ univ \ A, (bareContacts G A x - 2) := by
      rw [← hCenterEx]
      exact hEx
    rw [hRaw]
    omega
  have hUsubH : U ⊆ H := by
    intro x hx
    have hxQ : x ∈ A ∩ H := by rw [hSupport]; exact mem_insert.mpr (Or.inr hx)
    exact (mem_inter.mp hxQ).2
  have hUgradeLe (x : Fin 67) (hx : x ∈ U) : bareDegree G x ≤ 10 := by
    have hxH := hUsubH hx
    have hxne : x ≠ p := by
      intro heq
      subst x
      exact hpU hx
    exact hUnique x hxH hxne
  have hLowRaw : (∑ x ∈ A \ H, bareDegree G x) ≤ 30 := by
    have h := sum_le_sum (s := A \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    simpa [hLowCard, Nat.mul_comm] using h
  have hHighRaw : (∑ x ∈ A ∩ H, bareDegree G x) ≤ 11 + 10 * U.card := by
    rw [hSupport, sum_insert hpU, hp11]
    have h := sum_le_sum (s := U) (f := bareDegree G) (g := fun _ => 10)
      (fun x hx => hUgradeLe x hx)
    simpa [sum_const, smul_eq_mul, Nat.mul_comm] using h
  have hRawSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left] at hRawSplit
  change (∑ x ∈ A \ H, bareDegree G x) + (∑ x ∈ A ∩ H, bareDegree G x) = _ at hRawSplit
  have hUgrades : ∀ x ∈ U, bareDegree G x = 10 := by
    intro x hxU
    by_contra hNot
    have hxBound := hUgradeLe x hxU
    have hxlow : bareDegree G x ≤ 9 := by omega
    have hRest : (∑ y ∈ U.erase x, bareDegree G y) ≤ 10 * (U.erase x).card := by
      have h := sum_le_sum (s := U.erase x) (f := bareDegree G) (g := fun _ => 10)
        (fun y hy => hUgradeLe y (mem_of_mem_erase hy))
      simpa [sum_const, smul_eq_mul, Nat.mul_comm] using h
    have hxcard : (U.erase x).card = 2 := by rw [card_erase_of_mem hxU, hU3]
    have hUsum : (∑ y ∈ U, bareDegree G y) ≤ 29 := by
      have hErase := sum_erase_add U (fun y => bareDegree G y) hxU
      have hRest20 : (∑ y ∈ U.erase x, bareDegree G y) ≤ 20 := by
        rw [hxcard] at hRest
        exact hRest
      calc
        _ = (∑ y ∈ U.erase x, bareDegree G y) + bareDegree G x := hErase.symm
        _ ≤ 20 + 9 := Nat.add_le_add hRest20 hxlow
        _ = 29 := by norm_num
    have hHighWeak : (∑ y ∈ A ∩ H, bareDegree G y) ≤ 11 + 29 := by
      rw [hSupport, sum_insert hpU, hp11]
      exact Nat.add_le_add_left hUsum 11
    have hTotalUpper : (∑ y ∈ A, bareDegree G y) ≤ 30 + 11 + 29 := by
      rw [← hRawSplit]
      calc
        _ ≤ 30 + (11 + 29) := add_le_add hLowRaw hHighWeak
        _ = 30 + 11 + 29 := by omega
    omega
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by
    intro x hx y hy
    change x ∈ I at hx
    rw [hIempty] at hx
    exact False.elim (notMem_empty _ hx)
  have hsNotIso : s ∉ I := by rw [hIempty]; simp
  have hMarked := rank_eleven_isolated_marked_budget c hH hIso hAindep
    (mem_sdiff.mpr ⟨hsH, hsA⟩)
  have hDef : sevenDeficit G H A = (7 - spokes G H p) + ∑ x ∈ U, (7 - spokes G H x) := by
    change (∑ x ∈ A ∩ H, (7 - spokes G H x)) = _
    rw [hSupport, sum_insert hpU]
  change effective G A + bareContacts G (A \ H) s + sevenDeficit G H A +
      2 * I.card ≤ 5 * A.card + 26 + 3 * (A ∩ I).card +
        (if s ∈ I then 2 else 0) at hMarked
  rw [hA10, hIempty, hDef, hLowContact] at hMarked
  simp [hIempty] at hMarked
  have hDefU : (∑ x ∈ U, (7 - spokes G H x)) ≤ 4 := by omega
  have hDefPositive (x : Fin 67) (hx : x ∈ U) : 1 ≤ 7 - spokes G H x := by
    have hxRaw := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha (hUsubH hx)
    rw [hUgrades x hx] at hxRaw
    omega
  let E := U.filter (fun x => spokes G H x = 6)
  have hEcard : 2 ≤ E.card := by
    by_contra hSmall
    have hEsmall : E.card ≤ 1 := by omega
    have hRcard : (U \ E).card + E.card = U.card := by
      have hh := card_sdiff_add_card_inter U E
      have hInter : U ∩ E = E := inter_eq_right.mpr (filter_subset _ _)
      rw [hInter] at hh
      exact hh
    have hEsum : (∑ x ∈ E, (7 - spokes G H x)) = E.card := by
      calc
        _ = ∑ _x ∈ E, (1 : ℕ) := by
          apply sum_congr rfl
          intro x hx
          have hx6 := (mem_filter.mp hx).2
          omega
        _ = E.card := by simp
    have hRsum : 2 * (U \ E).card ≤ ∑ x ∈ U \ E, (7 - spokes G H x) := by
      have h := sum_le_sum (s := U \ E) (f := fun _ => 2)
        (g := fun x => 7 - spokes G H x) (fun x hx => by
        have hxU := (mem_sdiff.mp hx).1
        have hxnot : x ∉ E := (mem_sdiff.mp hx).2
        have hx6 : spokes G H x ≠ 6 := by
          intro hEq
          exact hxnot (mem_filter.mpr ⟨hxU, hEq⟩)
        have hpos := hDefPositive x hxU
        omega)
      simpa [sum_const, smul_eq_mul, Nat.mul_comm] using h
    have hSumDecomp : (∑ x ∈ U \ E, (7 - spokes G H x)) +
        (∑ x ∈ E, (7 - spokes G H x)) = ∑ x ∈ U, (7 - spokes G H x) := by
      have hh := sum_sdiff (f := fun x => 7 - spokes G H x)
        (filter_subset (fun x => spokes G H x = 6) U)
      simpa [E] using hh
    have hSumLow : 5 ≤ ∑ x ∈ U, (7 - spokes G H x) := by
      have hCardU : (U \ E).card + E.card = 3 := by rw [hU3] at hRcard; exact hRcard
      calc
        5 ≤ 2 * (U \ E).card + E.card := by omega
        _ ≤ (∑ x ∈ U \ E, (7 - spokes G H x)) + (∑ x ∈ E, (7 - spokes G H x)) :=
          add_le_add hRsum (le_of_eq hEsum.symm)
        _ = ∑ x ∈ U, (7 - spokes G H x) := hSumDecomp
    omega
  have hDcard : 2 ≤ (U.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)).card := by
    have hEq : U.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6) = E := by
      ext x
      simp only [E, mem_filter]
      constructor
      · rintro ⟨hxU, _, hx6⟩
        exact ⟨hxU, hx6⟩
      · rintro ⟨hxU, hx6⟩
        exact ⟨hxU, hUgrades x hxU, hx6⟩
    rw [hEq]
    exact hEcard
  exact ⟨hUgrades, hDcard⟩

#print axioms rank_eleven_zero_unique_low_spoke_local_row_has_two_D

open Classical in
theorem rank_eleven_zero_unique_four_local_row_has_two_D
    {G : SimpleGraph (Fin 67)} {H A U : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hpH : p ∈ H) (hsH : s ∈ H)
    (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hs10 : bareDegree G s = 10) (hs6 : spokes G H s = 6)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hArow : A = bareRow G s) (hLocal : OrdinaryLocal G A)
    (hSupport : A ∩ H = insert p U) (hpU : p ∉ U) (hU3 : U.card = 3) :
    (∀ x ∈ U, bareDegree G x = 10) ∧
      2 ≤ (U.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)).card :=
  rank_eleven_zero_unique_low_spoke_local_row_has_two_D
    c hH hAlpha hZero hpH hsH hp11 (Nat.le_of_eq hp4) hs10 hs6 hUnique hArow hLocal hSupport hpU hU3

#print axioms rank_eleven_zero_unique_four_local_row_has_two_D

open Classical in
theorem rank_eleven_zero_unique_four_no_D_from_local_row
    {G : SimpleGraph (Fin 67)} {H A S W U : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hSplit : H = insert p S ∪ W) (hpW : p ∉ W)
    (hDisjSW : Disjoint S W) (hSrow : S = H.filter (Bare G p))
    (hW5 : W.card = 5) (hpH : p ∈ H) (hsH : s ∈ H) (hp11 : bareDegree G p = 11)
    (hp4 : spokes G H p = 4) (hsS : s ∈ S) (hs10 : bareDegree G s = 10)
    (hs6 : spokes G H s = 6) (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hUsubW : U ⊆ W) (hU3 : U.card = 3) (hArow : A = bareRow G s)
    (hLocal : OrdinaryLocal G A) (hSupport : A ∩ H = insert p U) (hpU : p ∉ U) : False := by
  obtain ⟨_, hDcount⟩ := rank_eleven_zero_unique_four_local_row_has_two_D
    c hH hAlpha hZero hpH hsH hp11 hp4 hs10 hs6 hUnique hArow hLocal hSupport hpU hU3
  have hBareSU : ∀ x ∈ U, Bare G s x := by
    intro x hx
    have hxQ : x ∈ A ∩ H := by rw [hSupport]; exact mem_insert.mpr (Or.inr hx)
    have hxA := (mem_inter.mp hxQ).1
    rw [hArow] at hxA
    exact (mem_filter.mp hxA).2
  exact rank_eleven_zero_unique_four_no_D_from_local_spoke
    c hH hAlpha hZero hSplit hpW hDisjSW hSrow hW5 hp11 hUnique hsS hUsubW hU3
    hBareSU (by omega)

#print axioms rank_eleven_zero_unique_four_no_D_from_local_row
end Erdos151.Order67
