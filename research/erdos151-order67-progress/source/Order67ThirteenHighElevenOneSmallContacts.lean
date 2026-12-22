import Order67ThirteenHighElevenOneStarCap
import Order67ThirteenHighElevenOneGradeEleven

/-! Contact bound for the small-spoke degree-eleven center. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)

open Classical in
theorem rank_eleven_one_eight_small_center_contact_bound
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hNoA : ∀ x ∈ H.filter (Bare G p),
      bareDegree G x ≠ 9 ∨ spokes G H x ≠ 7) :
    (∑ x ∈ H.filter (Bare G p),
      bareContacts G ((H \ insert p (isolates G H)) \ H.filter (Bare G p)) x) ≤
        2 * sevenDeficit G H (bareRow G p) ∧
      sevenDeficit G H (bareRow G p) + spokes G H p ≤ 5 ∧
      3 * spokes G H p + sevenDeficit G H (bareRow G p) ≤
        5 +
        (∑ x ∈ H.filter (Bare G p),
          bareContacts G ((H \ insert p (isolates G H)) \ H.filter (Bare G p)) x) := by
  let U := isolates G H
  let S := H.filter (Bare G p)
  let X := H \ insert p U
  let W := X \ S
  obtain ⟨hpU, hSSub, hScard, hWcard, hSInd, hAdj⟩ :=
    rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  have hDelta := rank_eleven_one_eight_grade_eleven_row_deficit c hH hAlpha hOne hp hp11
  have hS : S = bareRow G p ∩ H := by
    ext x
    simp [S, bareRow, Bare, and_comm]
  have hDeficit : sevenDeficit G H (bareRow G p) + spokes G H p ≤ 5 := hDelta
  have hBudget : (∑ x ∈ S, (7 - spokes G H x)) =
      sevenDeficit G H (bareRow G p) := by
    rw [hS]
    rfl
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hSpokeCap (x : Fin 67) (hx : x ∈ S) : spokes G H x ≤ 7 := by
    obtain ⟨hxH, hxp⟩ := mem_filter.mp hx
    have hCap := c.spokesCap x hxH
    by_contra! h
    have hx8 : spokes G H x = 8 := by omega
    exact hIso x (mem_filter.mpr ⟨hxH, hx8⟩) p hp hxp.1.symm
  have hPoint (x : Fin 67) (hx : x ∈ S) :
      bareContacts G W x ≤ (if 7 - spokes G H x = 0 then 0 else 1 + (7 - spokes G H x)) := by
    have hxH : x ∈ H := (mem_filter.mp hx).1
    have hxS : x ∈ H.filter (Bare G p) := hx
    have hHigh := rank_eleven_one_eight_star_grade_cap c hH hAlpha hOne hp hp11 hxS
    have hHighEq := rank_eleven_one_eight_star_bare_high_eq c hH hAlpha hOne hp hp11 hxS
    obtain ⟨hCut, hCutEq⟩ := (ManyHigh.bare_row_cut (G := G) (H := H) x)
    have hEquation :
        1 + bareContacts G W x + spokes G H x = bareDegree G x := by
      calc
        _ = bareContacts G H x + spokes G H x := by rw [hHighEq]
        _ = _ := by simpa [hCutEq] using hCut
    have hcCap := hSpokeCap x hx
    by_cases hd : 7 - spokes G H x = 0
    · have hc : spokes G H x = 7 := by omega
      have hnA := hNoA x hxS
      have hb : bareDegree G x ≤ 8 := by omega
      simp [hd]
      omega
    · have hb := hHigh
      simp [hd]
      omega
  have hEach (x : Fin 67) (hx : x ∈ S) :
      (if 7 - spokes G H x = 0 then 0 else 1 + (7 - spokes G H x)) ≤
        2 * (7 - spokes G H x) := by
    by_cases hd : 7 - spokes G H x = 0 <;> simp [hd] <;> omega
  have hSumPoint := sum_le_sum (s := S) hPoint
  have hSumEach := sum_le_sum (s := S) hEach
  have hBound :
      (∑ x ∈ S, bareContacts G W x) ≤
        2 * (∑ x ∈ S, (7 - spokes G H x)) := by
    have hScale :
        (∑ x ∈ S, (2 * (7 - spokes G H x))) =
          2 * (∑ x ∈ S, (7 - spokes G H x)) := by
      rw [← Finset.mul_sum]
    rw [hScale] at hSumEach
    exact hSumPoint.trans hSumEach
  rw [hBudget] at hBound
  have hI : G.IsIndepSet (bareRow G p) := TwelveHighUpper.bare_row_independent p
  have hIcard : (bareRow G p).card = 11 :=
    (TwelveHighUpper.bare_row_card p).trans hp11
  have hLocal : OrdinaryLocal G (bareRow G p) :=
    ordinary_local_of_maximum_independent hI (hIcard.trans hAlpha.symm)
  have hEff : 74 ≤ effective G (bareRow G p) :=
    effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hIcard
  have hpnot : p ∉ bareRow G p := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hpExt : p ∈ univ \ bareRow G p := mem_sdiff.mpr ⟨mem_univ p, hpnot⟩
  have hpContacts : bareContacts G (bareRow G p) p = 11 := by
    have hEq : (bareRow G p).filter (Bare G p) = bareRow G p := by
      ext x
      simp [bareRow]
    change ((bareRow G p).filter (Bare G p)).card = 11
    rw [hEq, hIcard]
  have hEx := single_le_sum (s := univ \ bareRow G p)
    (f := fun y => bareContacts G (bareRow G p) y - 2)
    (fun _ _ => Nat.zero_le _) hpExt
  rw [hpContacts] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ bareRow G p, bareDegree G x) =
    effective G (bareRow G p) +
      ∑ y ∈ univ \ bareRow G p, (bareContacts G (bareRow G p) y - 2) at hRaw
  have hRawLower : 83 ≤ ∑ x ∈ bareRow G p, bareDegree G x := by omega
  have hSRow : bareRow G p ∩ H = S := hS.symm
  have hSCardEq : S.card + spokes G H p = 11 := by
    change S.card + spokes G H p = 11 at hScard
    exact hScard
  have hLowCard : (bareRow G p \ H).card = spokes G H p := by
    have hh := card_sdiff_add_card_inter (bareRow G p) H
    rw [hSRow] at hh
    rw [hIcard] at hh
    omega
  have hLowRaw : (∑ x ∈ bareRow G p \ H, bareDegree G x) ≤
      5 * spokes G H p := by
    have h := sum_le_sum (s := bareRow G p \ H) fun x hx =>
      c.lowGrade x (mem_sdiff.mp hx).2
    simpa [Nat.mul_comm, hLowCard] using h
  have hSpokeSum : (∑ x ∈ S, spokes G H x) +
      (∑ x ∈ S, (7 - spokes G H x)) = 7 * S.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ x ∈ S, (7 : Nat) := by
        apply sum_congr rfl
        intro x hx
        have hcap := hSpokeCap x hx
        omega
      _ = 7 * S.card := by rw [sum_const, smul_eq_mul]; omega
  have hHighPoint (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x = spokes G H x + 1 + bareContacts G W x := by
    have hEq := rank_eleven_one_eight_star_bare_high_eq c hH hAlpha hOne hp hp11 hx
    obtain ⟨hCut, hCutEq⟩ := (ManyHigh.bare_row_cut (G := G) (H := H) x)
    rw [hCutEq] at hCut
    rw [hEq] at hCut
    have hcap := hSpokeCap x hx
    change 1 + bareContacts G W x + spokes G H x = bareDegree G x at hCut
    omega
  have hHighRaw : (∑ x ∈ S, bareDegree G x) +
      sevenDeficit G H (bareRow G p) =
        8 * S.card + (∑ x ∈ S, bareContacts G W x) := by
    have hSumEq : (∑ x ∈ S, bareDegree G x) =
        (∑ x ∈ S, spokes G H x) + S.card + (∑ x ∈ S, bareContacts G W x) := by
      calc
        _ = ∑ x ∈ S, (spokes G H x + 1 + bareContacts G W x) := by
          apply sum_congr rfl
          intro x hx
          exact hHighPoint x hx
        _ = (∑ x ∈ S, spokes G H x) + (∑ _x ∈ S, (1 : Nat)) +
            (∑ x ∈ S, bareContacts G W x) := by
          rw [sum_add_distrib, sum_add_distrib]
        _ = (∑ x ∈ S, spokes G H x) + S.card +
            (∑ x ∈ S, bareContacts G W x) := by simp
    rw [hBudget] at hSpokeSum
    rw [hSumEq]
    omega
  have hRawSplit := sum_sdiff (f := bareDegree G)
    (show bareRow G p ∩ H ⊆ bareRow G p from inter_subset_left)
  rw [sdiff_inter_self_left, hSRow] at hRawSplit
  have hRawUpper :
      (∑ x ∈ bareRow G p, bareDegree G x) +
        3 * spokes G H p + sevenDeficit G H (bareRow G p) ≤
          88 + (∑ x ∈ S, bareContacts G W x) := by
    omega
  have hLower : 3 * spokes G H p + sevenDeficit G H (bareRow G p) ≤
      5 +
      (∑ x ∈ S, bareContacts G W x) := by omega
  exact ⟨hBound, hDeficit, hLower⟩

#print axioms rank_eleven_one_eight_small_center_contact_bound

open Classical in
theorem rank_eleven_one_eight_center_three_spokes_requires_A
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp3 : spokes G H p = 3) :
    ∃ x ∈ H.filter (Bare G p), bareDegree G x = 9 ∧ spokes G H x = 7 := by
  by_contra! hNoA
  have hNoA' : ∀ x ∈ H.filter (Bare G p),
      bareDegree G x ≠ 9 ∨ spokes G H x ≠ 7 := by
    intro x hx
    by_cases hb : bareDegree G x = 9
    · exact Or.inr (hNoA x hx hb)
    · exact Or.inl hb
  obtain ⟨hUpper, hDelta, hLower⟩ :=
    rank_eleven_one_eight_small_center_contact_bound c hH hAlpha hOne hp hp11 hNoA'
  omega

#print axioms rank_eleven_one_eight_center_three_spokes_requires_A

open Classical in
theorem rank_eleven_one_eight_center_no_A_has_at_most_two_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hNoA : ∀ x ∈ H.filter (Bare G p), ¬
      (bareDegree G x = 9 ∧ spokes G H x = 7)) :
    spokes G H p ≤ 2 := by
  have hNoA' : ∀ x ∈ H.filter (Bare G p),
      bareDegree G x ≠ 9 ∨ spokes G H x ≠ 7 := by
    intro x hx
    by_cases hb : bareDegree G x = 9
    · exact Or.inr (fun hc => hNoA x hx ⟨hb, hc⟩)
    · exact Or.inl hb
  obtain ⟨hUpper, hDeficit, hLower⟩ :=
    rank_eleven_one_eight_small_center_contact_bound c hH hAlpha hOne hp hp11 hNoA'
  omega

#print axioms rank_eleven_one_eight_center_no_A_has_at_most_two_spokes

open Classical in
theorem rank_eleven_one_eight_no_A_has_six_grade_eight_leaves
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hNoA : ∀ x ∈ H.filter (Bare G p), ¬
      (bareDegree G x = 9 ∧ spokes G H x = 7)) :
    ∃ L : Finset (Fin 67), L ⊆ H.filter (Bare G p) ∧ L.card ≥ 6 ∧
      (∀ x ∈ L, spokes G H x = 7 ∧ bareDegree G x = 8) := by
  let S := H.filter (Bare G p)
  let L := S.filter (fun x => spokes G H x = 7)
  let D := S.filter (fun x => spokes G H x ≠ 7)
  obtain ⟨_, hSSub, hScard, _, _, _⟩ :=
    rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  have hDelta := rank_eleven_one_eight_grade_eleven_row_deficit c hH hAlpha hOne hp hp11
  have hSRow : S = bareRow G p ∩ H := by ext x; simp [S, bareRow, and_comm]
  have hBudget : (∑ x ∈ S, (7 - spokes G H x)) =
      sevenDeficit G H (bareRow G p) := by rw [hSRow]; rfl
  have hScard' : S.card + spokes G H p = 11 := by
    change S.card + spokes G H p = 11 at hScard
    exact hScard
  have hLSub : L ⊆ S := filter_subset _ _
  have hDSub : D ⊆ S := filter_subset _ _
  have hEach (x : Fin 67) (hx : x ∈ D) : 1 ≤ 7 - spokes G H x := by
    have hxS := (mem_filter.mp hx).1
    have hxH := (mem_filter.mp hxS).1
    have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
    have hCap := c.spokesCap x hxH
    have hSpokeCap : spokes G H x ≤ 7 := by
      by_contra! h
      have hx8 : spokes G H x = 8 := by omega
      exact hIso x (mem_filter.mpr ⟨hxH, hx8⟩) p hp
        ((mem_filter.mp hxS).2.1.symm)
    have hNot : spokes G H x ≠ 7 := (mem_filter.mp hx).2
    omega
  have hDsum : D.card ≤ (∑ x ∈ S, (7 - spokes G H x)) := by
    have hPoint : (∑ x ∈ D, (1 : Nat)) ≤
        ∑ x ∈ D, (7 - spokes G H x) := by
      apply sum_le_sum
      intro x hx
      exact hEach x hx
    have hIncl : (∑ x ∈ D, (7 - spokes G H x)) ≤
        ∑ x ∈ S, (7 - spokes G H x) :=
      sum_le_sum_of_subset_of_nonneg hDSub (fun _ _ _ => Nat.zero_le _)
    simpa using hPoint.trans hIncl
  have hPart := card_filter_add_card_filter_not (s := S) (fun x => spokes G H x = 7)
  have hLcard : L.card + D.card = S.card := by
    dsimp [L, D]
    simpa [ne_eq] using hPart
  have hLlarge : 6 ≤ L.card := by
    rw [hBudget] at hDsum
    omega
  have hGrade (x : Fin 67) (hx : x ∈ L) : bareDegree G x = 8 := by
    have hxS : x ∈ S := (mem_filter.mp hx).1
    have hSp : spokes G H x = 7 := (mem_filter.mp hx).2
    have hCap := rank_eleven_one_eight_star_grade_cap c hH hAlpha hOne hp hp11 hxS
    have hnA := hNoA x hxS
    have hLower : 8 ≤ bareDegree G x := by
      have hEq := rank_eleven_one_eight_star_bare_high_eq c hH hAlpha hOne hp hp11 hxS
      obtain ⟨hRow, hRowEq⟩ := (ManyHigh.bare_row_cut (G := G) (H := H) x)
      rw [hRowEq] at hRow
      rw [hEq] at hRow
      omega
    have hNe : bareDegree G x ≠ 9 := by
      intro hb
      exact hnA ⟨hb, hSp⟩
    omega
  refine ⟨L, ?_, hLlarge, ?_⟩
  · simpa [S] using hLSub
  · intro x hx
    exact ⟨(mem_filter.mp hx).2, hGrade x hx⟩

#print axioms rank_eleven_one_eight_no_A_has_six_grade_eight_leaves

open Classical in
theorem rank_eleven_one_eight_grade_eight_leaf_row
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (hp : p ∈ H) (hv : v ∈ H.filter (Bare G p))
    (hv7 : spokes G H v = 7) (hv8 : bareDegree G v = 8) :
    let C := ManyHigh.bareRow G v \ H
    C.card = 7 ∧ ManyHigh.bareRow G v = insert p C := by
  intro C
  have hvBare := (mem_filter.mp hv).2
  have hvp : Bare G v p := ⟨hvBare.1.symm, fun ⟨z, hzv, hzp⟩ =>
    hvBare.2 ⟨z, hzp, hzv⟩⟩
  let I := ManyHigh.bareRow G v
  have hpI : p ∈ I ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvp⟩, hp⟩
  obtain ⟨hCut, hCutEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) v
  rw [hCutEq] at hCut
  change bareContacts G H v + spokes G H v = bareDegree G v at hCut
  have hHighCard : (I ∩ H).card = 1 := by
    have hContacts : bareContacts G H v = 1 := by omega
    rw [← hCutEq] at hContacts
    simpa [I] using hContacts
  have hHigh : I ∩ H = {p} := by
    obtain ⟨a, ha⟩ := card_eq_one.mp hHighCard
    have hpa : p = a := by simpa [ha] using hpI
    simpa [hpa] using ha
  have hIcard : I.card = 8 := (TwelveHighUpper.bare_row_card v).trans hv8
  have hCcard : C.card = 7 := by
    have hh := card_sdiff_add_card_inter I H
    change C.card + (I ∩ H).card = I.card at hh
    rw [hHigh, hIcard] at hh
    simp at hh
    omega
  have hIeq : I = insert p C := by
    ext x
    constructor
    · intro hx
      by_cases hxH : x ∈ H
      · have hxHigh : x ∈ I ∩ H := mem_inter.mpr ⟨hx, hxH⟩
        rw [hHigh] at hxHigh
        simp at hxHigh
        simp [hxHigh]
      · have hxC : x ∈ C := mem_sdiff.mpr ⟨hx, hxH⟩
        exact mem_insert_of_mem hxC
    · intro hx
      rcases mem_insert.mp hx with hxp | hxC
      · subst x
        exact (mem_inter.mp hpI).1
      · exact (mem_sdiff.mp hxC).1
  exact ⟨hCcard, hIeq⟩

#print axioms rank_eleven_one_eight_grade_eight_leaf_row
end Erdos151.Order67
