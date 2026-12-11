import Mathlib
import Order67BareEdges
import Order67ThirteenHighTenInitial
import Order67TwelveHighUpperInitial
import Order67NineAnchorVerifiedFloor
import Order67PrivateGroups
import Order67NormalForm
import Order67AtMostFiveHighCommon

/-! Finite low-count split for the four high spokes of a local `(9,5)` center.

The manuscript reduces the two degree-eight spoke counts to `{2,3}`, the two
degree-nine spoke counts to `[3,5]`, and their total to at least fourteen.
After ordering each pair, exactly these six profiles remain.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset

open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent)
open Erdos151.Order67 (bareDegree_sum_eq_effective_add_excess)
open Erdos151.Order67.AtMostFiveHigh (ordinaryContacts oneContact)

private theorem luna_bare_symm {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Erdos151.Order67.Bare G x y) : Erdos151.Order67.Bare G y x := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨z, hzx, hzy⟩
  exact h.2 ⟨z, hzy, hzx⟩

/- This is the graph-level start of the local-Y branch: the existing rank-ten
local-nine floor and marked center excess force high spokes of total grade at
least 34. The witness is the actual bare row of the named `(9,5)` high. -/

open Classical
theorem thirteen_ten_local_y_high_spoke_sum_ge_34
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    {y : Fin 67} (hyGrade : bareDegree G y = 9)
    (hySpokes : spokes G H y = 5)
    (hLocal : OrdinaryLocal G (bareRow G y)) :
    ∃ S : Finset (Fin 67), S ⊆ H ∧ S.card = 4 ∧
      34 ≤ ∑ x ∈ S, bareDegree G x := by
  let A := bareRow G y
  let S := A ∩ H
  have hAcard : A.card = 9 := (bare_row_card y).trans hyGrade
  have hAind : G.IsIndepSet A := bare_row_independent y
  have hCenterAbsent : y ∉ A := by
    intro hyA
    exact (Finset.mem_filter.mp hyA).2.1.ne rfl
  have hCenterContacts : bareContacts G A y = 9 := by
    have hFilter : A.filter (Erdos151.Order67.Bare G y) = A := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2
    change (A.filter (Erdos151.Order67.Bare G y)).card = 9
    rw [hFilter, hAcard]
  have hFloor : 52 ≤
      (∑ z ∈ univ \ A, min (bareContacts G A z) 2) :=
    Erdos151.Order67.effective_floor_at_local_nine hG hNo14 hAind hLocal hAcard
  have hRaw := bareDegree_sum_eq_effective_add_excess hAind
  have hCenterExcess :
      7 ≤ ∑ z ∈ univ \ A, (bareContacts G A z - 2) := by
    have hOne := single_le_sum (s := univ \ A)
      (f := fun z => bareContacts G A z - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ y, hCenterAbsent⟩)
    rw [hCenterContacts] at hOne
    exact hOne
  have hRawLower : 59 ≤ ∑ x ∈ A, bareDegree G x := by
    rw [bareDegree_sum_eq_effective_add_excess hAind]
    omega
  have hCut := Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y
  have hCut' : S.card + spokes G H y = bareDegree G y := by
    simpa [S, A] using hCut.1
  have hScard : S.card = 4 := by
    rw [hyGrade, hySpokes] at hCut'
    omega
  have hLowCard : (A \ H).card = 5 := by
    have hPart := card_sdiff_add_card_inter A H
    have hScard' : (A ∩ H).card = 4 := by simpa [S] using hScard
    rw [hAcard, hScard'] at hPart
    omega
  have hLowSum : (∑ x ∈ A \ H, bareDegree G x) ≤ 25 := by
    have h := sum_le_sum (s := A \ H)
      (fun x hx => hLow x (mem_sdiff.mp hx).2)
    simpa [Nat.mul_comm, hLowCard] using h
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ A from inter_subset_left)
  have hSplit' : (∑ x ∈ A \ H, bareDegree G x) +
      (∑ x ∈ S, bareDegree G x) = ∑ x ∈ A, bareDegree G x := by
    simpa [S, sdiff_inter_self_left, add_comm] using hSplit
  refine ⟨S, inter_subset_right, hScard, ?_⟩
  omega

#print axioms thirteen_ten_local_y_high_spoke_sum_ge_34

/- The ordinary private-fiber ledger on the actual local nine gives the
centered degree-deficit budget used by the subsequent spoke analysis. -/

open Classical in
theorem thirteen_ten_local_y_centered_ordinary_budget
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hyGrade : bareDegree G y = 9) (hySpokes : spokes G H y = 5)
    (hLocal : OrdinaryLocal G (bareRow G y))
    (hPureSpokes : ∀ x ∈ (bareRow G y ∩ H),
      bareDegree G x = 9 → PureAt G x) :
    let A := bareRow G y
    let S := A ∩ H
    7 + (S.filter (fun x => bareDegree G x = 9)).card +
      (∑ x ∈ A, (13 - G.degree x)) ≤ 19 := by
  classical
  intro A S
  let P := A.filter (PureAt G)
  let F := oneContact G A (univ \ A)
  let E := ∑ x ∈ univ \ A, (ordinaryContacts G A x - 2)
  have hAcard : A.card = 9 := (bare_row_card y).trans hyGrade
  have hAind : G.IsIndepSet A := bare_row_independent y
  have hNoSafe : ¬ ∃ K : Finset (Fin 67), 14 ≤ K.card ∧ Safe G K := by
    rintro ⟨K, hK, hSafe⟩
    have h := hNo14 K hSafe
    omega
  have hDegreeCap (x : Fin 67) : G.degree x ≤ 13 :=
    degree_le_thirteen_of_no_safe_fourteen hG hNoSafe x
  have hPriv := ordinary_private_budget_of_local (P := P) hG hLocal
    (filter_subset _ _) (fun x hx z hAdj => (mem_filter.mp hx).2 z hAdj)
  change F.card + P.card ≤ 2 * A.card at hPriv
  have hLedger := ordinary_private_card_add_degree_sum hAind hLocal.1
  change (∑ x ∈ A, G.degree x) + F.card =
    2 * (67 - A.card) + E at hLedger
  have hDefSum : (∑ x ∈ A, G.degree x) +
      (∑ x ∈ A, (13 - G.degree x)) = 13 * A.card := by
    rw [← sum_add_distrib]
    calc
      (∑ x ∈ A, (G.degree x + (13 - G.degree x))) =
          ∑ x ∈ A, (13 : ℕ) := sum_congr rfl (fun x hx => by
            exact Nat.add_sub_of_le (hDegreeCap x))
      _ = 13 * A.card := by simp [Nat.mul_comm]
  have hDefBudget : (∑ x ∈ A, (13 - G.degree x)) + P.card + E ≤ 19 := by
    rw [hAcard] at hLedger hDefSum hPriv
    omega
  have hCenterAbsent : y ∉ A := by
    intro hyA
    exact (mem_filter.mp hyA).2.1.ne rfl
  have hCenterContacts : ordinaryContacts G A y = 9 := by
    change (A.filter (G.Adj y)).card = 9
    have hFilter : A.filter (G.Adj y) = A := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2.1
    rw [hFilter, hAcard]
  have hCenterExcess : 7 ≤ E := by
    have hOne := single_le_sum (s := univ \ A)
      (f := fun x => ordinaryContacts G A x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ y, hCenterAbsent⟩)
    rw [hCenterContacts] at hOne
    exact hOne
  have hNsubset : S.filter (fun x => bareDegree G x = 9) ⊆ P := by
    intro x hx
    have hxS := (mem_filter.mp hx).1
    have hxA : x ∈ A := (mem_inter.mp hxS).1
    have hxH : x ∈ H := (mem_inter.mp hxS).2
    have hxPure : PureAt G x := hPureSpokes x (mem_inter.mpr ⟨hxA, hxH⟩)
      (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨hxA, hxPure⟩
  have hNcard : (S.filter (fun x => bareDegree G x = 9)).card ≤ P.card :=
    card_le_card hNsubset
  have hScenter : 7 + (S.filter (fun x => bareDegree G x = 9)).card +
      (∑ x ∈ A, (13 - G.degree x)) ≤ 19 := by
    omega
  exact hScenter

#print axioms thirteen_ten_local_y_centered_ordinary_budget

/- The next lemma formalizes the first grade-count consequence at a local
`Y` center. Its premises make explicit the graph reductions needed upstream:
the four high spokes, grades in `{8,9}`, their sum floor, and the ordinary
budget bound of at most two degree-nine spokes. -/

theorem thirteen_ten_local_y_high_spokes_two_nines
    {G : SimpleGraph (Fin 67)} {S : Finset (Fin 67)}
    (hS : S.card = 4)
    (hGradeLo : ∀ x ∈ S, 8 ≤ bareDegree G x)
    (hGradeHi : ∀ x ∈ S, bareDegree G x ≤ 9)
    (hSum : 34 ≤ ∑ x ∈ S, bareDegree G x)
    (hNineCap : (S.filter (fun x => bareDegree G x = 9)).card ≤ 2) :
    (S.filter (fun x => bareDegree G x = 9)).card = 2 ∧
    ∀ x ∈ S, bareDegree G x = 8 ∨ bareDegree G x = 9 := by
  classical
  let N := S.filter (fun x => bareDegree G x = 9)
  have hTerm (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x = 8 + (if x ∈ N then 1 else 0) := by
    have hlo := hGradeLo x hx
    have hhi := hGradeHi x hx
    by_cases hn : x ∈ N
    · have hb : bareDegree G x = 9 := (mem_filter.mp hn).2
      simp [N, hn, hb]
    · have hb : bareDegree G x ≠ 9 := by
        intro he
        exact hn (mem_filter.mpr ⟨hx, he⟩)
      simp [N, hn]
      omega
  have hSumEq : (∑ x ∈ S, bareDegree G x) = 8 * S.card + N.card := by
    have hNsub : N ⊆ S := filter_subset _ _
    have hNinter : S ∩ N = N := inter_eq_right.mpr hNsub
    calc
      (∑ x ∈ S, bareDegree G x) = ∑ x ∈ S, (8 + (if x ∈ N then 1 else 0)) :=
        sum_congr rfl (fun x hx => hTerm x hx)
      _ = 8 * S.card + N.card := by
        simp [Finset.sum_add_distrib, Nat.mul_comm, hNinter]
  have hNlo : 2 ≤ N.card := by rw [hSumEq, hS] at hSum; omega
  have hNcap : N.card ≤ 2 := by simpa [N] using hNineCap
  have hNeq : N.card = 2 := by omega
  refine ⟨by simpa [N] using hNeq, ?_⟩
  intro x hx
  by_cases hn : x ∈ N
  · exact Or.inr (mem_filter.mp hn).2
  · left
    have hlo := hGradeLo x hx
    have hhi := hGradeHi x hx
    have hbne : bareDegree G x ≠ 9 := by
      intro he
      exact hn (mem_filter.mpr ⟨hx, he⟩)
    omega

#print axioms thirteen_ten_local_y_high_spokes_two_nines

/- A second part of the same local-center reduction: once the two grade-nine
spokes are pure and the centered ordinary budget is at most nineteen, the two
grade-eight spokes each have ordinary degree at least eleven. -/

open Classical in
theorem thirteen_ten_local_y_grade_eight_spokes_degree_ge_eleven
    {G : SimpleGraph (Fin 67)} {S : Finset (Fin 67)}
    (hS : S.card = 4)
    (hGradeLo : ∀ x ∈ S, 8 ≤ bareDegree G x)
    (hGradeHi : ∀ x ∈ S, bareDegree G x ≤ 9)
    (hGradeSum : 34 ≤ ∑ x ∈ S, bareDegree G x)
    (hNineCap : (S.filter (fun x => bareDegree G x = 9)).card ≤ 2)
    (hNinePure : ∀ x ∈ S, bareDegree G x = 9 → G.degree x = 9)
    (hCenteredBudget :
      7 + (S.filter (fun x => bareDegree G x = 9)).card +
        (∑ x ∈ S, (13 - G.degree x)) ≤ 19) :
    ∀ x ∈ S, bareDegree G x = 8 → 11 ≤ G.degree x := by
  classical
  let N := S.filter (fun x => bareDegree G x = 9)
  have hTwo := thirteen_ten_local_y_high_spokes_two_nines
    hS hGradeLo hGradeHi hGradeSum hNineCap
  have hNcard : N.card = 2 := by simpa [N] using hTwo.1
  have hDefCap : (∑ x ∈ S, (13 - G.degree x)) ≤ 10 := by
    have h := hCenteredBudget
    rw [hNcard] at h
    omega
  intro x hx hx8
  by_contra hDegree
  have hxOrd : G.degree x ≤ 10 := by omega
  have hxNotN : x ∉ N := by
    intro hxN
    have hx9 := (mem_filter.mp hxN).2
    omega
  have hNsub : N ⊆ S.erase x := by
    intro y hy
    have hyS := (mem_filter.mp hy).1
    have hyx : y ≠ x := by
      intro he
      subst y
      exact hxNotN hy
    exact mem_erase.mpr ⟨hyx, hyS⟩
  have hNsum : (∑ y ∈ N, (13 - G.degree y)) = 8 := by
    have hEach : ∀ y ∈ N, 13 - G.degree y = 4 := by
      intro y hy
      have hyS := (mem_filter.mp hy).1
      have hy9 := (mem_filter.mp hy).2
      rw [hNinePure y hyS hy9]
    rw [sum_congr rfl hEach]
    simp [hNcard]
  have hNerase : 8 ≤ ∑ y ∈ S.erase x, (13 - G.degree y) := by
    rw [← hNsum]
    exact sum_le_sum_of_subset_of_nonneg hNsub (fun y hy hnot => Nat.zero_le _)
  have hSplit := sum_erase_add S (fun y => 13 - G.degree y) hx
  have hxDef : 3 ≤ 13 - G.degree x := by omega
  omega

#print axioms thirteen_ten_local_y_grade_eight_spokes_degree_ge_eleven

/- A pure grade-nine subset spends five units per spoke in the centered
ordinary budget, so there can be at most two such spokes. -/

open Classical in
theorem thirteen_ten_local_y_grade_nine_count_le_two
    {G : SimpleGraph (Fin 67)} {S : Finset (Fin 67)}
    (hPureNine : ∀ x ∈ S, bareDegree G x = 9 → G.degree x = 9)
    (hBudget :
      7 + (S.filter (fun x => bareDegree G x = 9)).card +
        (∑ x ∈ S, (13 - G.degree x)) ≤ 19) :
    (S.filter (fun x => bareDegree G x = 9)).card ≤ 2 := by
  classical
  let N := S.filter (fun x => bareDegree G x = 9)
  have hNsub : N ⊆ S := filter_subset _ _
  have hEach : ∀ x ∈ N, 13 - G.degree x = 4 := by
    intro x hx
    have hxS := (mem_filter.mp hx).1
    have hx9 := (mem_filter.mp hx).2
    rw [hPureNine x hxS hx9]
  have hNsum : (∑ x ∈ N, (13 - G.degree x)) = 4 * N.card := by
    rw [sum_congr rfl hEach]
    simp [Nat.mul_comm]
  have hSumLower : 4 * N.card ≤ ∑ x ∈ S, (13 - G.degree x) := by
    rw [← hNsum]
    exact sum_le_sum_of_subset_of_nonneg hNsub (fun _ _ _ => Nat.zero_le _)
  change 7 + N.card + (∑ x ∈ S, (13 - G.degree x)) ≤ 19 at hBudget
  have hBudget' : 7 + N.card + 4 * N.card ≤ 19 := by omega
  change N.card ≤ 2
  omega

#print axioms thirteen_ten_local_y_grade_nine_count_le_two

/-- At independence ten the selected nonbare mate already fills a maximum
independent ten-set. The retained local-nine argument from rank eleven is
therefore unnecessary: maximality gives the local ten floor directly. -/
theorem thirteen_ten_nine_five_impure_forces_grade_nine_mates
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v w : Fin 67}
    (c : Erdos151.Order67.ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu5 : spokes G H u = 5)
    (hv : G.Adj u v) (hNonbare : ¬ Bare G u v)
    (hw : w ∈ H) (huw : Bare G u w) :
    v ∈ H ∧ bareDegree G v = 9 ∧ bareDegree G w = 9 := by
  let A := bareRow G u
  let I := insert v A
  have hvA : v ∉ A := fun h => hNonbare (mem_filter.mp h).2
  have hA9 : A.card = 9 := (Erdos151.Order67.TwelveHighUpper.bare_row_card u).trans hu9
  have hI10 : I.card = 10 := by rw [card_insert_of_notMem hvA, hA9]
  have hI : G.IsIndepSet I :=
    indep_insert_of_misses (Erdos151.Order67.TwelveHighUpper.bare_row_independent u)
      (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v, hv.symm, hvx⟩)
  have huI : u ∉ I := by
    intro h
    exact hI h (mem_insert_self _ _) hv.ne hv
  have hwI : w ∈ I := mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, huw⟩)
  have hAI : A ⊆ I := subset_insert _ _
  have hHi : (A ∩ H).card = 4 := by
    have h := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hAL : (A \ H).card = 5 := by
    have := card_sdiff_add_card_inter A H
    omega
  have hLow : 5 ≤ bareContacts G (I \ H) u := le_trans hAL.symm.le <| card_le_card fun x hx =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨hAI (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩,
      (mem_filter.mp (mem_sdiff.mp hx).1).2⟩
  have hCont : 9 ≤ bareContacts G I u := le_trans hA9.symm.le <| card_le_card fun x hx =>
    mem_filter.mpr ⟨hAI hx, (mem_filter.mp hx).2⟩
  have hLoc : OrdinaryLocal G I := ordinary_local_of_maximum_independent hI
    (hI10.trans hAlpha.symm)
  have hf : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLoc hI10
  have hUpper : I ∩ H ⊆ insert v (A ∩ H) := by
    intro x hx
    obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxI with rfl | hxA
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hxA, hxH⟩)
  have hWidth := (card_le_card hUpper).trans (card_insert_le v (A ∩ H))
  have hPart := c.raw_partition_bound I
  have hCardPart := card_sdiff_add_card_inter I H
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hHsum := sum_le_sum (s := I ∩ H) (g := fun _ => 9)
    (fun x hx => hGrade x (mem_inter.mp hx).2)
  rw [sum_const, smul_eq_mul] at hHsum
  have hFive : (I ∩ H).card = 5 := by omega
  have hvH : v ∈ H := by
    by_contra hn
    have hs : I ∩ H ⊆ A ∩ H := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨(mem_insert.mp hxI).resolve_left (fun h => hn (h ▸ hxH)), hxH⟩
    have := card_le_card hs
    omega
  have hEach (x : Fin 67) (hx : x ∈ I ∩ H) : bareDegree G x = 9 := by
    have hR := sum_le_sum (s := (I ∩ H).erase x) (g := fun _ => 9)
      (fun z hz => hGrade z (mem_inter.mp (mem_of_mem_erase hz)).2)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hx, hFive] at hR
    have hR' := sum_erase_add (I ∩ H) (bareDegree G) hx
    have hg := hGrade x (mem_inter.mp hx).2
    omega
  exact ⟨hvH, hEach v (mem_inter.mpr ⟨mem_insert_self _ _, hvH⟩),
    hEach w (mem_inter.mpr ⟨hwI, hw⟩)⟩

#print axioms thirteen_ten_nine_five_impure_forces_grade_nine_mates

/-- A `(9,5)` center with a high bare mate of grade at most eight has no
ordinary nonbare neighbor: any such neighbor would force every high bare mate
to have grade nine. -/
theorem thirteen_ten_y_with_low_grade_bare_mate_is_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w : Fin 67}
    (c : Erdos151.Order67.ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu5 : spokes G H u = 5)
    (hw : w ∈ H) (huw : Bare G u w) (hwSmall : bareDegree G w ≤ 8) :
    ∀ v, G.Adj u v → Bare G u v := by
  intro v huv
  by_contra hNotBare
  have hMates := thirteen_ten_nine_five_impure_forces_grade_nine_mates
    c hH hAlpha hSp hGrade hu hu9 hu5 huv hNotBare hw huw
  omega

#print axioms thirteen_ten_y_with_low_grade_bare_mate_is_pure

/-- A nonlocal bare row at a `(9,5)` center enlarges to a local ten-row of
width five or six. The center is retained as a marked outsider, forcing raw
sum at least 69 and the corresponding high-spoke sum. -/
theorem thirteen_ten_nonlocal_y_enlargement_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hHigh : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hyGrade : bareDegree G y = 9) (hySpokes : spokes G H y = 5)
    (hNonlocal : ¬ OrdinaryLocal G (bareRow G y)) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 10 ∧ OrdinaryLocal G K ∧
      y ∉ K ∧ 3 ≤ bareContacts G (K ∩ H) y ∧
      5 ≤ (K ∩ H).card ∧ (K ∩ H).card ≤ 6 ∧
      69 - 5 * (10 - (K ∩ H).card) ≤ ∑ x ∈ K ∩ H, bareDegree G x := by
  classical
  let A := bareRow G y
  have hAcard : A.card = 9 := (bare_row_card y).trans hyGrade
  have hAind : G.IsIndepSet A := bare_row_independent y
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hAind hNonlocal
  have hKcard : K.card = 10 := by rw [hStep.size, hAcard]
  have hKlocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hKcard.trans hAlpha.symm)
  have hKeepA : 8 ≤ (A ∩ K).card := by
    have hpart := card_sdiff_add_card_inter A K
    rw [hAcard] at hpart
    have hlost : (A \ K).card ≤ 1 := hStep.lost
    omega
  have hyK : y ∉ K := by
    intro hyK
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (A ∩ K).card)
    have hzA : z ∈ A := (mem_inter.mp hz).1
    have hzK : z ∈ K := (mem_inter.mp hz).2
    have hzy : Bare G y z := (mem_filter.mp hzA).2
    exact hK hyK hzK hzy.1.ne hzy.1
  have hYContacts : 8 ≤ bareContacts G K y := by
    have hsub : A ∩ K ⊆ K.filter (Bare G y) := by
      intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2, (mem_filter.mp (mem_inter.mp hz).1).2⟩
    change 8 ≤ (K.filter (Bare G y)).card
    exact hKeepA.trans (card_le_card hsub)
  have hAhigh : (A ∩ H).card = 4 := by
    have hCut := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
    change (A ∩ H).card + spokes G H y = bareDegree G y at hCut
    omega
  have hALow : (A \ H).card = 5 := by
    have h := card_sdiff_add_card_inter A H
    rw [hAcard, hAhigh] at h
    omega
  have hRetainedOldHigh : 3 ≤ ((A ∩ K) ∩ H).card := by
    have hParts := card_sdiff_add_card_inter (A ∩ K) H
    have hLowPart : ((A ∩ K) \ H).card ≤ 5 := by
      have hsub : (A ∩ K) \ H ⊆ A \ H := by
        intro x hx
        exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
      exact (card_le_card hsub).trans (le_of_eq hALow)
    omega
  have hRetainedContacts : 3 ≤ bareContacts G (K ∩ H) y := by
    have hsub : ((A ∩ K) ∩ H) ⊆ (K ∩ H).filter (Bare G y) := by
      intro x hx
      have hxA : x ∈ A := (mem_inter.mp (mem_inter.mp hx).1).1
      have hxK : x ∈ K := (mem_inter.mp (mem_inter.mp hx).1).2
      have hxH : x ∈ H := (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxK, hxH⟩, (mem_filter.mp hxA).2⟩
    change 3 ≤ ((K ∩ H).filter (Bare G y)).card
    exact hRetainedOldHigh.trans (card_le_card hsub)
  let t := (K ∩ H).card
  have hWidthU : t ≤ 6 := by
    have hstepWidth := AtMostFiveHigh.step_high_bound (H := H) hStep
    rw [hAhigh] at hstepWidth
    dsimp [t]
    omega
  have hExcess : 6 ≤ ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by
    have hYout : y ∈ univ \ K := mem_sdiff.mpr ⟨mem_univ _, hyK⟩
    have hOne := single_le_sum (s := univ \ K)
      (f := fun z => bareContacts G K z - 2) (fun _ _ => Nat.zero_le _) hYout
    have hYex : 6 ≤ bareContacts G K y - 2 := by omega
    exact hYex.trans hOne
  have hRawEq :
      (∑ x ∈ K, bareDegree G x) =
        effective G K + ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by
    have h := bareDegree_sum_eq_effective_add_excess hK
    change (∑ x ∈ K, bareDegree G x) =
      effective G K + ∑ z ∈ univ \ K, (bareContacts G K z - 2) at h
    exact h
  have hRawLower : 69 ≤ ∑ x ∈ K, bareDegree G x := by
    have hFloor := effective_floor_at_local_ten hG hNo14 hK hKlocal hKcard
    change 63 ≤ effective G K at hFloor
    rw [hRawEq]
    omega
  have hLowSum : ∑ x ∈ K \ H, bareDegree G x ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using
      sum_le_sum (s := K \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  have hCardSplit : (K \ H).card + t = 10 := by
    have h := card_sdiff_add_card_inter K H
    dsimp [t] at h ⊢
    rw [hKcard] at h
    exact h
  have hsumRaw :
      (∑ x ∈ K, bareDegree G x) =
        (∑ x ∈ K \ H, bareDegree G x) + ∑ x ∈ K ∩ H, bareDegree G x := by
    have hsum := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
    have hDiff : K \ (K ∩ H) = K \ H := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [hDiff] at hsum
    exact hsum.symm
  have hHighSumLower : 69 - 5 * (10 - t) ≤ ∑ x ∈ K ∩ H, bareDegree G x := by
    have hLowCard : (K \ H).card = 10 - t := by omega
    rw [hsumRaw] at hRawLower
    rw [hLowCard] at hLowSum
    omega
  have hWidthL : 5 ≤ t := by
    by_contra! hSmall
    have hHi : ∑ x ∈ K ∩ H, bareDegree G x ≤ 9 * t := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := K ∩ H) (fun x hx => hHigh x (mem_inter.mp hx).2)
    have hRawUpper :
        (∑ x ∈ K, bareDegree G x) ≤ 9 * t + 5 * (K \ H).card := by
      rw [hsumRaw]
      omega
    have : 69 ≤ 9 * t + 5 * (K \ H).card := le_trans hRawLower hRawUpper
    omega
  refine ⟨K, hK, hKcard, hKlocal, hyK, hRetainedContacts, ?_, hWidthU, ?_⟩
  · dsimp [t] at hWidthL
    exact hWidthL
  · exact hHighSumLower

#print axioms thirteen_ten_nonlocal_y_enlargement_profile

/-- A five-high support at a nonlocal Y must contain at least four grade-nine
anchors once its raw high sum reaches 44. -/
theorem thirteen_ten_nonlocal_y_five_high_four_nines
    {G : SimpleGraph (Fin 67)} {S : Finset (Fin 67)}
    (hCard : S.card = 5) (hUpper : ∀ x ∈ S, bareDegree G x ≤ 9)
    (hSum : 44 ≤ ∑ x ∈ S, bareDegree G x) :
    4 ≤ (S.filter (fun x => bareDegree G x = 9)).card := by
  classical
  let N := S.filter (fun x => bareDegree G x = 9)
  let M := S.filter (fun x => bareDegree G x ≠ 9)
  have hDefEq :
      (∑ x ∈ S, (9 - bareDegree G x)) + (∑ x ∈ S, bareDegree G x) = 45 := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ x ∈ S, ((9 - bareDegree G x) + bareDegree G x)) =
          ∑ x ∈ S, 9 := by
        apply Finset.sum_congr rfl
        intro x hx
        exact Nat.sub_add_cancel (hUpper x hx)
      _ = 45 := by simp [hCard, Nat.mul_comm]
  have hDef : ∑ x ∈ S, (9 - bareDegree G x) ≤ 1 := by omega
  have hMsum : M.card ≤ ∑ x ∈ M, (9 - bareDegree G x) := by
    calc
      M.card = ∑ x ∈ M, 1 := by simp [M]
      _ ≤ ∑ x ∈ M, (9 - bareDegree G x) := by
        apply Finset.sum_le_sum
        intro x hx
        have hxM := (Finset.mem_filter.mp hx).2
        have hdeg := hUpper x (Finset.mem_filter.mp hx).1
        omega
  have hMsub : M ⊆ S := by intro x hx; exact (Finset.mem_filter.mp hx).1
  have hMle : ∑ x ∈ M, (9 - bareDegree G x) ≤ ∑ x ∈ S, (9 - bareDegree G x) :=
    Finset.sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ => Nat.zero_le _)
  have hMcard : M.card ≤ 1 := hMsum.trans (hMle.trans hDef)
  have hUnion : N ∪ M = S := by
    ext x
    simp only [N, M, mem_union, mem_filter]
    tauto
  have hDisjoint : Disjoint N M := by
    apply Finset.disjoint_left.mpr
    intro x hxN hxM
    exact (Finset.mem_filter.mp hxM).2 ((Finset.mem_filter.mp hxN).2)
  have hCardSplit : N.card + M.card = 5 := by
    calc
      N.card + M.card = (N ∪ M).card := (Finset.card_union_of_disjoint hDisjoint).symm
      _ = S.card := by rw [hUnion]
      _ = 5 := hCard
  change 4 ≤ N.card
  omega

#print axioms thirteen_ten_nonlocal_y_five_high_four_nines

/-- The nonlocal probe's five-high branch is confined to four old grade-nine
anchors; the other branch has six highs. -/
theorem thirteen_ten_nonlocal_y_profile_cases
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hHigh : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hyGrade : bareDegree G y = 9) (hySpokes : spokes G H y = 5)
    (hNonlocal : ¬ OrdinaryLocal G (bareRow G y)) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 10 ∧ OrdinaryLocal G K ∧
      y ∉ K ∧ 3 ≤ bareContacts G (K ∩ H) y ∧
      ((K ∩ H).card = 5 ∧ 4 ≤ ((K ∩ H).filter (fun x => bareDegree G x = 9)).card ∨
       (K ∩ H).card = 6) := by
  obtain ⟨K, hK, hKcard, hLocal, hyK, hOldHighs, hWidthL, hWidthU, hHighSum⟩ :=
    thirteen_ten_nonlocal_y_enlargement_profile hG hNo14 hAlpha hLow hHigh
      hyGrade hySpokes hNonlocal
  refine ⟨K, hK, hKcard, hLocal, hyK, hOldHighs, ?_⟩
  by_cases hFive : (K ∩ H).card = 5
  · left
    refine ⟨hFive, ?_⟩
    have hSum44 : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x := by
      rw [hFive] at hHighSum
      norm_num at hHighSum ⊢
      omega
    exact thirteen_ten_nonlocal_y_five_high_four_nines hFive
      (fun x hx => hHigh x (mem_inter.mp hx).2) hSum44
  · right
    omega

#print axioms thirteen_ten_nonlocal_y_profile_cases

/-- Two independent supports with exact two-crossing counts away from their
marked centers satisfy the crossing balance used in the uniform-nonlocal
argument. -/
theorem thirteen_ten_nonlocal_support_size_balance
    {G : SimpleGraph (Fin 67)} {H U V : Finset (Fin 67)} {y z : Fin 67}
    (hU : U ⊆ H) (hV : V ⊆ H)
    (hUind : G.IsIndepSet U) (hVind : G.IsIndepSet V)
    (hyU : y ∉ U) (hzV : z ∉ V)
    (hUcross : ∀ x ∈ H \ U, bareContacts G U x = if x = y then 4 else 2)
    (hVcross : ∀ x ∈ H \ V, bareContacts G V x = if x = z then 4 else 2) :
    U.card + (if z ∈ U then 1 else 0) = V.card + (if y ∈ V then 1 else 0) := by
  classical
  let A := U \ V
  let B := V \ U
  have hVcontact (x : Fin 67) (hxU : x ∈ U) : bareContacts G V x = bareContacts G B x := by
    have hfilter : V.filter (Bare G x) = B.filter (Bare G x) := by
      ext q
      simp only [mem_filter, mem_sdiff, B]
      constructor
      · rintro ⟨hqV, hbare⟩
        by_cases hqU : q ∈ U
        · exact False.elim (hUind hxU hqU hbare.1.ne hbare.1)
        · exact ⟨⟨hqV, hqU⟩, hbare⟩
      · rintro ⟨⟨hqV, hqU⟩, hbare⟩
        exact ⟨hqV, hbare⟩
    change (V.filter (Bare G x)).card = (B.filter (Bare G x)).card
    rw [hfilter]
  have hUcontact (x : Fin 67) (hxV : x ∈ V) : bareContacts G U x = bareContacts G A x := by
    have hfilter : U.filter (Bare G x) = A.filter (Bare G x) := by
      ext q
      simp only [mem_filter, mem_sdiff, A]
      constructor
      · rintro ⟨hqU, hbare⟩
        by_cases hqV : q ∈ V
        · exact False.elim (hVind hxV hqV hbare.1.ne hbare.1)
        · exact ⟨⟨hqU, hqV⟩, hbare⟩
      · rintro ⟨⟨hqU, hqV⟩, hbare⟩
        exact ⟨hqU, hbare⟩
    change (U.filter (Bare G x)).card = (A.filter (Bare G x)).card
    rw [hfilter]
  have hCross :
      (∑ x ∈ A, bareContacts G V x) = ∑ x ∈ B, bareContacts G U x := by
    calc
      _ = ∑ x ∈ A, bareContacts G B x := by
        apply sum_congr rfl
        intro x hx
        exact hVcontact x (mem_sdiff.mp (by simpa [A] using hx)).1
      _ = ∑ x ∈ B, bareContacts G A x := sum_bareContacts_comm A B
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        exact (hUcontact x (mem_sdiff.mp (by simpa [B] using hx)).1).symm
  have hLeft :
      (∑ x ∈ A, bareContacts G V x) =
        2 * A.card + (if z ∈ A then 2 else 0) := by
    calc
      _ = ∑ x ∈ A, (2 + (if x = z then 2 else 0)) := by
        apply sum_congr rfl
        intro x hx
        have hxH : x ∈ H := hU (mem_sdiff.mp (by simpa [A] using hx)).1
        have hxV : x ∈ H \ V := mem_sdiff.mpr ⟨hxH, (mem_sdiff.mp (by simpa [A] using hx)).2⟩
        rw [hVcross x hxV]
        by_cases hxz : x = z <;> simp [hxz]
      _ = 2 * A.card + (if z ∈ A then 2 else 0) := by
        simp [Finset.sum_add_distrib, Nat.mul_comm]
  have hRight :
      (∑ x ∈ B, bareContacts G U x) =
        2 * B.card + (if y ∈ B then 2 else 0) := by
    calc
      _ = ∑ x ∈ B, (2 + (if x = y then 2 else 0)) := by
        apply sum_congr rfl
        intro x hx
        have hxH : x ∈ H := hV (mem_sdiff.mp (by simpa [B] using hx)).1
        have hxU : x ∈ H \ U := mem_sdiff.mpr ⟨hxH, (mem_sdiff.mp (by simpa [B] using hx)).2⟩
        rw [hUcross x hxU]
        by_cases hxy : x = y <;> simp [hxy]
      _ = 2 * B.card + (if y ∈ B then 2 else 0) := by
        simp [Finset.sum_add_distrib, Nat.mul_comm]
  have hCardU : A.card + (U ∩ V).card = U.card := by
    have h := card_sdiff_add_card_inter U V
    simpa [A, inter_comm] using h
  have hCardV : B.card + (U ∩ V).card = V.card := by
    have h := card_sdiff_add_card_inter V U
    simpa [B, inter_comm] using h
  have hzA : z ∈ A ↔ z ∈ U := by simp [A, hzV]
  have hyB : y ∈ B ↔ y ∈ V := by simp [B, hyU]
  rw [hLeft, hRight] at hCross
  by_cases hzU : z ∈ U <;> by_cases hyV : y ∈ V <;>
    simp [hzA, hyB, hzU, hyV] at hCross ⊢ <;> omega

#print axioms thirteen_ten_nonlocal_support_size_balance

/-- If a nonlocal Y has a lower-grade high bare mate, purity and the
nonlocal-ten profile hold simultaneously. -/
theorem thirteen_ten_nonlocal_y_low_mate_bridge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {y w : Fin 67}
    (c : Erdos151.Order67.ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hyH : y ∈ H) (hyGrade : bareDegree G y = 9) (hySpokes : spokes G H y = 5)
    (hwH : w ∈ H) (hyw : Bare G y w) (hwGrade : bareDegree G w ≤ 8)
    (hNonlocal : ¬ OrdinaryLocal G (bareRow G y)) :
    (∀ v, G.Adj y v → Bare G y v) ∧
      ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 10 ∧ OrdinaryLocal G K ∧
        y ∉ K ∧ 3 ≤ bareContacts G (K ∩ H) y ∧
        ((K ∩ H).card = 5 ∧
          4 ≤ ((K ∩ H).filter (fun x => bareDegree G x = 9)).card ∨
         (K ∩ H).card = 6) := by
  refine ⟨?_, ?_⟩
  · exact thirteen_ten_y_with_low_grade_bare_mate_is_pure c hH hAlpha hSp hGrade
      hyH hyGrade hySpokes hwH hyw hwGrade
  · exact thirteen_ten_nonlocal_y_profile_cases c.fourFree c.no14 hAlpha c.lowGrade
      hGrade hyGrade hySpokes hNonlocal

#print axioms thirteen_ten_nonlocal_y_low_mate_bridge

/-- A local ten-row with raw sum at most 69 exhausts the six units at a
marked outsider with eight contacts; every other outsider has at most two. -/
theorem thirteen_ten_local_ten_marked_excess_saturation
    {G : SimpleGraph (Fin 67)} {K : Finset (Fin 67)} {y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hK : G.IsIndepSet K) (hKlocal : OrdinaryLocal G K) (hKcard : K.card = 10)
    (hyK : y ∉ K) (hyContacts : bareContacts G K y = 8)
    (hRaw : (∑ x ∈ K, bareDegree G x) ≤ 69) :
    effective G K = 63 ∧
      ∀ x ∈ univ \ K, x ≠ y → bareContacts G K x ≤ 2 := by
  classical
  let U := univ \ K
  let ex := fun x => bareContacts G K x - 2
  have hyU : y ∈ U := mem_sdiff.mpr ⟨mem_univ _, hyK⟩
  have hRawEq :
      (∑ x ∈ K, bareDegree G x) = effective G K + ∑ x ∈ U, ex x := by
    have h := bareDegree_sum_eq_effective_add_excess hK
    change (∑ x ∈ K, bareDegree G x) =
      effective G K + ∑ x ∈ U, ex x at h
    exact h
  have hFloor := effective_floor_at_local_ten hG hNo14 hK hKlocal hKcard
  change 63 ≤ effective G K at hFloor
  have hYEx : ex y = 6 := by simp [ex, hyContacts]
  have hExcess : (∑ x ∈ U, ex x) = 6 := by
    have hYle : 6 ≤ ∑ x ∈ U, ex x := by
      have h := single_le_sum (s := U) (f := ex) (fun _ _ => Nat.zero_le _) hyU
      simpa [hYEx] using h
    have hRawBound : effective G K + ∑ x ∈ U, ex x ≤ 69 := by
      rw [hRawEq] at hRaw
      exact hRaw
    have hUpper : ∑ x ∈ U, ex x ≤ 6 := by omega
    omega
  have hRest : (∑ x ∈ U.erase y, ex x) = 0 := by
    have hErase := sum_erase_add U ex hyU
    rw [hExcess, hYEx] at hErase
    omega
  refine ⟨?_, ?_⟩
  · rw [hRawEq, hExcess] at hRaw
    omega
  · intro x hxU hxy
    have hxErase : x ∈ U.erase y := mem_erase.mpr ⟨hxy, hxU⟩
    have hOne := single_le_sum (s := U.erase y) (f := ex)
      (fun _ _ => Nat.zero_le _) hxErase
    rw [hRest] at hOne
    have : ex x = 0 := by omega
    dsimp [ex] at this
    omega

#print axioms thirteen_ten_local_ten_marked_excess_saturation

/-- A saturated marked crossing count forces exactly two contacts at every
other member. -/
theorem luna_exact_two_unmarked_contacts
    {α : Type*} [DecidableEq α] (S : Finset α) (y : α) (c : α → ℕ)
    (hy : y ∈ S) (hMark : c y = 4)
    (hCap : ∀ x ∈ S, x ≠ y → c x ≤ 2)
    (hTotal : (∑ x ∈ S, c x) = 2 * S.card + 2) :
    ∀ x ∈ S, x ≠ y → c x = 2 := by
  classical
  have hRest : (∑ x ∈ S.erase y, c x) = 2 * (S.erase y).card := by
    have hErase := sum_erase_add S c hy
    rw [hMark, hTotal] at hErase
    have hCardY := card_erase_of_mem hy
    omega
  intro x hx hxy
  have hxRest : x ∈ S.erase y := mem_erase.mpr ⟨hxy, hx⟩
  have hOthers :
      (∑ z ∈ (S.erase y).erase x, c z) ≤ 2 * ((S.erase y).erase x).card := by
    have h := sum_le_sum (s := (S.erase y).erase x)
      (fun z hz => hCap z (mem_of_mem_erase (mem_of_mem_erase hz))
        (ne_of_mem_erase (mem_of_mem_erase hz)))
    simpa [Nat.mul_comm] using h
  have hErase := sum_erase_add (S.erase y) c hxRest
  rw [hRest] at hErase
  have hCardErase : ((S.erase y).erase x).card + 1 = (S.erase y).card := by
    rw [card_erase_of_mem hxRest]
    have hPos : 0 < (S.erase y).card := card_pos.mpr ⟨x, hxRest⟩
    omega
  have hPoint := hCap x hx hxy
  omega

#print axioms luna_exact_two_unmarked_contacts

theorem thirteen_ten_selected_center_spoke_low_profiles
    {cp cq ca cb : ℕ}
    (hcpLo : 2 ≤ cp) (hcpHi : cp ≤ 3)
    (hcqLo : 2 ≤ cq) (hcqHi : cq ≤ 3)
    (hPairLo : 5 ≤ cp + cq) (hPairOrder : cp ≤ cq)
    (hcaLo : 3 ≤ ca) (hcaHi : ca ≤ 5)
    (hcbLo : 3 ≤ cb) (hcbHi : cb ≤ 5)
    (hSpokeOrder : ca ≤ cb)
    (hTotal : 14 ≤ cp + cq + ca + cb) :
    (cp, cq, ca, cb) = (2, 3, 4, 5) ∨
    (cp, cq, ca, cb) = (2, 3, 5, 5) ∨
    (cp, cq, ca, cb) = (3, 3, 3, 5) ∨
    (cp, cq, ca, cb) = (3, 3, 4, 4) ∨
    (cp, cq, ca, cb) = (3, 3, 4, 5) ∨
    (cp, cq, ca, cb) = (3, 3, 5, 5) := by
  interval_cases cp <;> interval_cases cq <;>
    interval_cases ca <;> interval_cases cb <;> simp_all

#print axioms thirteen_ten_selected_center_spoke_low_profiles

end Erdos151.Order67.ElevenHighThirteen
