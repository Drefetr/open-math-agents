import Order67ThirteenHighNineGradeEightNoNine

/-!
# Parametric boundary of the grade-eight chain

The thirteen-high grade-eight chain splits into two regimes:

* the ordinary low cap `ordinaryContacts G (lows H) v ≤ 5 + 3(8 - deg v)` is
  valid for any high set of cardinality at most fourteen (the `= 13` statement
  is the special case);
* the `NoNine` exclusion is genuinely tight at thirteen highs: the retained
  budget `4 + 2 * H.card` together with the geometric constraints of the
  argument is inconsistent exactly when `H.card ≤ 13`.

This module records both, so the irreducibly `h = 13` nature of the grade-eight
`NoNine` step is a formal statement rather than a side remark.
-/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- At any high set of size at most fourteen, a grade-eight high has at most
`5 + 3(8 - b)` ordinary low neighbours. -/
theorem grade_eight_ordinary_low_cap_of_card_le_fourteen
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card ≤ 14) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {v : Fin 67} (hv : v ∈ H) :
    ordinaryContacts G (lows H) v ≤ 5 + 3 * (8 - bareDegree G v) := by
  have hMin := hHigh v hv
  have hMax := hGrade v hv
  by_cases hv8 : bareDegree G v = 8
  · have hC5 : spokes G H v ≤ 5 := by
      have hC := hSpokes v hv
      by_contra! hCBig
      exact nine_grade_eight_six_spokes_impossible hG hNo14 hAlpha hLow
        hH hGrade hv hv8 (by omega)
    by_cases hv4 : 4 ≤ spokes G H v
    · have hEq : (lows H).filter (G.Adj v) = (lows H).filter (Bare G v) := by
        ext x
        constructor
        · intro hx
          obtain ⟨hxL, hxAdj⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨hxL, nine_grade_eight_low_extras_forbidden hG hNo14
            hAlpha hLow hv8 hv4 (Or.inr (mem_sdiff.mp hxL).2) hxAdj⟩
        · exact fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
      have hCard := congrArg Finset.card hEq
      change ordinaryContacts G (lows H) v = spokes G H v at hCard
      omega
    · have hContact := TenHighThirteen.ordinary_low_contacts_add_bare_degree_le
        (G := G) (H := H) v
      change ordinaryContacts G (lows H) v + bareDegree G v ≤
        spokes G H v + G.degree v at hContact
      have := independence_nine_grade_eight_degree_le_ten hG hAlpha hv8
      omega
  · exact nine_ordinary_low_degree_of_grade_six_or_seven_of_grade_le_eight hG hNo14
      hAlpha hLow hGrade hSpokes (by omega)

#print axioms grade_eight_ordinary_low_cap_of_card_le_fourteen

open Classical in
/-- If `u` has bare degree eight, its bare eight-neighbourhood is contained in no
maximum nine-set avoiding `u`, for any high set of size at most thirteen. -/
theorem thirteen_no_nine_containing_grade_eight_bare_of_card_le_thirteen
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card ≤ 13) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u = 8) :
    ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 → u ∉ I →
      ¬ ((univ.filter (Bare G u)) ⊆ I) := by
  classical
  intro I hI hI9 huI hSub
  let S := I ∩ H
  let q := bareContacts G (I \ H) u
  have hOrdLow : ∀ v ∈ H,
      ordinaryContacts G (lows H) v ≤ 5 + 3 * (8 - bareDegree G v) :=
    fun v hv => grade_eight_ordinary_low_cap_of_card_le_fourteen hG hNo14
      (by omega) hAlpha hHigh hLow hSpokes hGrade hv
  have hRet := nine_retained_budget_of_card hG hNo14 hAlpha hLow hGrade
    hOrdLow hI hI9 hu huI
  change S.card + q + 3 * bareContacts G I u ≤ 4 + 2 * H.card at hRet
  have hRet30 : S.card + q + 3 * bareContacts G I u ≤ 30 := by omega
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  have hA8 : A.card = 8 := hu8
  have hSubA : A ⊆ I := by
    intro x hx
    exact hSub (by simpa [A] using hx)
  have hFilterSub : I.filter (Bare G u) = A := by
    ext x
    constructor
    · intro hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    · intro hx
      exact mem_filter.mpr ⟨hSubA hx, (mem_filter.mp hx).2⟩
  have hr8 : bareContacts G I u = 8 := by
    change (I.filter (Bare G u)).card = 8
    rw [hFilterSub, hA8]
  have hPart := bareContacts_partition (I := I) (H := H) (G := G) u
  change q + bareContacts G S u = bareContacts G I u at hPart
  have hLe : bareContacts G S u ≤ S.card := by
    change (S.filter (Bare G u)).card ≤ S.card
    exact card_filter_le _ _
  omega

#print axioms thirteen_no_nine_containing_grade_eight_bare_of_card_le_thirteen

open Classical in
/-- A grade-eight high is pure at independence nine for any high set of size at
most thirteen. -/
theorem grade_eight_pure_of_card_le_thirteen
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card ≤ 13) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u = 8) :
    ∀ x, G.Adj u x → Bare G u x := by
  classical
  intro x hx
  by_contra hnb
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  have hA8 : A.card = 8 := hu8
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (a : Fin 67) (ha : a ∈ A) : Bare G u a := (mem_filter.mp ha).2
  have huA : u ∉ A := fun h => G.irrefl (hOld u h).1
  have hxNotA : x ∉ A := fun h => hnb (hOld x h)
  have hMiss : ∀ a ∈ A, ¬ G.Adj x a := by
    intro a ha hadj
    exact (hOld a ha).2 ⟨x, hx.symm, hadj⟩
  have hxne : x ≠ u := fun h => G.irrefl (h ▸ hx)
  let I := insert x A
  have hI : G.IsIndepSet I := indep_insert_of_misses hA hMiss
  have hI9 : I.card = 9 := by
    change (insert x A).card = 9
    rw [card_insert_of_notMem hxNotA, hA8]
  have huI : u ∉ I := by
    intro h
    rcases mem_insert.mp h with hxu | huA'
    · exact hxne hxu.symm
    · exact huA huA'
  have hSubA : A ⊆ I := fun a ha => mem_insert_of_mem ha
  exact thirteen_no_nine_containing_grade_eight_bare_of_card_le_thirteen hG hNo14 hH hAlpha
    hHigh hLow hSpokes hGrade hu hu8 I hI hI9 huI (by
      intro a ha
      exact hSubA (by simpa [A] using ha))

#print axioms grade_eight_pure_of_card_le_thirteen

open Classical in
/-- At any high set of size at most thirteen, the bare eight-neighbourhood of a
grade-eight high dominates `G - u`. -/
theorem grade_eight_dominates_of_card_le_thirteen
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card ≤ 13) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u = 8) :
    ∀ x ∉ (univ.filter (Bare G u)), ∃ a ∈ (univ.filter (Bare G u)), G.Adj x a := by
  classical
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  change ∀ x ∉ A, ∃ a ∈ A, G.Adj x a
  have hA8 : A.card = 8 := hu8
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (v : Fin 67) (hv : v ∈ A) : Bare G u v := (mem_filter.mp hv).2
  have huA : u ∉ A := fun h => G.irrefl (hOld u h).1
  have hOrdLow : ∀ v ∈ H,
      ordinaryContacts G (lows H) v ≤ 5 + 3 * (8 - bareDegree G v) :=
    fun v hv => grade_eight_ordinary_low_cap_of_card_le_fourteen hG hNo14
      (by omega) hAlpha hHigh hLow hSpokes hGrade hv
  intro x hxNotA
  by_contra! hMiss
  have hxne : x ≠ u := by
    intro hxu
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
    exact hMiss a ha (hxu ▸ (hOld a ha).1)
  let I := insert x A
  have hI : G.IsIndepSet I := indep_insert_of_misses hA hMiss
  have hI9 : I.card = 9 := by
    change (insert x A).card = 9
    rw [card_insert_of_notMem hxNotA, hA8]
  have huI : u ∉ I := by
    intro h
    rcases mem_insert.mp h with hxu | huA'
    · exact hxne hxu.symm
    · exact huA huA'
  have hKeep : 8 ≤ bareContacts G I u := by
    rw [← hA8]
    exact card_le_card (show A ⊆ I.filter (Bare G u) from fun v hv =>
      mem_filter.mpr ⟨mem_insert_of_mem hv, hOld v hv⟩)
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hPrivate := ordinary_private_budget_of_local (P := ∅) hG hLocal
    (empty_subset _) (by simp)
  change (oneContact G I (univ \ I)).card + (∅ : Finset (Fin 67)).card ≤
    2 * I.card at hPrivate
  have hPrivate18 : (oneContact G I (univ \ I)).card + 0 ≤ 18 := by
    simpa [hI9] using hPrivate
  have hRow := nine_retained_width_of_card hG hNo14 hAlpha hLow hGrade
    hOrdLow hI hI9 hu huI (by omega : 2 ≤ 8) hKeep hPrivate18
  omega

#print axioms grade_eight_dominates_of_card_le_thirteen

/-- The grade-eight `NoNine` arithmetic is exactly a thirteen-high phenomenon.

With the geometric constraints `8 ≤ S + q` and `bareContacts = 8` of the
argument, the retained budget `S + q + 3·8 ≤ 4 + 2·h` admits no solution
precisely when `h ≤ 13`.  At `h = 14` the budget is satisfiable, which is why the
grade-eight chain cannot be extended to fourteen or fifteen highs. -/
theorem grade_eight_budget_threshold (h : Nat) :
    (∀ S q : Nat, 8 ≤ S + q → S + q + 3 * 8 ≤ 4 + 2 * h → False) ↔ h ≤ 13 := by
  constructor
  · intro hno
    by_contra hh
    have hh14 : 14 ≤ h := by omega
    have hS : 8 ≤ (2 * h - 20) + 0 := by omega
    have hbud : (2 * h - 20) + 0 + 3 * 8 ≤ 4 + 2 * h := by omega
    exact hno (2 * h - 20) 0 hS hbud
  · intro hh S q hgeom hbud
    omega

#print axioms grade_eight_budget_threshold

end Erdos151.Order67.ElevenHighThirteen
