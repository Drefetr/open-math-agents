import Order67ThirteenHighElevenExceptionServedHubTerminal
import Order67BarePacking

/-! Structural reductions for seven or more all-grade-nine, six-spoke hubs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

noncomputable def allNineSixHubs {G : SimpleGraph (Fin 67)}
    (H : Finset (Fin 67)) : Finset (Fin 67) :=
  H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)

theorem all_nine_hub_internal_degree_one_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9) :
    ∀ p ∈ allNineSixHubs (G := G) H,
      1 ≤ bareContacts G (allNineSixHubs (G := G) H) p ∧
      bareContacts G (allNineSixHubs (G := G) H) p ≤ 2 := by
  intro p hp
  let P := allNineSixHubs (G := G) H
  have hpH : p ∈ H := (mem_filter.mp hp).1
  have hp6 : spokes G H p = 6 := (mem_filter.mp hp).2.2
  have hRow : (bareRow G p ∩ H).card = 3 := by
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) p).1
    change (bareRow G p ∩ H).card + spokes G H p = bareDegree G p at hc
    rw [hGrade p hpH,hp6] at hc
    omega
  obtain ⟨q,hq,hqCase,hOthers,hThree,hFour⟩ :=
    rank_eleven_all_grade_nine_nine_six_hub_exception_structure
      c hH hAlpha hSp hGrade hpH hp6
  have hqNotP : q ∉ P := by
    intro hqP
    have hq6 := (mem_filter.mp hqP).2.2
    rcases hqCase with h3 | h4 <;> omega
  let U := (bareRow G p ∩ H).filter (fun x => spokes G H x = 6)
  have hUeq : U = P.filter (Bare G p) := by
    ext x
    constructor
    · intro hx
      have hxRow := (mem_filter.mp hx).1
      have hxBare : Bare G p x := by simpa [bareRow] using (mem_inter.mp hxRow).1
      have hxH := (mem_inter.mp hxRow).2
      have hx6 := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxH,⟨hGrade x hxH,hx6⟩⟩,hxBare⟩
    · intro hx
      have hxP := (mem_filter.mp hx).1
      have hxBare := (mem_filter.mp hx).2
      have hxH := (mem_filter.mp hxP).1
      have hx6 := (mem_filter.mp hxP).2.2
      have hxRow : x ∈ bareRow G p := by simpa [bareRow] using hxBare
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxRow,hxH⟩,hx6⟩
  have hUupper : U.card ≤ 2 := by
    have hsub : U ⊆ (bareRow G p ∩ H).erase q := by
      intro x hx
      have hxRow := (mem_filter.mp hx).1
      have hxne : x ≠ q := by
        intro he
        subst x
        have hqH := (mem_inter.mp hxRow).2
        exact hqNotP (mem_filter.mpr
          ⟨hqH,⟨hGrade q hqH,(mem_filter.mp hx).2⟩⟩)
      exact mem_erase.mpr ⟨hxne,hxRow⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem hq,hRow] at h
    exact h
  have hUlower : 1 ≤ U.card := by
    rcases hqCase with hq3 | hq4
    · have hrest : (bareRow G p ∩ H).erase q ⊆ U := by
        intro x hx
        have hxRow := (mem_erase.mp hx).2
        have hxne := (mem_erase.mp hx).1
        exact mem_filter.mpr ⟨hxRow,hThree hq3 x hxRow hxne⟩
      have h := card_le_card hrest
      rw [card_erase_of_mem hq,hRow] at h
      omega
    · obtain ⟨x,hxRow,hxne,hx6⟩ := hFour hq4
      have hpos : 0 < U.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxRow,hx6⟩⟩
      omega
  rw [hUeq] at hUlower hUupper
  exact ⟨hUlower,hUupper⟩

theorem bare_two_regular_independent_seven_card_le_three
    {G : SimpleGraph (Fin 67)} {P A : Finset (Fin 67)}
    (hP : P.card = 7) (hASub : A ⊆ P)
    (hDegree : ∀ x ∈ P, bareContacts G P x = 2)
    (hInd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Bare G x y) :
    A.card ≤ 3 := by
  let O := P \ A
  have hPartition : O.card + A.card = 7 := by
    have h := card_sdiff_add_card_inter P A
    rw [inter_eq_right.mpr hASub,hP] at h
    exact h
  have hOutContact (x : Fin 67) (hx : x ∈ A) : bareContacts G O x = 2 := by
    have hFilter : O.filter (Bare G x) = P.filter (Bare G x) := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyO,hyB⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨(mem_sdiff.mp hyO).1,hyB⟩
      · intro hy
        obtain ⟨hyP,hyB⟩ := mem_filter.mp hy
        have hyNotA : y ∉ A := by
          intro hyA
          have hxy : x ≠ y := by
            intro he
            subst y
            exact G.irrefl hyB.1
          exact hInd x hx y hyA hxy hyB
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyP,hyNotA⟩,hyB⟩
    unfold bareContacts
    rw [hFilter]
    simpa [bareContacts] using hDegree x (hASub hx)
  have hAContacts : (∑ x ∈ A, bareContacts G O x) = 2 * A.card := by
    rw [sum_congr rfl hOutContact,sum_const,smul_eq_mul]
    omega
  have hSwap := sum_bareContacts_comm (G := G) A O
  have hOupper : (∑ x ∈ O, bareContacts G A x) ≤ 2 * O.card := by
    have hPoint (x : Fin 67) (hx : x ∈ O) : bareContacts G A x ≤ 2 := by
      have hsub : A.filter (Bare G x) ⊆ P.filter (Bare G x) :=
        filter_subset_filter _ hASub
      have hdeg : bareContacts G P x ≤ 2 := (hDegree x (mem_sdiff.mp hx).1).le
      exact (card_le_card hsub).trans (by simpa [bareContacts] using hdeg)
    have h := sum_le_sum hPoint
    rw [sum_const,smul_eq_mul] at h
    simpa [Nat.mul_comm] using h
  rw [hSwap] at hAContacts
  omega

theorem exact_seven_regular_hubs_have_no_c3_exception
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hHub : (allNineSixHubs (G := G) H).card = 7)
    (hDegree : ∀ x ∈ allNineSixHubs (G := G) H,
      bareContacts G (allNineSixHubs (G := G) H) x = 2) :
    ∀ p ∈ allNineSixHubs (G := G) H,
      ¬ ∃ q ∈ bareRow G p ∩ H, spokes G H q = 3 := by
  intro p hp ⟨q,hq,hq3⟩
  let P := allNineSixHubs (G := G) H
  obtain ⟨J,hJ,_,_,_,_,hqJ,_,_,hThree,_⟩ :=
    rank_eleven_exception_served_hub_ten_profile
      c hH hAlpha hSp hGrade (mem_filter.mp hp).1 (mem_filter.mp hp).2.2
      hq (Or.inl hq3)
  let A := (J ∩ H).filter (fun x => spokes G H x = 6)
  have hAcard : A.card = 4 := by simpa [A] using hThree hq3
  have hAsub : A ⊆ P := by
    intro x hx
    have hxJH := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxJH).2
    exact mem_filter.mpr ⟨hxH,⟨hGrade x hxH,(mem_filter.mp hx).2⟩⟩
  have hpNotJ : p ∉ J := by
    intro hpJ
    have hpq : Bare G p q := by simpa [bareRow] using (mem_inter.mp hq).1
    have hpqne : p ≠ q := by
      intro he
      subst q
      exact G.irrefl hpq.1
    exact hJ hpJ hqJ hpqne hpq.1
  have hpA : p ∉ A := by
    intro hpA
    exact hpNotJ (mem_inter.mp (mem_filter.mp hpA).1).1
  have hAind : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Bare G x y := by
    intro x hx y hy hxy hxyBare
    exact hJ (mem_inter.mp (mem_filter.mp hx).1).1
      (mem_inter.mp (mem_filter.mp hy).1).1 hxy hxyBare.1
  have hBound := bare_two_regular_independent_seven_card_le_three
    hHub hAsub hDegree hAind
  omega

#print axioms all_nine_hub_internal_degree_one_two
#print axioms bare_two_regular_independent_seven_card_le_three
#print axioms exact_seven_regular_hubs_have_no_c3_exception
end Erdos151.Order67
