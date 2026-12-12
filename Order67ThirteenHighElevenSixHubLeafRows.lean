import Order67ThirteenHighElevenSixHubC4LeafExceptionalRow

/-! Actual row structure at a degree-one six-spoke hub. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical

theorem rank_eleven_degree_one_hub_no_three_spoke_contact
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hp : p ∈ H) (hp6 : spokes G H p = 6)
    (hq : q ∈ bareRow G p ∩ H) (hq3 : spokes G H q = 3)
    (hProw :
      ((H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).filter
        (Bare G p)).card = 1) : False := by
  obtain ⟨J,_,_,_,_,hOld,hqJ,hEach,_,_,_⟩ :=
    rank_eleven_exception_served_hub_ten_profile
      c hH hAlpha hSp hGrade hp hp6 hq (Or.inl hq3)
  let R := bareRow G p ∩ H
  have hRcard : R.card = 3 := by
    have hcut := (bare_row_cut (G := G) (H := H) p).1
    change R.card + spokes G H p = bareDegree G p at hcut
    have hpGrade := hGrade p hp
    omega
  have hqR : q ∈ R := hq
  have hRerase : (R.erase q).card = 2 := by
    rw [card_erase_of_mem hqR,hRcard]
  let U := R.filter (fun x => spokes G H x = 6)
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  have hRest : R.erase q ⊆ U := by
    intro x hx
    have hxR := (mem_erase.mp hx).2
    have hxne := (mem_erase.mp hx).1
    have hxJ : x ∈ J := hOld hxR
    have hxH : x ∈ H := (mem_inter.mp hxR).2
    have hxJH : x ∈ J ∩ H := mem_inter.mpr ⟨hxJ,hxH⟩
    have hBoth := hEach x hxJH hxne
    exact mem_filter.mpr ⟨hxR,hBoth.1 hq3⟩
  have hUlower : 2 ≤ U.card := by
    have hcard := card_le_card hRest
    rw [hRerase] at hcard
    exact hcard
  have hUsub : U ⊆ P.filter (Bare G p) := by
    intro x hx
    have hxR := (mem_filter.mp hx).1
    have hx6 := (mem_filter.mp hx).2
    have hxH := (mem_inter.mp hxR).2
    have hxP : x ∈ P := mem_filter.mpr ⟨hxH,hGrade x hxH,hx6⟩
    have hxBare : Bare G p x := by simpa [bareRow] using (mem_inter.mp hxR).1
    exact mem_filter.mpr ⟨hxP,hxBare⟩
  have hUupper : U.card ≤ 1 := by
    rw [← hProw]
    exact card_le_card hUsub
  omega

/-- Every degree-one hub has a c=4 exception and a unique c=5 old high
contact. Its c=4 terminal selects exactly three six-spoke hubs. -/
theorem rank_eleven_degree_one_hub_leaf_row_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hp : p ∈ H) (hp6 : spokes G H p = 6)
    (hProw :
      ((H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).filter
        (Bare G p)).card = 1) :
    ∃ q ∈ bareRow G p ∩ H, ∃ y ∈ bareRow G p ∩ H,
      spokes G H q = 4 ∧ y ≠ q ∧ spokes G H y = 5 ∧
      ∃ J : Finset (Fin 67),
        (J ∩ H).card = 5 ∧
        ((J ∩ H).filter (fun x => spokes G H x = 6)).card = 3 := by
  obtain ⟨q,hq,hqCase,_,_,_⟩ :=
    rank_eleven_all_grade_nine_nine_six_hub_exception_structure
      c hH hAlpha hSp hGrade hp hp6
  have hq4 : spokes G H q = 4 := by
    rcases hqCase with hq3 | hq4
    · exact False.elim (rank_eleven_degree_one_hub_no_three_spoke_contact
        c hH hAlpha hSp hGrade hp hp6 hq hq3 hProw)
    · exact hq4
  obtain ⟨J,hJ,hLoc,hStep,hWidth,hOld,hqJ,hEach,hFive,_,_⟩ :=
    rank_eleven_exception_served_hub_ten_profile
      c hH hAlpha hSp hGrade hp hp6 hq (Or.inr hq4)
  have hEach4 : ∀ x ∈ J ∩ H, x ≠ q → 5 ≤ spokes G H x := by
    intro x hx hxne
    exact (hEach x hx hxne).2 hq4
  have hFive4 := hFive hq4
  have hTcard := rank_eleven_c4_leaf_terminal_exactly_three_selected_hubs
    hSp hGrade hp hp6 hq hq4 hProw J hWidth hOld hqJ hEach4 hFive4
  obtain ⟨y,hyUnique⟩ := rank_eleven_c4_leaf_has_unique_five_spoke_old_contact
    hSp hGrade hp hp6 hq hq4 hProw J hOld hqJ hEach4
  have hyProp := hyUnique.1
  have hyRow : y ∈ bareRow G p ∩ H := hyProp.1
  have hyne : y ≠ q := hyProp.2.1
  have hy5 : spokes G H y = 5 := hyProp.2.2
  exact ⟨q,hq,y,hyRow,hq4,hyne,hy5,J,hWidth,hTcard⟩

#print axioms rank_eleven_degree_one_hub_no_three_spoke_contact
#print axioms rank_eleven_degree_one_hub_leaf_row_profile

end Erdos151.Order67
