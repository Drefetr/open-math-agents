import Order67ThirteenHighElevenSixHubC4LeafTerminal

/-! A degree-one six-spoke hub has, in its c=4 terminal, one other old
exceptional high contact, and that contact is uniquely five-spoked. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical

theorem rank_eleven_c4_leaf_has_unique_five_spoke_old_contact
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hp : p ∈ H) (hp6 : spokes G H p = 6)
    (hq : q ∈ bareRow G p ∩ H) (hq4 : spokes G H q = 4)
    (hProw :
      ((H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).filter
        (Bare G p)).card = 1)
    (J : Finset (Fin 67)) (hOld : bareRow G p ∩ H ⊆ J)
    (hqJ : q ∈ J)
    (hEach : ∀ x ∈ J ∩ H, x ≠ q → 5 ≤ spokes G H x) :
    ∃! y, y ∈ bareRow G p ∩ H ∧ y ≠ q ∧ spokes G H y = 5 := by
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  let R := bareRow G p ∩ H
  let U := R.filter (fun x => spokes G H x = 6)
  have hRowCard : R.card = 3 := by
    have hcut := (bare_row_cut (G := G) (H := H) p).1
    change R.card + spokes G H p = bareDegree G p at hcut
    have hpGrade := hGrade p hp
    omega
  have hUeq : U = P.filter (Bare G p) := by
    ext x
    constructor
    · intro hxU
      have hxR := (mem_filter.mp hxU).1
      have hxrow := (mem_inter.mp hxR).1
      have hxH := (mem_inter.mp hxR).2
      have hx6 := (mem_filter.mp hxU).2
      have hxP : x ∈ P := mem_filter.mpr ⟨hxH,hGrade x hxH,hx6⟩
      have hBare : Bare G p x := by simpa [bareRow] using hxrow
      exact mem_filter.mpr ⟨hxP,hBare⟩
    · intro hxPBare
      have hxP := (mem_filter.mp hxPBare).1
      have hBare := (mem_filter.mp hxPBare).2
      have hxH := (mem_filter.mp hxP).1
      have hx6 := (mem_filter.mp hxP).2.2
      have hxrow : x ∈ bareRow G p := by simpa [bareRow] using hBare
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxrow,hxH⟩,hx6⟩
  have hUcard : U.card = 1 := by rw [hUeq]; exact hProw
  have hqR : q ∈ R := hq
  have hqU : q ∉ U := by
    intro hqU
    have hq6 := (mem_filter.mp hqU).2
    omega
  have hUsub : U ⊆ R.erase q := by
    intro x hx
    have hxR := (mem_filter.mp hx).1
    have hxne : x ≠ q := by intro he; subst x; exact hqU hx
    exact mem_erase.mpr ⟨hxne,hxR⟩
  have hRerase : (R.erase q).card = 2 := by
    rw [card_erase_of_mem hqR,hRowCard]
  let Y := R.erase q \ U
  have hYcard : Y.card = 1 := by
    change (R.erase q \ U).card = 1
    rw [card_sdiff_of_subset hUsub,hRerase,hUcard]
  obtain ⟨y,hYeq⟩ := card_eq_one.mp hYcard
  have hyY : y ∈ Y := by rw [hYeq]; simp
  have hy' : y ∈ R.erase q ∧ y ∉ U := by simpa [Y] using hyY
  have hyR := (mem_erase.mp hy'.1).2
  have hyne := (mem_erase.mp hy'.1).1
  have hyJ : y ∈ J := hOld hyR
  have hyH : y ∈ H := (mem_inter.mp hyR).2
  have hyJH : y ∈ J ∩ H := mem_inter.mpr ⟨hyJ,hyH⟩
  have hyNot6 : spokes G H y ≠ 6 := by
    intro hy6
    exact hy'.2 (mem_filter.mpr ⟨hyR,hy6⟩)
  have hy5 : spokes G H y = 5 := by
    have hyLower := hEach y hyJH hyne
    have hyCap := hSp y hyH
    omega
  refine ⟨y,⟨hyR,hyne,hy5⟩,?_⟩
  intro z hz
  have hzY : z ∈ Y := by
    change z ∈ R.erase q \ U
    apply mem_sdiff.mpr
    refine ⟨mem_erase.mpr ⟨hz.2.1,hz.1⟩,?_⟩
    intro hzU
    have hz6 := (mem_filter.mp hzU).2
    omega
  rw [hYeq] at hzY
  simp only [mem_singleton] at hzY
  exact hzY

#print axioms rank_eleven_c4_leaf_has_unique_five_spoke_old_contact

end Erdos151.Order67
