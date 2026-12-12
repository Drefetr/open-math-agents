import Order67ThirteenHighElevenSixHubThreeSpokeRoots

/-! In a c=4 terminal at a degree-one hub, the local ten has exactly three
selected six-spoke hubs: its unique old hub-neighbor plus two further hubs. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical

theorem rank_eleven_c4_leaf_terminal_exactly_three_selected_hubs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hp : p ∈ H) (hp6 : spokes G H p = 6)
    (hq : q ∈ bareRow G p ∩ H) (hq4 : spokes G H q = 4)
    (hProw :
      ((H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).filter
        (Bare G p)).card = 1)
    (J : Finset (Fin 67)) (hWidth : (J ∩ H).card = 5)
    (hOld : bareRow G p ∩ H ⊆ J) (hqJ : q ∈ J)
    (hEach : ∀ x ∈ J ∩ H, x ≠ q → 5 ≤ spokes G H x)
    (hFive : ((J ∩ H).filter (fun x => spokes G H x = 5)).card ≤ 1) :
    ((J ∩ H).filter (fun x => spokes G H x = 6)).card = 3 := by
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
      have hxP : x ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6) :=
        mem_filter.mpr ⟨hxH,hGrade x hxH,hx6⟩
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
    have hx6 := (mem_filter.mp hx).2
    have hxne : x ≠ q := by intro he; subst x; exact hqU hx
    exact mem_erase.mpr ⟨hxne,hxR⟩
  have hRerase : (R.erase q).card = 2 := by
    rw [card_erase_of_mem hqR,hRowCard]
  have hYcard : (R.erase q \ U).card = 1 := by
    rw [card_sdiff_of_subset hUsub,hRerase,hUcard]
  have hYpos : 0 < (R.erase q \ U).card := by rw [hYcard]; omega
  obtain ⟨y,hy⟩ := card_pos.mp hYpos
  have hyRerase := (mem_sdiff.mp hy).1
  have hyNotU := (mem_sdiff.mp hy).2
  have hyR := (mem_erase.mp hyRerase).2
  have hyne : y ≠ q := (mem_erase.mp hyRerase).1
  have hyJ : y ∈ J := hOld hyR
  have hyH : y ∈ H := (mem_inter.mp hyR).2
  have hyJH : y ∈ J ∩ H := mem_inter.mpr ⟨hyJ,hyH⟩
  have hyNot6 : spokes G H y ≠ 6 := by
    intro hy6
    exact hyNotU (mem_filter.mpr ⟨hyR,hy6⟩)
  have hy5 : spokes G H y = 5 := by
    have hyLower := hEach y hyJH hyne
    have hyCap := hSp y hyH
    omega
  let S := (J ∩ H).erase q
  have hScard : S.card = 4 := by
    have hqJH : q ∈ J ∩ H := mem_inter.mpr ⟨hqJ,(mem_inter.mp hq).2⟩
    change ((J ∩ H).erase q).card = 4
    rw [card_erase_of_mem hqJH,hWidth]
  have hAllS : ∀ x ∈ S, spokes G H x = 5 ∨ spokes G H x = 6 := by
    intro x hx
    have hxJH := (mem_erase.mp hx).2
    have hxne := (mem_erase.mp hx).1
    have hxLower := hEach x hxJH hxne
    have hxCap := hSp x (mem_inter.mp hxJH).2
    omega
  have hC5sub : S.filter (fun x => spokes G H x = 5) ⊆
      (J ∩ H).filter (fun x => spokes G H x = 5) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
  have hC5le := card_le_card hC5sub
  have hyC5 : y ∈ S.filter (fun x => spokes G H x = 5) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hyne,hyJH⟩,hy5⟩
  have hC5card : (S.filter (fun x => spokes G H x = 5)).card = 1 := by
    have hpos := card_pos.mpr ⟨y,hyC5⟩
    omega
  have hComplement : S.filter (fun x => ¬ spokes G H x = 5) =
      S.filter (fun x => spokes G H x = 6) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx,hnot5⟩
      rcases hAllS x hx with h5 | h6
      · exact False.elim (hnot5 h5)
      · exact ⟨hx,h6⟩
    · rintro ⟨hx,hx6⟩
      exact ⟨hx,by omega⟩
  have hCardSplit := card_filter_add_card_filter_not (s := S)
    (fun x => spokes G H x = 5)
  rw [hComplement] at hCardSplit
  have hT : (J ∩ H).filter (fun x => spokes G H x = 6) =
      S.filter (fun x => spokes G H x = 6) := by
    ext x
    simp only [mem_filter]
    change (x ∈ J ∩ H ∧ spokes G H x = 6) ↔
      (x ∈ (J ∩ H).erase q ∧ spokes G H x = 6)
    simp only [mem_erase]
    constructor
    · rintro ⟨hx,hx6⟩
      have hxne : x ≠ q := by intro he; subst x; omega
      exact ⟨⟨hxne,hx⟩,hx6⟩
    · rintro ⟨⟨_,hx⟩,hx6⟩
      exact ⟨hx,hx6⟩
  rw [← hT,hScard,hC5card] at hCardSplit
  omega

#print axioms rank_eleven_c4_leaf_terminal_exactly_three_selected_hubs

end Erdos151.Order67
