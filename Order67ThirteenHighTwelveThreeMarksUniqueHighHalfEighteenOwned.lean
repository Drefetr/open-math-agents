import Order67ThirteenHighTwelveThreeMarksNineSevenIncidence
import Order67ThirteenHighTwelveThreeMarksNineSevenPure
import Order67ThirteenHighTwelveFiveFourBareRowsLowIncidence
import Order67ThirteenHighTwelveNoEightTenNeighborClique

/-! A unique opposite high half forces eighteen common-nonneighbor lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem three_marks_unique_high_half_eighteen_owned_lows
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (S : Finset (Fin 67)) (hSsub : S ⊆ H) (hSind : G.IsIndepSet S) (hScard : S.card = 8)
    (hMarks : H.filter (fun z => spokes G H z = 8) ⊆ S)
    (hUnique : ∀ x ∈ H \ S, ∀ T : Finset (Fin 67), T ⊆ H → G.IsIndepSet T → T.card = 8 →
      H.filter (fun z => spokes G H z = 8) ⊆ T → x ∉ T → T = S) :
    18 ≤ (((lows H).filter fun l => bareContacts G S l = 0).filter
      fun l => 0 < bareContacts G (H \ S) l).card := by
  let D := (lows H).filter fun l => bareContacts G S l = 0
  let R := H \ S
  have hRcard : R.card = 5 := by
    change (H \ S).card = 5
    rw [card_sdiff_of_subset hSsub,hH,hScard]
  have hDsub : D ⊆ lows H := filter_subset _ _
  have hPure (z : Fin 67) (hz : z ∈ S) : PureAt G z := by
    have hzH := hSsub hz
    by_cases hz8 : spokes G H z = 8
    · intro v hzv
      by_cases hvH : v ∈ H
      · exact ((h.1 z hzH hz8).1 v hvH hzv).elim
      · exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hz8 hvH hzv
    · exact three_marks_all_nine_seven_unmarked_pure ctx hH hAlpha h hm hRows hzH hz8
  have hMiss (l : Fin 67) (hl : l ∈ D) (z : Fin 67) (hz : z ∈ S) : ¬ G.Adj z l := by
    intro hzl
    have hBare : Bare G l z := flipBare (hPure z hz l hzl)
    have hPos : 0 < bareContacts G S l := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hBare⟩⟩
    have hZero := (mem_filter.mp hl).2
    omega
  have hAlphaD (T : Finset (Fin 67)) (hT : T ⊆ D) (hTind : G.IsIndepSet T) : T.card ≤ 4 := by
    have hDis : Disjoint S T := Finset.disjoint_left.mpr (fun z hzS hzT => by
      have hzH := hSsub hzS
      have hzLow := hDsub (hT hzT)
      exact (mem_sdiff.mp hzLow).2 hzH)
    have hUnion : G.IsIndepSet ((S ∪ T : Finset (Fin 67)) : Set (Fin 67)) := by
      intro a ha b hb hab hAdj
      rcases mem_union.mp ha with haS | haT <;> rcases mem_union.mp hb with hbS | hbT
      · exact hSind haS hbS hab hAdj
      · exact hMiss b (hT hbT) a haS hAdj
      · exact hMiss a (hT haT) b hbS hAdj.symm
      · exact hTind haT hbT hab hAdj
    have hh := hUnion.card_le_indepNum
    rw [card_union_of_disjoint hDis,hScard] at hh
    omega
  have hEach (x : Fin 67) (hxR : x ∈ R) :
      bareContacts G D x = 4 ∧
      (∑ y ∈ R.erase x, bareContacts G (D.filter (Bare G x)) y) ≤ 1 := by
    have hxH := (mem_sdiff.mp hxR).1
    have hxS := (mem_sdiff.mp hxR).2
    have hx8 : spokes G H x ≠ 8 := fun hx8 => hxS (hMarks (mem_filter.mpr ⟨hxH,hx8⟩))
    obtain ⟨e,hxJ,hn,hw,hk,hr,_,_,_,hCharge⟩ :=
      three_marks_all_nine_seven_regular_root_incidence ctx hH hAlpha h hm hRows hxH hx8
    have hEMarks : e.marks.card = 3 := hm
    have hAllMarks : e.marks ⊆ e.J := by
      have hh := card_sdiff_add_card_inter e.marks e.J
      rw [inter_comm] at hh
      change (e.marks \ e.J).card + e.markCount = e.marks.card at hh
      have hz : (e.marks \ e.J).card = 0 := by omega
      exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
    have hHighInd : G.IsIndepSet (e.J ∩ H : Finset (Fin 67)) := by
      intro a ha b hb hab hAdj
      exact e.independent (mem_inter.mp ha).1 (mem_inter.mp hb).1 hab hAdj
    have hMarkHigh : (H.filter fun z => spokes G H z = 8) ⊆ e.J ∩ H := by
      intro z hzM
      exact mem_inter.mpr ⟨hAllMarks hzM,(mem_filter.mp hzM).1⟩
    have hHighEq : e.J ∩ H = S :=
      hUnique x hxR (e.J ∩ H) inter_subset_right hHighInd hw hMarkHigh
        (fun hxHigh => hxJ (mem_inter.mp hxHigh).1)
    let Lx := e.J \ H
    let E := D.filter (Bare G x)
    have hPart := card_sdiff_add_card_inter e.J H
    change Lx.card + e.width = e.J.card at hPart
    have hLcard : Lx.card = 4 := by omega
    have hLbare : Lx.filter (Bare G x) = Lx := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      change Lx.card ≤ e.retainedLow x
      omega
    have hLsub : Lx ⊆ E := by
      intro l hl
      have hlJ := (mem_sdiff.mp hl).1
      have hlH := (mem_sdiff.mp hl).2
      have hlBare : Bare G x l := by
        have hh : l ∈ Lx.filter (Bare G x) := hLbare.symm ▸ hl
        exact (mem_filter.mp hh).2
      have hlZero : bareContacts G S l = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hzS := (mem_filter.mp hz).1
        have hlz := (mem_filter.mp hz).2
        have hzJ : z ∈ e.J := (mem_inter.mp (hHighEq.symm ▸ hzS : z ∈ e.J ∩ H)).1
        exact e.independent hlJ hzJ hlz.1.ne hlz.1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hlH⟩,hlZero⟩,hlBare⟩
    have hEind : G.IsIndepSet E := bareNeighbors_independent G D x
    have hEsub : E ⊆ D := filter_subset _ _
    have hEupper := hAlphaD E hEsub hEind
    have hEcard : E.card = 4 := by have hh := card_le_card hLsub; omega
    have hLE : Lx = E := eq_of_subset_of_card_le hLsub (by omega)
    have hHEq : H \ e.J = R := by
      ext z
      simp only [R,mem_sdiff]
      constructor
      · intro hz
        exact ⟨hz.1,fun hzS => hz.2 ((mem_inter.mp (hHighEq.symm ▸ hzS : z ∈ e.J ∩ H)).1)⟩
      · intro hz
        exact ⟨hz.1,fun hzJ => hz.2 (hHighEq ▸ mem_inter.mpr ⟨hzJ,hz.1⟩)⟩
    have hOff := hCharge
    change (∑ y ∈ (H \ e.J).erase x, bareContacts G Lx y) + e.lowExcess ≤ 1 at hOff
    rw [hHEq,hLE] at hOff
    refine ⟨?_,?_⟩
    · change E.card = 4
      exact hEcard
    · change (∑ y ∈ R.erase x, bareContacts G E y) ≤ 1
      omega
  have hRow : ∀ x ∈ R, bareContacts G D x = 4 := fun x hx => (hEach x hx).1
  have hOff : ∀ x ∈ R, (∑ y ∈ R.erase x, bareContacts G (D.filter (Bare G x)) y) ≤ 1 :=
    fun x hx => (hEach x hx).2
  let O := D.filter fun l => 0 < bareContacts G R l
  have hEq (x : Fin 67) (hx : x ∈ R) : O.filter (Bare G x) = D.filter (Bare G x) := by
    apply Subset.antisymm (filter_subset_filter _ (filter_subset _ _))
    intro l hl
    have hlD := (mem_filter.mp hl).1
    have hlBare := (mem_filter.mp hl).2
    have hPos : 0 < bareContacts G R l := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,flipBare hlBare⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hlD,hPos⟩,hlBare⟩
  have hRowO (x : Fin 67) (hx : x ∈ R) : bareContacts G O x = 4 := by
    change (O.filter (Bare G x)).card = 4
    rw [hEq x hx]
    exact hRow x hx
  have hOffO (x : Fin 67) (hx : x ∈ R) :
      (∑ y ∈ R.erase x, bareContacts G (O.filter (Bare G x)) y) ≤ 1 := by
    rw [hEq x hx]
    exact hOff x hx
  change 18 ≤ O.card
  exact five_four_bare_rows_low_incidence_card R O hRcard hRowO hOffO

#print axioms three_marks_unique_high_half_eighteen_owned_lows
end Erdos151.Order67.AfterIsolation
