import Order67ThirteenHighTwelveTwoMarkIncidence
import Order67ThirteenHighTwelveAfterIsolationLowPurity
import Order67GraphTerminalOverlap

/-! A one-mark old probe selects all four outside highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem two_mark_old_one_mark_selects_all_outside
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hm : (H.filter fun u => spokes G H u = 8).card = 2)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    {x a : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x))
    (f : LocalEndpoint.Endpoint G H (bareRow G a))
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6)
    (hxE : x ∉ e.J) (hM : e.marks ⊆ e.J) (hWidthE : e.width = 8) (hEx : e.lowExcess = 0)
    (hKeep : bareRow G x ∩ H ⊆ e.J)
    (hQ : ∀ z ∈ (e.J ∩ H) \ e.marks, bareDegree G z = 9 ∧ spokes G H z = 7)
    (hCols : ∀ z ∈ (H \ e.J).erase x, bareContacts G (e.J ∩ H) z = 2)
    (ha : a ∈ bareRow G x ∩ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (haF : a ∉ f.J) (hxF : x ∈ f.J)
    (hfSize : f.J.card = 11) (hfWidth : f.width = 6) (hfMarks : f.markCount = 1) :
    (H \ e.J).erase x ⊆ f.J := by
  let M := e.marks
  let O := bareRow G x ∩ H
  let T := (e.J ∩ H) \ M
  let Z := T \ O
  let Y := (H \ e.J).erase x
  let MF := f.J ∩ M
  let ZF := f.J ∩ Z
  let YF := f.J ∩ Y
  let P := MF ∪ ZF
  obtain ⟨hO4,hT6,hZ2,hY4,hOT,hOld,hNew,hOutside⟩ :=
    two_mark_terminal_old_new_incidence hH hIso e hxH hx10 hx6 hxE (by exact hm) hM hWidthE hKeep hQ hCols
  change Y.card = 4 at hY4
  have hMF1 : MF.card = 1 := hfMarks
  have hMZ : Disjoint M Z := Finset.disjoint_left.mpr fun z hzM hzZ =>
    (mem_sdiff.mp (mem_sdiff.mp hzZ).1).2 hzM
  have hMFZF : Disjoint MF ZF := Finset.disjoint_left.mpr fun z hzM hzZ =>
    (Finset.disjoint_left.mp hMZ) (mem_inter.mp hzM).2 (mem_inter.mp hzZ).2
  have hPcard : P.card = 1 + ZF.card := by
    change (MF ∪ ZF).card = _
    rw [card_union_of_disjoint hMFZF,hMF1]
  have hZSelE : Z ⊆ e.J := by
    intro z hz
    exact (mem_inter.mp (mem_sdiff.mp (mem_sdiff.mp hz).1).1).1
  have hPsel : P ⊆ f.J := union_subset inter_subset_left inter_subset_left
  have hPselE : P ⊆ e.J := union_subset (inter_subset_right.trans hM) (inter_subset_right.trans hZSelE)
  have haE : a ∈ e.J := hKeep ha
  have hLowPure (z : Fin 67) (hz : z ∈ P) (l : Fin 67) (hlH : l ∉ H) (hzl : G.Adj z l) : Bare G z l := by
    rcases mem_union.mp hz with hzM | hzZ
    · have hz8 := (mem_filter.mp (mem_inter.mp hzM).2).2
      exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hz8 hlH hzl
    · have hzT : z ∈ T := (mem_sdiff.mp (mem_inter.mp hzZ).2).1
      have hzH := (mem_inter.mp (mem_sdiff.mp hzT).1).2
      obtain ⟨hz9,hz7⟩ := hQ z hzT
      have hp := gen03_boundary_high_low_pure ctx hH hAlpha hP (by omega) hGrade hzH (Or.inl ⟨hz9,hz7⟩)
      exact hp l (mem_sdiff.mpr ⟨mem_univ _,hlH⟩) hzl
  have hStep : f.steps = 2 := by
    have hh := f.size
    rw [TwelveHighUpper.bare_row_card a,ha9,hfSize] at hh
    omega
  have hOldWidth : (bareRow G a ∩ H).card = 2 := by
    obtain ⟨hc,_⟩ := bare_row_cut (G := G) (H := H) a
    omega
  have hGain : (f.J ∩ H).card = (bareRow G a ∩ H).card + 2 * f.steps := by
    change f.width = _
    omega
  have hOldBare : ∀ l ∈ bareRow G a, Bare G a l := fun l hl => (mem_filter.mp hl).2
  have hCapacity := ordinary_terminal_shared_low_good_le f.chain hGain hOldBare e.independent haE haF hPsel hPselE hLowPure
  change P.card ≤ f.steps + e.lowExcess at hCapacity
  have hZle : ZF.card ≤ 1 := by omega
  have hSub : f.J ∩ H ⊆ ({x} : Finset (Fin 67)) ∪ MF ∪ YF ∪ ZF := by
    intro z hz
    obtain ⟨hzF,hzH⟩ := mem_inter.mp hz
    by_cases hzx : z = x
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_singleton.mpr hzx)))
    by_cases hzE : z ∈ e.J
    · by_cases hzM : z ∈ M
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hzF,hzM⟩)))
      · have hzT : z ∈ T := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzE,hzH⟩,hzM⟩
        have hzO : z ∉ O := by
          intro hzO
          have hxz := (mem_filter.mp (mem_inter.mp hzO).1).2
          exact f.independent hxF hzF hxz.1.ne hxz.1
        exact mem_union_right _ (mem_inter.mpr ⟨hzF,mem_sdiff.mpr ⟨hzT,hzO⟩⟩)
    · have hzY : z ∈ Y := mem_erase.mpr ⟨hzx,mem_sdiff.mpr ⟨hzH,hzE⟩⟩
      exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hzF,hzY⟩))
  have hCard := card_le_card hSub
  have hUnion1 := card_union_le ({x} : Finset (Fin 67)) MF
  have hUnion2 := card_union_le (({x} : Finset (Fin 67)) ∪ MF) YF
  have hUnion3 := card_union_le ((({x} : Finset (Fin 67)) ∪ MF) ∪ YF) ZF
  have hYlower : 4 ≤ YF.card + ZF.card := by
    change f.width ≤ _ at hCard
    rw [card_singleton] at hUnion1
    dsimp only [YF, ZF, MF] at hCard hUnion1 hUnion2 hUnion3 hMF1 ⊢
    omega
  have hY3 : 3 ≤ YF.card := by omega
  have hZ0 : ZF.card = 0 := by
    by_contra hn
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ZF.card)
    obtain ⟨hzF,hzZ⟩ := mem_inter.mp hz
    have hTwo := hNew z hzZ
    change bareContacts G Y z = 2 at hTwo
    have hSubY : Y.filter (Bare G z) ⊆ Y \ f.J := by
      intro t ht
      obtain ⟨htY,hzt⟩ := mem_filter.mp ht
      exact mem_sdiff.mpr ⟨htY,fun htF => f.independent hzF htF hzt.1.ne hzt.1⟩
    have hh := card_le_card hSubY
    change bareContacts G Y z ≤ (Y \ f.J).card at hh
    have hPart := card_sdiff_add_card_inter Y f.J
    rw [inter_comm] at hPart
    change (Y \ f.J).card + YF.card = Y.card at hPart
    omega
  have hYall : YF.card = Y.card := by
    have hh := card_le_card (inter_subset_right : YF ⊆ Y)
    change (f.J ∩ Y).card = Y.card
    change 4 ≤ (f.J ∩ Y).card + (f.J ∩ Z).card at hYlower
    change (f.J ∩ Z).card = 0 at hZ0
    omega
  have hYeq : YF = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
  intro y hy
  change y ∈ Y at hy
  exact (mem_inter.mp (hYeq.symm ▸ hy)).1

#print axioms two_mark_old_one_mark_selects_all_outside
end Erdos151.Order67.AfterIsolation
