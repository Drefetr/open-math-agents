import Order67ThirteenHighTwelveTwoMarkOldProbeGradeCount
import Order67ThirteenHighTwelveTwoMarkIncidence
import Order67ThirteenHighTwelveAfterIsolationLowPurity
import Order67GraphTerminalOverlap

/-! Two marked choices in an old probe overfill its discarded low spokes. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem two_mark_old_two_marks_impossible_if_outside_universal
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hm : (H.filter fun u => spokes G H u = 8).card = 2)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    {x a y : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x))
    (f : LocalEndpoint.Endpoint G H (bareRow G a))
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6)
    (hxE : x ∉ e.J) (hM : e.marks ⊆ e.J) (hWidthE : e.width = 8) (hEx : e.lowExcess = 0)
    (hKeep : bareRow G x ∩ H ⊆ e.J)
    (hQ : ∀ z ∈ (e.J ∩ H) \ e.marks, bareDegree G z = 9 ∧ spokes G H z = 7)
    (hCols : ∀ z ∈ (H \ e.J).erase x, bareContacts G (e.J ∩ H) z = 2)
    (ha : a ∈ bareRow G x ∩ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (haF : a ∉ f.J) (hxF : x ∈ f.J)
    (hyY : y ∈ (H \ e.J).erase x) (hyF : y ∈ f.J)
    (hyAll : ∀ z ∈ ((H \ e.J).erase x).erase y, Bare G y z)
    (hfSize : f.J.card = 11) (hfWidth : f.width = 6) (hfMarks : f.markCount = 2) : False := by
  let M := e.marks
  let O := bareRow G x ∩ H
  let T := (e.J ∩ H) \ M
  let Z := T \ O
  let Y := (H \ e.J).erase x
  let P := M ∪ Z
  have hM2 : M.card = 2 := hm
  obtain ⟨hO4,hT6,hZ2,hY4,hOT,hOld,hNew,hOutside⟩ :=
    two_mark_terminal_old_new_incidence hH hIso e hxH hx10 hx6 hxE (by exact hm) hM hWidthE hKeep hQ hCols
  have hMsel : M ⊆ f.J := by
    have hSub : f.J ∩ M ⊆ M := inter_subset_right
    have hCard : (f.J ∩ M).card = M.card := by
      change f.markCount = e.marks.card
      have hMarks2 : e.marks.card = 2 := hm
      omega
    have he : f.J ∩ M = M := eq_of_subset_of_card_le hSub (by omega)
    intro z hz
    exact (mem_inter.mp (he.symm ▸ hz)).1
  have hMSelE : M ⊆ e.J := hM
  have hZSelE : Z ⊆ e.J := by
    intro z hz
    exact (mem_inter.mp (mem_sdiff.mp (mem_sdiff.mp hz).1).1).1
  have hMZ : Disjoint M Z := Finset.disjoint_left.mpr fun z hzM hzZ =>
    (mem_sdiff.mp (mem_sdiff.mp hzZ).1).2 hzM
  have hP4 : P.card = 4 := by
    change (M ∪ Z).card = 4
    rw [card_union_of_disjoint hMZ,hM2,hZ2]
  have hxP : x ∉ P := fun h => hxE ((union_subset hMSelE hZSelE) h)
  have hyE : y ∉ e.J := (mem_sdiff.mp (mem_erase.mp hyY).2).2
  have hyx : y ≠ x := (mem_erase.mp hyY).1
  have hyP : y ∉ P := fun h => hyE ((union_subset hMSelE hZSelE) h)
  have hSub : f.J ∩ H ⊆ insert x (insert y P) := by
    intro z hz
    obtain ⟨hzF,hzH⟩ := mem_inter.mp hz
    by_cases hzx : z = x
    · exact mem_insert.mpr (Or.inl hzx)
    by_cases hzy : z = y
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hzy))
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    by_cases hzE : z ∈ e.J
    · by_cases hzM : z ∈ M
      · exact mem_union_left Z hzM
      · have hzT : z ∈ T := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzE,hzH⟩,hzM⟩
        have hzO : z ∉ O := by
          intro hzO
          have hxz := (mem_filter.mp (mem_inter.mp hzO).1).2
          exact f.independent hxF hzF hxz.1.ne hxz.1
        exact mem_union_right M (mem_sdiff.mpr ⟨hzT,hzO⟩)
    · have hzY : z ∈ Y := mem_erase.mpr ⟨hzx,mem_sdiff.mpr ⟨hzH,hzE⟩⟩
      have hyz := hyAll z (mem_erase.mpr ⟨hzy,hzY⟩)
      exact (f.independent hyF hzF hyz.1.ne hyz.1).elim
  have hxInsert : x ∉ insert y P := by simp [hxP,Ne.symm hyx]
  have hYinsert : y ∉ P := hyP
  have hCap : (insert x (insert y P)).card = 6 := by
    rw [card_insert_of_notMem hxInsert,card_insert_of_notMem hYinsert,hP4]
  have hEq : f.J ∩ H = insert x (insert y P) := eq_of_subset_of_card_le hSub (by
    rw [hCap]
    change 6 ≤ f.width
    omega)
  have hPsel : P ⊆ f.J := by
    intro z hz
    have hzS : z ∈ f.J ∩ H := hEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem hz)
    exact (mem_inter.mp hzS).1
  have hPselE : P ⊆ e.J := union_subset hMSelE hZSelE
  have haE : a ∈ e.J := hKeep ha
  have hLowPure (z : Fin 67) (hz : z ∈ P) (l : Fin 67) (hlH : l ∉ H) (hzl : G.Adj z l) : Bare G z l := by
    rcases mem_union.mp hz with hzM | hzZ
    · have hz8 := (mem_filter.mp hzM).2
      exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hz8 hlH hzl
    · have hzT : z ∈ T := (mem_sdiff.mp hzZ).1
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
  have hOld : ∀ l ∈ bareRow G a, Bare G a l := fun l hl => (mem_filter.mp hl).2
  have hCap := ordinary_terminal_shared_low_good_le f.chain hGain hOld e.independent haE haF hPsel hPselE hLowPure
  change P.card ≤ f.steps + e.lowExcess at hCap
  omega

#print axioms two_mark_old_two_marks_impossible_if_outside_universal
end Erdos151.Order67.AfterIsolation
