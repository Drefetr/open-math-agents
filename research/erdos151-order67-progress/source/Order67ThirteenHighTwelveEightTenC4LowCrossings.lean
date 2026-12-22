import Order67ThirteenHighTwelveEightTenC4Exterior
import Order67ThirteenHighTwelveEightTenEightCrossingLows

/-! The eight highs outside one isolate group force four crossings at each of its shared lows. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenC4Frame

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenC4Frame G H}

abbrev IsolatePairs.otherHighs (p : f.IsolatePairs) : Finset (Fin 67) := f.cycleSet ∪ (p.right ∪ p.rightMates)

theorem IsolatePairs.left_mem_isolates (p : f.IsolatePairs) {v : Fin 67} (hv : v ∈ p.left) : v ∈ f.isolateSet :=
  p.isolate_cover ▸ mem_union_left _ hv

theorem IsolatePairs.right_mem_isolates (p : f.IsolatePairs) {v : Fin 67} (hv : v ∈ p.right) : v ∈ f.isolateSet :=
  p.isolate_cover ▸ mem_union_right _ hv

theorem IsolatePairs.otherHighs_card (p : f.IsolatePairs) : p.otherHighs.card = 8 := by
  have hRC : Disjoint p.right p.rightMates := Finset.disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp (p.mate_subsets.2 hy)).2 (mem_sdiff.mp (p.right_mem_isolates hx)).1
  have hRest : Disjoint f.cycleSet (p.right ∪ p.rightMates) := Finset.disjoint_left.mpr fun x hx hy => by
    rcases mem_union.mp hy with h | h
    · exact (mem_sdiff.mp (p.right_mem_isolates h)).2 hx
    · exact (mem_sdiff.mp (p.mate_subsets.2 h)).2 (f.cycle_subset hx)
  unfold otherHighs
  rw [card_union_of_disjoint hRest, card_union_of_disjoint hRC,f.cycle_card,p.right_card,p.right_mate_card]

theorem IsolatePairs.otherHighs_sub (p : f.IsolatePairs) : p.otherHighs ⊆ H := by
  have hPH : eightTenHighs G H ⊆ H := filter_subset _ _
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact hPH (f.cycle_subset hx)
  rcases mem_union.mp hx with hx | hx
  · exact hPH (mem_sdiff.mp (p.right_mem_isolates hx)).1
  · exact (mem_sdiff.mp (p.mate_subsets.2 hx)).1

theorem IsolatePairs.left_misses_otherHighs (p : f.IsolatePairs) {v : Fin 67} (hv : v ∈ p.left) : v ∉ p.otherHighs := by
  intro h
  rcases mem_union.mp h with h | h
  · exact (mem_sdiff.mp (p.left_mem_isolates hv)).2 h
  rcases mem_union.mp h with h | h
  · exact Finset.disjoint_left.mp p.isolates_disjoint hv h
  · exact (mem_sdiff.mp (p.mate_subsets.2 h)).2 (mem_sdiff.mp (p.left_mem_isolates hv)).1

theorem IsolatePairs.other_highs_cross (p : f.IsolatePairs)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {z v : Fin 67} (hz : z ∈ (H \ eightTenHighs G H) \ (p.leftMates ∪ p.rightMates)) (hv : v ∈ p.left) :
    ∀ x ∈ p.otherHighs, ∃ l ∈ bareRow G v \ H, Bare G x l := by
  classical
  have hz' : z ∈ (H \ eightTenHighs G H) \ (p.swap.leftMates ∪ p.swap.rightMates) := by
    change z ∈ (H \ eightTenHighs G H) \ (p.rightMates ∪ p.leftMates)
    rwa [union_comm]
  have hPH : eightTenHighs G H ⊆ H := filter_subset _ _
  have hvIso := p.left_mem_isolates hv
  obtain ⟨hvH,hv8,_⟩ := mem_filter.mp (mem_sdiff.mp hvIso).1
  obtain ⟨a,b,hab,hAB⟩ := card_eq_two.mp p.left_mate_card
  have ha : a ∈ p.leftMates := by rw [hAB]; exact mem_insert_self _ _
  have hb : b ∈ p.leftMates := by rw [hAB]; simp
  have hVa : Bare G v a := (mem_filter.mp ((p.left_rows v hv).symm ▸ ha)).2
  have hVb : Bare G v b := (mem_filter.mp ((p.left_rows v hv).symm ▸ hb)).2
  have haH := (mem_sdiff.mp (p.mate_subsets.1 ha)).1
  have hbH := (mem_sdiff.mp (p.mate_subsets.1 hb)).1
  have hPure (x : Fin 67) (hx : x ∈ p.otherHighs) : PureAt G x := by
    have hP (x : Fin 67) (h : x ∈ eightTenHighs G H) : PureAt G x := by
      obtain ⟨hxH,h8,h10⟩ := mem_filter.mp h
      exact rank_twelve_eight_ten_pure ctx hH hAlpha hxH h10 h8
    rcases mem_union.mp hx with h | h
    · exact hP x (f.cycle_subset h)
    rcases mem_union.mp h with h | h
    · exact hP x (mem_sdiff.mp (p.right_mem_isolates h)).1
    · exact (p.swap.left_mates_profile ctx hH hAlpha hz' x h).2.2.2
  have hRightMiss (x y : Fin 67) (hx : x ∈ p.otherHighs) (hy : y ∈ p.leftMates) : ¬ G.Adj x y := by
    intro hxy
    have hb := hPure x hx y hxy
    have hyH := p.mate_subsets.1 hy
    rcases mem_union.mp hx with hx | hx
    · exact f.cycle_no_exterior hx hyH hb
    rcases mem_union.mp hx with hx | hx
    · have h := mem_filter.mpr ⟨hyH,hb⟩
      exact Finset.disjoint_left.mp p.mates_disjoint hy (p.right_rows x hx ▸ h)
    · have hyz := (p.left_mates_profile ctx hH hAlpha hz y hy).2.2.1
      have hxz := (p.swap.left_mates_profile ctx hH hAlpha hz' x hx).2.2.1
      exact hyz.2 ⟨x,hxy,hxz.1⟩
  have hRightDistinct (x y : Fin 67) (hx : x ∈ p.otherHighs) (hy : y ∈ p.leftMates) : x ≠ y := by
    rintro rfl
    have hyH := (mem_sdiff.mp (p.mate_subsets.1 hy)).2
    rcases mem_union.mp hx with hx | hx
    · exact hyH (f.cycle_subset hx)
    rcases mem_union.mp hx with hx | hx
    · exact hyH (mem_sdiff.mp (p.right_mem_isolates hx)).1
    · exact Finset.disjoint_left.mp p.mates_disjoint hy hx
  intro x hx
  obtain ⟨l,hl,hxl⟩ := rank_twelve_eight_spokes_other_high_meets_low_row ctx hH hAlpha hvH hv8 haH hbH
    (p.otherHighs_sub hx) hab (hRightDistinct x a hx ha) (hRightDistinct x b hx hb) hVa hVb
    (hRightMiss x a hx ha) (hRightMiss x b hx hb)
  exact ⟨l,hl,hPure x hx l hxl⟩

#print axioms IsolatePairs.other_highs_cross
end Erdos151.Order67.RankTwelveCrossing.EightTenC4Frame
