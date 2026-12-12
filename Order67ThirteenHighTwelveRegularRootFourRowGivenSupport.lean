import Order67ThirteenHighTwelveThreeMarksNineSevenIncidence
import Order67ThirteenHighTwelveThreeMarksNineSevenPure
import Order67ThirteenHighTwelveEightHighDisjointSafeLowBound
import Order67ThirteenHighTwelveNoEightTenNeighborClique

/-! At reservoir equality a root retains exactly four lows and every other omitted high misses them. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open LocalEndpoint (Endpoint)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {x : Fin 67}

theorem regular_root_four_row_given_support
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (e : Endpoint G H I) (hn : e.J.card = 12) (hw : e.width = 8) (hk : e.markCount = 3)
    (hr : e.retainedLow x = 4)
    (hCharge : (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1)
    :
    let S := e.J ∩ H
    let D := (lows H).filter fun l => bareContacts G S l = 0
    let E := D.filter (Bare G x)
    E.card = 4 ∧ (∑ y ∈ (H \ S).erase x, bareContacts G E y) ≤ 1 := by
  let S := e.J ∩ H
  let D := (lows H).filter fun l => bareContacts G S l = 0
  let E := D.filter (Bare G x)
  let Lx := e.J \ H
  have hSsub : S ⊆ H := inter_subset_right
  have hSind : G.IsIndepSet S := by
    intro a ha b hb hab hadj
    exact e.independent (mem_inter.mp ha).1 (mem_inter.mp hb).1 hab hadj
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
      exact (mem_sdiff.mp (hDsub (hT hzT))).2 (hSsub hzS))
    have hUnion : G.IsIndepSet ((S ∪ T : Finset (Fin 67)) : Set (Fin 67)) := by
      intro a ha b hb hab hAdj
      rcases mem_union.mp ha with haS | haT <;> rcases mem_union.mp hb with hbS | hbT
      · exact hSind haS hbS hab hAdj
      · exact hMiss b (hT hbT) a haS hAdj
      · exact hMiss a (hT haT) b hbS hAdj.symm
      · exact hTind haT hbT hab hAdj
    have hh := hUnion.card_le_indepNum
    rw [card_union_of_disjoint hDis] at hh
    change S.card + T.card ≤ G.indepNum at hh
    change e.width + T.card ≤ G.indepNum at hh
    omega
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
    have hlBare : Bare G x l := (mem_filter.mp (hLbare.symm ▸ hl : l ∈ Lx.filter (Bare G x))).2
    have hlZero : bareContacts G S l = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hzS := (mem_filter.mp hz).1
      have hlz := (mem_filter.mp hz).2
      exact e.independent hlJ (mem_inter.mp hzS).1 hlz.1.ne hlz.1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hlH⟩,hlZero⟩,hlBare⟩
  have hEind : G.IsIndepSet E := bareNeighbors_independent G D x
  have hEupper := hAlphaD E (filter_subset _ _) hEind
  have hEcard : E.card = 4 := by have hh := card_le_card hLsub; omega
  have hLE : Lx = E := eq_of_subset_of_card_le hLsub (by omega)
  have hHEq : H \ e.J = H \ S := by
    ext z
    simp only [S,mem_sdiff,mem_inter]
    tauto
  refine ⟨hEcard,?_⟩
  change (∑ y ∈ (H \ S).erase x, bareContacts G E y) ≤ 1
  change (∑ y ∈ (H \ e.J).erase x, bareContacts G Lx y) + e.lowExcess ≤ 1 at hCharge
  rw [hHEq,hLE] at hCharge
  omega

#print axioms regular_root_four_row_given_support
end Erdos151.Order67.AfterIsolation
