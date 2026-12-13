import Order67ThirteenHighTwelveLeafCorePhysicalEdge
import Order67ThirteenHighTwelveLeafCoreMarkedSpokeCapacity
import Order67ThirteenHighTwelveLeafCoreLowPacking
import Order67ThirteenHighTwelveThreeMarkLeafGradePropagation

/-! With three eight-spoke highs, an unmarked high has at least three bare neighbours among the highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open RankElevenLowIncidence (highMask)
open RankTwelveCrossing (flipBare)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem rank_twelve_original_three_marks_unmarked_degree_at_least_three {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z = 8
    M.card=3 → ∃ z ∈ H \ M, 3 ≤ bareContacts G H z := by
  intro H M hm
  by_contra! hLess
  let U := H \ M
  let F := U.filter (fun z => bareContacts G H z=2)
  have hFH : F ⊆ H := (filter_subset _ _).trans sdiff_subset
  have hDeg (z : Fin 67) (hz : z ∈ H) (hOff : spokes G H z ≠ 8) : bareContacts G H z ≤ 2 := by
    have hh := hLess z (mem_sdiff.mpr ⟨hz,fun hmz => hOff (mem_filter.mp hmz).2⟩)
    omega
  have hH : H.card = 13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hHigh (z : Fin 67) (hz : z ∈ H) : 5 ≤ bareDegree G z := (by decide : 5 ≤ 6).trans (mem_filter.mp hz).2
  have hp : 1 ≤ M.card := by omega
  have h := original_graph_after_isolation hG hc hn ha hp
  have hP := RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hc hn ha
  have hIrr := rank_twelve_original_three_marks_not_two_regular hG hc hn ha hm
  have hLeaf := rank_twelve_original_three_marks_degree_two_leaves hG hc hn ha hm hDeg
  have hWidth {J : Finset (Fin 67)} (hi : G.IsIndepSet J) :=
    three_mark_leaf_core_independent_widths ctx hH h hm hDeg hLeaf hi
  have hCap (z : Fin 67) (hz : z ∈ H) : bareDegree G z ≤ 9 := by
    by_cases hz8 : spokes G H z = 8
    · rw [marked_grade h z hz hz8]; decide
    have hd := hDeg z hz hz8
    have hs := ctx.spokesCap z hz
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    omega
  obtain ⟨x,hx,_,_,_,_,hLower,_⟩ := original_positive_marks_independent_large_pair hG hc hn ha hp
  have hx9 := (hCap x hx).antisymm hLower
  have hRows (z : Fin 67) (hz : z ∈ H) (hOff : spokes G H z ≠ 8) :
      bareContacts G H z=1 ∨ bareContacts G H z=2 ∧ bareDegree G z=9 := by
    have hzU : z ∈ U := mem_sdiff.mpr ⟨hz,fun hzm => hOff (mem_filter.mp hzm).2⟩
    have lo : 1 ≤ bareContacts G H z := hLeaf.1 z hzU
    have hi := hDeg z hz hOff
    by_cases hd : bareContacts G H z=1
    · exact Or.inl hd
    have h2 : bareContacts G H z=2 := by omega
    exact Or.inr ⟨h2,three_mark_internal_grade_nine ctx hH ha h hm hDeg hIrr hx hx9 hz hOff h2⟩
  obtain ⟨hFc,hFreg⟩ := leaf_core_physical_regular_eight ctx hH ha hHigh h hP hm hCap hDeg hIrr
    (fun _ hi => hWidth hi) hRows hx hx9
  have hF9 (z : Fin 67) (hz : z ∈ F) : bareDegree G z=9 ∧ spokes G H z=7 := by
    obtain ⟨hzU,h2⟩ := mem_filter.mp hz
    have hOff : spokes G H z ≠ 8 := fun hz8 => (mem_sdiff.mp hzU).2 (mem_filter.mpr ⟨hFH hz,hz8⟩)
    have h9 := ((hRows z (hFH hz) hOff).resolve_left (by omega)).2
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    exact ⟨h9,by omega⟩
  obtain ⟨m,hmM⟩ := card_pos.mp hp
  obtain ⟨hmH,hm8⟩ := mem_filter.mp hmM
  have hmF : m ∉ F := fun hh => (mem_sdiff.mp (mem_filter.mp hh).1).2 hmM
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) m)
  obtain ⟨hwU,hwN⟩ := hWidth e.independent
  obtain ⟨hmJ,hn11,hw6,hr5,_,hr77,_,_⟩ := leaf_core_mark_terminal ctx hH ha hHigh h hm hCap
    hmH hm8 e hwU hwN
  have hNine : F ∩ e.J = (e.J ∩ H).filter (fun z => bareDegree G z=9) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzF,hzJ⟩ := mem_inter.mp hz
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hzJ,hFH hzF⟩,(hF9 z hzF).1⟩
    · intro hz
      obtain ⟨hzJH,hz9⟩ := mem_filter.mp hz
      have hzH := (mem_inter.mp hzJH).2
      have hOff : spokes G H z ≠ 8 := fun hv => (by omega : bareDegree G z ≠ 8) (marked_grade h z hzH hv)
      have hd := hDeg z hzH hOff
      have hs := ctx.spokesCap z hzH
      have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzH,fun hzm => hOff (mem_filter.mp hzm).2⟩,
        by omega⟩,(mem_inter.mp hzJH).1⟩
  have hFour : (F ∩ e.J).card=4 := by
    rw [hNine]
    have hh := leaf_core_endpoint_raw ctx e hCap
    omega
  have hPure (z : Fin 67) (hz : z ∈ F) (l : Fin 67) (_ : l ∉ H) (hb : G.Adj z l) : Bare G z l :=
    three_marks_max_nine_nine_seven_pure ctx hH ha h hm hCap (hFH hz) (hF9 z hz).1 (hF9 z hz).2 l hb
  apply leaf_core_marked_spoke_capacity_impossible ctx h hFH hFc hFreg hPure hmH hm8 hmF e hmJ hn11 hr5 hr77 hFour
  · intro l hl hb
    have hmT : m ∈ highMask G H l := mem_filter.mpr ⟨hmH,flipBare hb⟩
    apply (leaf_core_low_column_cap_of_endpoint_supports hFc hFH hFreg hl hmT hmF ?_).2
    intro z hz
    obtain ⟨e,hZero,hMarks,hKeep,_⟩ := leaf_core_physical_support ctx hH ha h hm hDeg hIrr (hFH hz) (hF9 z hz).1
    exact ⟨e,hZero,hMarks hmM,fun t ht => hKeep t (hFH (mem_filter.mp ht).1) (mem_filter.mp ht).2⟩

#print axioms rank_twelve_original_three_marks_unmarked_degree_at_least_three
end Erdos151.Order67.AfterIsolation
