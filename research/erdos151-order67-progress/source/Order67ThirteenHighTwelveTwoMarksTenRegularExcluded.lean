import Order67ThirteenHighTwelveTwoMarksTenRegularEndpoint
import Order67ThirteenHighTwelvePrivateCapacitySplit
import Order67ThirteenHighTwelveMarkedTwoLargeHighs

/-! Two marks and one more isolated high cannot leave a two-regular graph on the remaining ten. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (lows spokes)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem two_marks_ten_regular_family_impossible {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12) (hH : H.card = 13)
    (hUH : U ⊆ H) (hu : U.card = 10) (hm : (H.filter (fun z => spokes G H z = 8)).card ≤ 2)
    (hReg : ∀ x ∈ U, bareContacts G U x = 2)
    (hHigh : ∀ x ∈ U, bareContacts G H x = 2 ∧ bareDegree G x ≤ 9)
    (hRest : ∀ y ∈ H \ U, bareDegree G y ≤ 8)
    {x : Fin 67} (hx : x ∈ U) (hx9 : bareDegree G x = 9) : False := by
  have probe := fun {z : Fin 67} (hz : z ∈ U) (h9 : bareDegree G z = 9) =>
    two_marks_ten_regular_nine_endpoint ctx ha hH hUH hu hm hReg hHigh hRest hz h9
  obtain ⟨e,hv,hs,hd,he,hNine,_,hFull,_⟩ := probe hx hx9
  let S := e.J ∩ H
  let V := S ∩ U
  let O := U \ V
  have hAll (y : Fin 67) (hy : y ∈ U) : bareDegree G y = 9 := by
    by_cases hin : y ∈ V
    · exact hNine y hin
    have ht := hFull y (mem_sdiff.mpr ⟨hy,hin⟩)
    change bareContacts G V y = 2 at ht
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < bareContacts G V y from ht.symm ▸ (by decide : 0 < 2))
    obtain ⟨hjV,hb⟩ := mem_filter.mp hj
    obtain ⟨f,_,_,_,_,hGrades,hKeep,_,_⟩ := probe (mem_inter.mp hjV).2 (hNine j hjV)
    exact hGrades y (mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,flipBare hb⟩,hUH hy⟩),hy⟩)
  have hFour (y : Fin 67) (hy : y ∈ U) : 4 ≤ (highBarePrivateFiber G H y).card := by
    obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := probe hy (hAll y hy)
    exact hh
  have hO : O ⊆ H \ e.J := fun j hj => mem_sdiff.mpr ⟨hUH (mem_sdiff.mp hj).1,fun hjJ =>
    (mem_sdiff.mp hj).2 (mem_inter.mpr ⟨mem_inter.mpr ⟨hjJ,hUH (mem_sdiff.mp hj).1⟩,(mem_sdiff.mp hj).1⟩)⟩
  have hOc : O.card = 5 := by
    change (U \ V).card = 5
    rw [card_sdiff_of_subset (inter_subset_right : V ⊆ U),hu,hv]
  have hCap := selected_spokes_private_capacity e (inter_subset_left : V ⊆ S) hO
  have hIn := sum_le_sum (s := V) (fun y hy => hFour y (mem_inter.mp hy).2)
  have hOut := sum_le_sum (s := O) (fun y hy => hFour y (mem_sdiff.mp hy).1)
  have hSeven (y : Fin 67) (hy : y ∈ S) : 7 ≤ spokes G H y := by
    have hh := single_le_sum (s := S) (f := fun j => 7-spokes G H j) (fun _ _ => Nat.zero_le _) hy
    change 7-spokes G H y ≤ e.deficit at hh
    omega
  have hSum := sum_le_sum hSeven
  simp only [sum_const,smul_eq_mul] at hIn hOut hSum
  have hLow54 : (lows H).card = 54 := by simp [lows,card_sdiff_of_subset (subset_univ H),hH]
  change (∑ j ∈ S,spokes G H j) + (∑ j ∈ V,_) + 2*(∑ j ∈ O,_) ≤ _ at hCap
  change V.card = 5 at hv
  change S.card = 8 at hs
  omega

theorem rank_twelve_original_two_marks_isolate_needs_another_exception {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z = 8
    M.card = 2 → ∀ t ∈ H \ M, bareContacts G H t = 0 →
      ∃ z ∈ H \ insert t M, bareContacts G H z ≠ 2 := by
  intro H M hm t ht ht0
  by_contra! hTwo
  let U := H \ insert t M
  have htH := (mem_sdiff.mp ht).1
  have htM := (mem_sdiff.mp ht).2
  have hH : H.card = 13 := hc
  have hUH : U ⊆ H := sdiff_subset
  have hu : U.card = 10 := by
    change (H \ insert t M).card = 10
    rw [card_sdiff_of_subset (insert_subset htH (filter_subset _ _)),card_insert_of_notMem htM,hm,hH]
  have hm1 : 1 ≤ M.card := by omega
  have h := original_graph_after_isolation hG hc hn ha hm1
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hh
    exact hv (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hn hLow y⟩
  have hHigh (y : Fin 67) (hy : y ∈ U) : bareContacts G H y = 2 ∧ bareDegree G y ≤ 9 := by
    have hSp := ctx.spokesCap y (hUH hy)
    have hOff : spokes G H y ≠ 8 := fun hb => (mem_sdiff.mp hy).2 (mem_insert_of_mem (mem_filter.mpr ⟨hUH hy,hb⟩))
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
    exact ⟨hTwo y hy,by have := hTwo y hy; omega⟩
  have hRest (y : Fin 67) (hy : y ∈ H \ U) : bareDegree G y ≤ 8 := by
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hy
    have hmem : y ∈ insert t M := by by_contra hh; exact hyU (mem_sdiff.mpr ⟨hyH,hh⟩)
    rcases mem_insert.mp hmem with rfl|hyM
    · have := ctx.spokesCap y hyH
      have := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
      omega
    · exact (marked_grade h y hyH (mem_filter.mp hyM).2).le
  have hReg (y : Fin 67) (hy : y ∈ U) : bareContacts G U y = 2 := by
    have he : U.filter (Bare G y) = H.filter (Bare G y) := by
      apply Subset.antisymm (filter_subset_filter _ hUH)
      intro z hz
      obtain ⟨hzH,hb⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzH,?_⟩,hb⟩
      intro htm
      rcases mem_insert.mp htm with rfl|hzM
      · have hPos : 0 < bareContacts G H z := card_pos.mpr ⟨y,mem_filter.mpr ⟨hUH hy,flipBare hb⟩⟩
        omega
      · exact (h.1 z hzH (mem_filter.mp hzM).2).1 y (hUH hy) hb.1.symm
    exact (congrArg card he).trans (hHigh y hy).1
  obtain ⟨u,huM⟩ := card_pos.mp hm1
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) u)
  have hGe := marked_row_two_large_highs ctx hH ha (fun _ hz => (by decide : 5 ≤ 6).trans (mem_filter.mp hz).2)
    h (mem_filter.mp huM).1 (mem_filter.mp huM).2 e
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hGe)
  have hxH := (mem_inter.mp (mem_filter.mp hx).1).2
  have hx9 := (mem_filter.mp hx).2
  have hxU : x ∈ U := by by_contra hh; have := hRest x (mem_sdiff.mpr ⟨hxH,hh⟩); omega
  exact two_marks_ten_regular_family_impossible ctx ha hH hUH hu hm.le hReg hHigh hRest hxU ((hHigh x hxU).2.antisymm hx9)

#print axioms two_marks_ten_regular_family_impossible
#print axioms rank_twelve_original_two_marks_isolate_needs_another_exception
end Erdos151.Order67.AfterIsolation
