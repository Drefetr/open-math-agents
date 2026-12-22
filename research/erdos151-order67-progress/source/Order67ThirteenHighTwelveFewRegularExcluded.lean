import Order67ThirteenHighTwelveFewRegularEndpoint
import Order67ThirteenHighTwelveOriginalNineSevenAnchors
import Order67ThirteenHighTwelveMarkedTwoLargeHighs

/-! A saturated independent half propagates grade nine. Its twelve roots require sixty different physical lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (lows spokes)
open RankElevenLowIncidence (retained)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem few_regular_nine_family_impossible {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12) (hH : H.card = 13)
    (hUH : U ⊆ H) (hUlo : 11 ≤ U.card) (hUhi : U.card ≤ 12)
    (hReg : ∀ x ∈ U, bareContacts G U x = 2)
    (hHigh : ∀ x ∈ U, bareContacts G H x = 2 ∧ bareDegree G x ≤ 9)
    (hRest : ∀ y ∈ H \ U, bareDegree G y ≤ 8)
    {x : Fin 67} (hx : x ∈ U) (hx9 : bareDegree G x = 9) : False := by
  have probe := fun {z : Fin 67} (hz : z ∈ U) (h9 : bareDegree G z = 9) =>
    few_regular_nine_endpoint ctx ha hH hUH hUlo hUhi hReg hHigh hRest hz h9
  obtain ⟨e,hu,_,_,hs,hAll,_,hFull,_,_⟩ := probe hx hx9
  have hEvery (y : Fin 67) (hy : y ∈ U) : bareDegree G y = 9 := by
    by_cases hin : y ∈ e.J ∩ H
    · exact hAll y hin
    have ht := hFull y (mem_sdiff.mpr ⟨hy,hin⟩)
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < bareContacts G (e.J ∩ H) y by omega)
    obtain ⟨hjS,hb⟩ := mem_filter.mp hj
    obtain ⟨f,_,_,_,_,hGrades,hKeep,_,_,_⟩ := probe (hs hjS) (hAll j hjS)
    exact hGrades y (hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,flipBare hb⟩,hUH hy⟩))
  let C (z : Fin 67) := (lows H).filter fun l => Bare G z l ∧ ∀ y ∈ U, Bare G y l → y = z
  have hFive (z : Fin 67) (hz : z ∈ U) : 5 ≤ (C z).card := by
    obtain ⟨f,_,_,_,_,_,_,_,h5,hOff⟩ := probe hz (hEvery z hz)
    apply h5.trans (card_le_card _)
    intro l hl
    obtain ⟨hlJH,hb⟩ := mem_filter.mp hl
    obtain ⟨hlJ,hlH⟩ := mem_sdiff.mp hlJH
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hlH⟩,hb,?_⟩
    intro y hy hyb
    by_contra hne
    by_cases hSel : y ∈ f.J ∩ H
    · exact f.independent (mem_inter.mp hSel).1 hlJ hyb.1.ne hyb.1
    · have hZero := hOff y (mem_sdiff.mpr ⟨hy,hSel⟩) hne
      have hPos : 0 < bareContacts G (retained G H f.J z) y := card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,hyb⟩⟩
      omega
  have hDis : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → Disjoint (C a) (C b) := by
    intro a _ b hb hne
    apply Finset.disjoint_left.mpr
    intro l hla hlb
    exact hne ((mem_filter.mp hla).2.2 b hb (mem_filter.mp hlb).2.1).symm
  have hTotal : (U.biUnion C).card ≤ (lows H).card :=
    card_le_card (biUnion_subset.mpr (fun z _ => (filter_subset _ _ : C z ⊆ lows H)))
  rw [card_biUnion hDis] at hTotal
  have hCap : (lows H).card = 54 := by simp [lows,card_sdiff_of_subset (subset_univ H),hH]
  have hDemand := sum_le_sum hFive
  rw [sum_const,smul_eq_mul,hu] at hDemand
  omega

theorem rank_twelve_original_few_marks_not_two_regular {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z = 8
    1 ≤ M.card → M.card ≤ 2 → ∃ z ∈ H \ M, bareContacts G H z ≠ 2 := by
  intro H M hm1 hm2
  by_contra! hTwo
  let U := H \ M
  have hUH : U ⊆ H := sdiff_subset
  have hH : H.card = 13 := hc
  have hU : U.card = 13-M.card := by rw [show U = H \ M from rfl,card_sdiff_of_subset (filter_subset _ _),hH]
  have hLo (l : Fin 67) (hl : l ∉ H) : bareDegree G l ≤ 5 := by
    by_contra! hh
    exact hl (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLo,fun v _ => bare_low_spokes_le_eight hG hn hLo v⟩
  have h := original_graph_after_isolation hG hc hn ha hm1
  have hHigh (y : Fin 67) (hy : y ∈ U) : bareContacts G H y = 2 ∧ bareDegree G y ≤ 9 := by
    have hyH := hUH hy
    have hSp := ctx.spokesCap y hyH
    have hOff : spokes G H y ≠ 8 := fun h8 => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyH,h8⟩)
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
    have hd := hTwo y hy
    exact ⟨hd,by omega⟩
  have hReg (y : Fin 67) (hy : y ∈ U) : bareContacts G U y = 2 := by
    have he : U.filter (Bare G y) = H.filter (Bare G y) := by
      ext z
      simp only [U,mem_filter,mem_sdiff]
      refine ⟨fun hz => ⟨hz.1.1,hz.2⟩,fun hz => ⟨⟨hz.1,?_⟩,hz.2⟩⟩
      intro hm
      exact (h.1 z hz.1 (mem_filter.mp hm).2).1 y (hUH hy) hz.2.1.symm
    exact (congrArg card he).trans (hHigh y hy).1
  have hRest (y : Fin 67) (hy : y ∈ H \ U) : bareDegree G y ≤ 8 := by
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hy
    have hyM : y ∈ M := by by_contra hh; exact hyU (mem_sdiff.mpr ⟨hyH,hh⟩)
    exact (marked_grade h y hyH (mem_filter.mp hyM).2).le
  obtain ⟨u,hu⟩ := card_pos.mp hm1
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) u)
  have hGe := marked_row_two_large_highs ctx hH ha (fun _ hz => (by decide : 5 ≤ 6).trans (mem_filter.mp hz).2)
    h (mem_filter.mp hu).1 (mem_filter.mp hu).2 e
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hGe)
  have hxH := (mem_inter.mp (mem_filter.mp hx).1).2
  have hxU : x ∈ U := by
    by_contra hh
    have h8 := hRest x (mem_sdiff.mpr ⟨hxH,hh⟩)
    have h9 := (mem_filter.mp hx).2
    omega
  exact few_regular_nine_family_impossible ctx ha hH hUH (by omega) (by omega) hReg hHigh hRest hxU
    ((hHigh x hxU).2.antisymm (mem_filter.mp hx).2)

#print axioms few_regular_nine_family_impossible
#print axioms rank_twelve_original_few_marks_not_two_regular
end Erdos151.Order67.AfterIsolation
