import Order67ThirteenHighTwelveSevenSpokeCapSaturation
import Order67ThirteenHighTwelveSevenSpokeNoExtension
import Order67ThirteenHighTwelveSevenSpokeCrossing

/-! Actual crossing comparison for two adjacent inactive (10,7) roots. -/
namespace Erdos151.Order67.SevenSpokes

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs bare_row_card)
open ManyHigh (bareRow bare_row_cut)
open LocalEndpoint
open LocalEndpoint.Endpoint
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem inactive_ten_seven_terminal_pair_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) {x y : Fin 67}
    (hxH : x ∈ H) (hyH : y ∈ H)
    (hx10 : bareDegree G x = 10) (hy10 : bareDegree G y = 10)
    (hx7 : spokes G H x = 7) (hy7 : spokes G H y = 7)
    (hxy : Bare G x y) (hxInactive : InactiveMark G H x)
    (hyInactive : InactiveMark G H y)
    (e : Endpoint G H (bareRow G x)) (f : Endpoint G H (bareRow G y))
    (he12 : e.J.card = 12) (hf12 : f.J.card = 12)
    (heWidth : e.width = 7) (hfWidth : f.width = 7) : False := by
  let m := e.marks.card
  let k := e.markCount
  let j := f.markCount
  let δ := e.deficit
  let ε := f.deficit
  let lam := f.lowExcess
  have hxRowCard : (bareRow G x ∩ H).card = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) x).1
    change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hc
    omega
  have hyRowCard : (bareRow G y ∩ H).card = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) y).1
    change (bareRow G y ∩ H).card + spokes G H y = bareDegree G y at hc
    omega
  have heSteps : e.steps = 2 := by
    have hs := e.size
    have hr := (bare_row_card (G := G) x).trans hx10
    rw [he12, hr] at hs
    omega
  have hfSteps : f.steps = 2 := by
    have hs := f.size
    have hr := (bare_row_card (G := G) y).trans hy10
    rw [hf12, hr] at hs
    omega
  have heRow : bareRow G x ∩ H ⊆ e.J := by
    have hg := e.high_growth
    rw [heWidth, hxRowCard, heSteps] at hg
    have hLost : ((bareRow G x ∩ H) \ e.J).card = 0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
  have hfRow : bareRow G y ∩ H ⊆ f.J := by
    have hg := f.high_growth
    rw [hfWidth, hyRowCard, hfSteps] at hg
    have hLost : ((bareRow G y ∩ H) \ f.J).card = 0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
  have hxNotE : x ∉ e.J := by
    intro hxJ
    have hpos : 0 < (bareRow G x ∩ H).card := by rw [hxRowCard]; omega
    obtain ⟨z,hz⟩ := card_pos.mp hpos
    have hzJ := heRow hz
    have hzx : Bare G x z := (mem_filter.mp (mem_inter.mp hz).1).2
    exact e.independent hxJ hzJ (by intro hEq; subst z; exact G.irrefl hzx.1) hzx.1
  have hyx : Bare G y x := by
    exact ⟨hxy.1.symm, by
      rintro ⟨w, hw1, hw2⟩
      exact hxy.2 ⟨w, hw2, hw1⟩⟩
  have hxInF : x ∈ f.J := by
    apply hfRow
    apply mem_inter.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _, hyx⟩, hxH⟩
  have hNo : ∀ z, z ∉ bareRow G x →
      ¬ G.IsIndepSet (↑(insert z (bareRow G x) : Finset (Fin 67)) : Set (Fin 67)) :=
    no_independent_extension_of_ten_seven_row ctx hH hAlpha hP hxH hx10 hx7
  let U := H.filter (fun z => spokes G H z = 8)
  let D := ((lows H).filter (Bare G x)) \ e.J
  have hDsize : D.card ≤ 2 := by
    let A := bareRow G x \ H
    have hAcard : A.card = 7 := by
      have hPart := card_sdiff_add_card_inter (bareRow G x) H
      rw [hxRowCard] at hPart
      have hRow := (bare_row_card (G := G) x).trans hx10
      dsimp [A]
      rw [hRow] at hPart
      omega
    have hRet := e.retains_contacts A (sdiff_subset)
    have hAkeep : 5 ≤ (A ∩ e.J).card := by rw [hAcard, heSteps] at hRet; omega
    have hDsub : D ⊆ A \ e.J := by
      intro z hz
      have hzD := mem_sdiff.mp hz
      have hzB := (mem_filter.mp hzD.1).2
      have hzLow := (mem_filter.mp hzD.1).1
      have hzA : z ∈ A := by
        apply mem_sdiff.mpr
        refine ⟨mem_filter.mpr ⟨mem_univ _, hzB⟩, ?_⟩
        exact (mem_sdiff.mp hzLow).2
      exact mem_sdiff.mpr ⟨hzA,hzD.2⟩
    have hDcard := card_le_card hDsub
    have hPart := card_sdiff_add_card_inter A e.J
    omega
  have hxOldDisjoint : Disjoint (bareRow G x ∩ H) (e.J ∩ e.marks) := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzM
    have hzBare : Bare G x z := (mem_filter.mp (mem_inter.mp hzA).1).2
    have hzMark : z ∈ H.filter (fun w => spokes G H w = 8) := by
      simpa [Endpoint.marks] using (mem_inter.mp hzM).2
    exact hxInactive z hzMark hzBare
  have hxKle : k ≤ m := by
    dsimp [k,m]
    exact card_le_card (inter_subset_right)
  have hyKle : j ≤ m := by
    dsimp [j,m]
    exact card_le_card (inter_subset_right)
  have hk4 : k ≤ 4 := by
    have hSub : (bareRow G x ∩ H) ∪ (e.J ∩ e.marks) ⊆ e.J ∩ H := by
      intro z hz
      rcases mem_union.mp hz with hA | hM
      · exact mem_inter.mpr ⟨heRow hA,(mem_inter.mp hA).2⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hM).1,(mem_filter.mp (mem_inter.mp hM).2).1⟩
    have hUnion := card_union_of_disjoint hxOldDisjoint
    have hCard := card_le_card hSub
    have hUcard : (e.J ∩ H).card = 7 := by simpa [Endpoint.width] using heWidth
    rw [hUnion,hxRowCard,show (e.J ∩ e.marks).card = k from rfl,hUcard] at hCard
    exact by dsimp [k] at hCard; omega
  have hj4 : j ≤ 4 := by
    have hyOldDisjoint : Disjoint (bareRow G y ∩ H) (f.J ∩ f.marks) := by
      apply Finset.disjoint_left.mpr
      intro z hzA hzM
      have hzBare : Bare G y z := (mem_filter.mp (mem_inter.mp hzA).1).2
      have hzMark : z ∈ H.filter (fun w => spokes G H w = 8) := by
        simpa [Endpoint.marks] using (mem_inter.mp hzM).2
      exact hyInactive z hzMark hzBare
    have hSub : (bareRow G y ∩ H) ∪ (f.J ∩ f.marks) ⊆ f.J ∩ H := by
      intro z hz
      rcases mem_union.mp hz with hA | hM
      · exact mem_inter.mpr ⟨hfRow hA,(mem_inter.mp hA).2⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hM).1,(mem_filter.mp (mem_inter.mp hM).2).1⟩
    have hUnion := card_union_of_disjoint hyOldDisjoint
    have hCard := card_le_card hSub
    have hUcard : (f.J ∩ H).card = 7 := by simpa [Endpoint.width] using hfWidth
    rw [hUnion,hyRowCard,show (f.J ∩ f.marks).card = j from rfl,hUcard] at hCard
    exact by dsimp [j] at hCard; omega
  have hXBudget := e.marked_budget ctx hH hAlpha hP hxH hxNotE
  have hYBudget := f.marked_budget ctx hH hAlpha hP hyH (by
    intro hyJ
    have hpos : 0 < (bareRow G y ∩ H).card := by rw [hyRowCard]; omega
    obtain ⟨z,hz⟩ := card_pos.mp hpos
    have hzJ := hfRow hz
    have hzy : Bare G y z := (mem_filter.mp (mem_inter.mp hz).1).2
    exact f.independent hyJ hzJ (by intro hEq; subst z; exact G.irrefl hzy.1) hzy.1)
  have hXret : 5 ≤ e.retainedLow x := by
    have hRet := e.retains_contacts (bareRow G x \ H) sdiff_subset
    have hAcard : (bareRow G x \ H).card = 7 := by
      have hPart := card_sdiff_add_card_inter (bareRow G x) H
      rw [hxRowCard] at hPart
      have hRow := (bare_row_card (G := G) x).trans hx10
      rw [hRow] at hPart
      omega
    have hSub : ((bareRow G x \ H) ∩ e.J) ⊆ (e.J \ H).filter (Bare G x) := by
      intro z hz
      have hzA := (mem_inter.mp hz).1
      have hzJ := (mem_inter.mp hz).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzJ,(mem_sdiff.mp hzA).2⟩,
        (mem_filter.mp (mem_sdiff.mp hzA).1).2⟩
    have hCount := card_le_card hSub
    change (bareRow G x \ H).card ≤ ((bareRow G x \ H ∩ e.J).card + e.steps) at hRet
    have hCount' : ((bareRow G x \ H) ∩ e.J).card ≤ e.retainedLow x := by
      change ((bareRow G x \ H) ∩ e.J).card ≤ ((e.J \ H).filter (Bare G x)).card at hCount
      exact hCount
    rw [hAcard,heSteps] at hRet
    omega
  have hYret : 5 ≤ f.retainedLow y := by
    have hRet := f.retains_contacts (bareRow G y \ H) sdiff_subset
    have hAcard : (bareRow G y \ H).card = 7 := by
      have hPart := card_sdiff_add_card_inter (bareRow G y) H
      rw [hyRowCard] at hPart
      have hRow := (bare_row_card (G := G) y).trans hy10
      rw [hRow] at hPart
      omega
    have hSub : ((bareRow G y \ H) ∩ f.J) ⊆ (f.J \ H).filter (Bare G y) := by
      intro z hz
      have hzA := (mem_inter.mp hz).1
      have hzJ := (mem_inter.mp hz).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzJ,(mem_sdiff.mp hzA).2⟩,
        (mem_filter.mp (mem_sdiff.mp hzA).1).2⟩
    have hCount := card_le_card hSub
    change (bareRow G y \ H).card ≤ ((bareRow G y \ H ∩ f.J).card + f.steps) at hRet
    have hCount' : ((bareRow G y \ H) ∩ f.J).card ≤ f.retainedLow y := by
      change ((bareRow G y \ H) ∩ f.J).card ≤ ((f.J \ H).filter (Bare G y)).card at hCount
      exact hCount
    rw [hAcard,hfSteps] at hRet
    omega
  have hXFloor : e.floor = 84 := by simp [Endpoint.floor,he12]
  have hYFloor : f.floor = 84 := by simp [Endpoint.floor,hf12]
  have hB : m + 3 + δ ≤ 2 * k := by
    rw [hXFloor,he12] at hXBudget
    simp [hx7] at hXBudget
    omega
  have hC : m + 3 + ε + f.lowExcess ≤ 2 * j := by
    have hmF : f.marks.card = m := rfl
    rw [hmF,hYFloor,hf12] at hYBudget
    simp [hy7] at hYBudget
    omega
  have hDsubset : D ⊆ lows H \ f.J := by
    intro z hz
    have hzD := mem_sdiff.mp hz
    have hzLow := (mem_filter.mp hzD.1).1
    have hzBare : Bare G x z := (mem_filter.mp hzD.1).2
    have hzNotF : z ∉ f.J := by
      intro hzF
      exact f.independent hxInF hzF (by intro heq; subst z; exact G.irrefl hzBare.1) hzBare.1
    exact mem_sdiff.mpr ⟨hzLow,hzNotF⟩
  have hSum : (∑ z ∈ D, (bareContacts G f.J z - 2)) ≤ f.lowExcess := by
    dsimp [Endpoint.lowExcess, D]
    exact sum_le_sum_of_subset_of_nonneg hDsubset (fun _ _ _ => Nat.zero_le _)
  have hCross := common_mark_capacity ctx hH hAlpha hP e.independent f.independent
    hxInF hxNotE heRow hNo
  have hCross' : k + j ≤ m + 2 + lam := by
    have hJmarks : (e.J ∩ U).card = k := by
      dsimp [k,U,Endpoint.markCount,Endpoint.marks]
    have hKmarks : (f.J ∩ U).card = j := by
      dsimp [j,U,Endpoint.markCount,Endpoint.marks]
    have hUmarks : U.card = m := by dsimp [m,U,Endpoint.marks]
    change (e.J ∩ U).card + (f.J ∩ U).card ≤
      U.card + D.card + (∑ z ∈ D, (bareContacts G f.J z - 2)) at hCross
    rw [hJmarks,hKmarks,hUmarks] at hCross
    have hSum' : (∑ z ∈ D, (bareContacts G f.J z - 2)) ≤ lam := by
      simpa [lam] using hSum
    omega
  exact inactive_pair_impossible hxKle hyKle hk4 hj4 hB hC hCross'

#print axioms inactive_ten_seven_terminal_pair_impossible
end Erdos151.Order67.SevenSpokes
