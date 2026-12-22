import Order67ThirteenHighTwelveLocalEndpointSaturation
import Order67ThirteenHighTwelveAfterIsolationGradeSums

/-! The (10,6) root selects every mark and forces equality at every selected high. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint exists_endpoint)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent omitted_of_positive_low_contacts)
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem ten_six_endpoint
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hPos : 1 ≤ (H.filter fun u => spokes G H u = 8).card)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTight : ∀ u ∈ H, spokes G H u ≠ 8 → bareDegree G u = 9 + (7 - spokes G H u) →
      spokes G H u = 6 ∨ spokes G H u = 7)
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6) :
    ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.marks ⊆ e.J ∧
      bareRow G x ∩ H ⊆ e.J ∧ e.lowExcess = 0 ∧ e.retainedLow x + e.J.card = 16 ∧
      (∀ y ∈ (H \ e.J).erase x, bareContacts G (e.J ∩ H) y = 2) ∧
      (∀ l ∈ e.J \ H, ∀ y ∈ H, Bare G l y → y = x) ∧
      (∀ u ∈ (e.J ∩ H) \ e.marks,
        (bareDegree G u = 10 ∧ spokes G H u = 6) ∨ (bareDegree G u = 9 ∧ spokes G H u = 7)) ∧
      (e.deficit = ((e.J ∩ H).filter fun u => spokes G H u = 6).card) ∧
      ((e.J.card = 11 ∧ e.width = 6 ∧ e.raw = 81 ∧ e.deficit = 2 + e.marks.card ∧ e.marks.card ≤ 2) ∨
      (e.J.card = 12 ∧ e.width = 8 ∧ e.raw = 90 ∧ e.deficit + 2 = e.marks.card ∧ e.marks.card ≤ 4)) := by
  obtain ⟨e⟩ := exists_endpoint (H := H) (bare_row_independent (G := G) x)
  obtain ⟨hSize,hWidth,hRet,hCross⟩ := e.bare_row_bounds
  have hnMax := e.independent.card_le_indepNum.trans_eq hAlpha
  have hFloor := e.floor_cases (by omega) hAlpha
  have hxJ := omitted_of_positive_low_contacts e.independent
    (show 0 < bareContacts G (e.J \ H) x by change 0 < e.retainedLow x; omega)
  have hCap (u : Fin 67) (hu : u ∈ H) :
      bareDegree G u + (if spokes G H u = 8 then 1 else 0) ≤ 9 + (7 - spokes G H u) := by
    by_cases hc : spokes G H u = 8
    · obtain ⟨hRow,hEq⟩ := bare_row_cut (G := G) (H := H) u
      rw [hEq,hIso u hu hc,hc] at hRow
      simp [hc]
      omega
    · simpa [hc] using hGrade u hu
  obtain ⟨hUp,hEqual⟩ := e.discounted_raw ctx hCap
  have hRaw := e.raw_root_floor ctx hxH hxJ
  have hBud := e.isolated_budget ctx hH hIso hxH hxJ
  rw [hx6,if_neg (by decide : (6 : ℕ) ≠ 8)] at hBud
  have hMarkOut : bareRow G x ∩ e.marks = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨huA,huMark⟩ := mem_inter.mp hu
    obtain ⟨huH,hu8⟩ := mem_filter.mp huMark
    have hCount : 0 < bareContacts G H u := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨hxH,RankTwelveCrossing.flipBare (mem_filter.mp huA).2⟩⟩
    rw [hIso u huH hu8] at hCount
    exact (Nat.lt_irrefl 0) hCount
  have hGrowth := enlargement_chain_high_count (H := e.marks) e.chain.toEnlargementChain
  rw [hMarkOut,empty_sdiff,card_empty,add_zero,zero_add] at hGrowth
  change e.markCount ≤ 2 * e.steps at hGrowth
  have hmk : e.markCount ≤ e.marks.card := card_le_card inter_subset_right
  have hmPos : 1 ≤ e.marks.card := hPos
  have hEqualityImpact (he : e.raw + e.markCount = 5 * e.J.card + 4 * e.width + e.deficit) :
      e.deficit = ((e.J ∩ H).filter fun u => spokes G H u = 6).card ∧
      e.deficit + e.markCount ≤ e.width := by
    have hAll := (hEqual he).2
    have hEach (u : Fin 67) (hu : u ∈ e.J ∩ H) :
        7 - spokes G H u = if spokes G H u = 6 then 1 else 0 := by
      have hEq := hAll u hu
      by_cases hu8 : spokes G H u = 8
      · simp [hu8]
      · rw [if_neg hu8,add_zero] at hEq
        rcases hTight u (mem_inter.mp hu).2 hu8 hEq with h | h <;> simp [h]
    have hSplit : e.deficit = ((e.J ∩ H).filter fun u => spokes G H u = 6).card := by
      unfold Endpoint.deficit
      rw [sum_congr rfl hEach,← sum_filter,sum_const,smul_eq_mul,mul_one]
    have hs : ((e.J ∩ H).filter fun u => spokes G H u = 6) ∪ (e.J ∩ e.marks) ⊆ e.J ∩ H :=
      union_subset (filter_subset _ _) (inter_subset_inter_left (filter_subset _ _))
    have hd : Disjoint ((e.J ∩ H).filter fun u => spokes G H u = 6) (e.J ∩ e.marks) :=
      Finset.disjoint_left.mpr (fun u hu hv => by
        have h6 := (mem_filter.mp hu).2
        have h8 := (mem_filter.mp (mem_inter.mp hv).2).2
        omega)
    have hD := card_le_card hs
    rw [card_union_of_disjoint hd,← hSplit] at hD
    exact ⟨hSplit,hD⟩
  have hImpact (he : e.raw + e.markCount = 5 * e.J.card + 4 * e.width + e.deficit) :
      e.deficit + e.markCount ≤ e.width := (hEqualityImpact he).2
  have hLowCap : e.retainedLow x ≤ (e.J \ H).card := card_filter_le _ _
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hShape : e.markCount = e.marks.card ∧ e.lowExcess = 0 ∧
      e.raw + e.markCount = 5 * e.J.card + 4 * e.width + e.deficit ∧
      ((e.J.card = 11 ∧ e.width = 6 ∧ e.raw = 81 ∧ e.deficit = 2 + e.marks.card ∧ e.marks.card ≤ 2) ∨
      (e.J.card = 12 ∧ e.width = 8 ∧ e.raw = 90 ∧ e.deficit + 2 = e.marks.card ∧ e.marks.card ≤ 4)) := by
    rcases hFloor with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩
    · omega
    · have he : e.raw + e.markCount = 5 * e.J.card + 4 * e.width + e.deficit := by omega
      have hz := hImpact he
      omega
    · have he : e.raw + e.markCount = 5 * e.J.card + 4 * e.width + e.deficit := by omega
      have hz := hImpact he
      omega
    · have he : e.raw + e.markCount = 5 * e.J.card + 4 * e.width + e.deficit := by omega
      omega
  obtain ⟨hAll,hEx,hEq,hCases⟩ := hShape
  have hMarks : e.marks ⊆ e.J := by
    have hCard := card_sdiff_add_card_inter e.marks e.J
    rw [inter_comm] at hCard
    change (e.marks \ e.J).card + e.markCount = e.marks.card at hCard
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have hKeep : bareRow G x ∩ H ⊆ e.J := by
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    rcases hCases with h | h <;> omega
  have hExactR : e.retainedLow x + e.J.card = 16 := by rcases hCases with h | h <;> omega
  have hSat : e.floor + e.retainedLow x + e.deficit = 5 * e.J.card + 26 + e.markCount := by
    rcases hCases with h | h
    · have hf : e.floor = 74 := by simp [Endpoint.floor,h.1]
      omega
    · have hf : e.floor = 84 := by simp [Endpoint.floor,h.1]
      omega
  have hRawSat : e.raw ≤ e.floor + (e.totalContacts x - 2) := by
    rcases hCases with h | h
    · have hf : e.floor = 74 := by simp [Endpoint.floor,h.1]
      omega
    · have hf : e.floor = 84 := by simp [Endpoint.floor,h.1]
      omega
  obtain ⟨hCols,hPriv⟩ := e.rooted_saturation ctx hH hxH hxJ hSat hRawSat
  refine ⟨e,hxJ,hMarks,hKeep,hEx,hExactR,hCols,hPriv,?_,(hEqualityImpact hEq).1,hCases⟩
  intro u hu
  obtain ⟨huS,huM⟩ := mem_sdiff.mp hu
  have huH := (mem_inter.mp huS).2
  have hu8 : spokes G H u ≠ 8 := fun h => huM (mem_filter.mpr ⟨huH,h⟩)
  have hType := (hEqual hEq).2 u huS
  rw [if_neg hu8,add_zero] at hType
  rcases hTight u huH hu8 hType with hu6 | hu7
  · exact Or.inl ⟨by omega,hu6⟩
  · exact Or.inr ⟨by omega,hu7⟩

#print axioms ten_six_endpoint
end Erdos151.Order67.AfterIsolation
