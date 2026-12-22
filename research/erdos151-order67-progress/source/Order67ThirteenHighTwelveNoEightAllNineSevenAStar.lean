import Order67ThirteenHighTwelveNoEightAllNineSevenATypes

/-! A four-spoke high at seven A has all five six-spoke highs in its bare row. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_no_eight_all_nine_seven_a_four_spoke_star
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hwH : w ∈ H) (hw4 : spokes G H w = 4)
    (hA7 : (H.filter (fun v => spokes G H v = 7)).card = 7) :
    let A := H.filter (fun v => spokes G H v = 7)
    let T := H.filter (fun v => spokes G H v = 6)
    T.card = 5 ∧ H.erase w = A ∪ T ∧ H.filter (Bare G w) = T ∧
      (∀ v ∈ H.erase w, bareContacts G (H.erase w) v = 2) := by
  intro A T
  let D := H \ A
  let R := H.filter (fun v => spokes G H v = 5)
  let W := H.filter (fun v => spokes G H v = 4)
  obtain ⟨hSplit, hTR, hTRW, hCard, ⟨k, hk⟩, hW1, hWRow⟩ :=
    rank_twelve_no_eight_all_nine_seven_a_exterior_types ctx hH hAlpha hSp hB hA7
  change D = T ∪ R ∪ W at hSplit
  change Disjoint (T ∪ R) W at hTRW
  change T.card + R.card + W.card = 6 at hCard
  change T.card + W.card = k + k at hk
  change W.card ≤ 1 at hW1
  have hwW : w ∈ W := mem_filter.mpr ⟨hwH, hw4⟩
  have hW : W = {w} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hwW) (by simpa using hW1)).symm
  have hWc : W.card = 1 := by rw [hW, card_singleton]
  have hwRow : H.filter (Bare G w) = D.erase w := hWRow w hwW
  have hDE : D.erase w = T ∪ R := by
    rw [hSplit, hW]
    have hn : w ∉ T ∪ R := fun h => disjoint_left.mp hTRW h hwW
    rw [union_comm (T ∪ R) {w}, ← insert_eq, erase_insert hn]
  have hTRInd {x y : Fin 67} (hx : x ∈ T ∪ R) (hy : y ∈ T ∪ R) : ¬ Bare G x y := fun h =>
    h.2 ⟨w, (mem_filter.mp (hwRow.symm ▸ hDE.symm ▸ hx)).2.1, (mem_filter.mp (hwRow.symm ▸ hDE.symm ▸ hy)).2.1⟩
  have hR0 : R.card = 0 := by
    by_contra h
    have hR2 : 1 < R.card := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hR2
    obtain ⟨hpH, hp5⟩ := mem_filter.mp hp
    obtain ⟨hqH, hq5⟩ := mem_filter.mp hq
    obtain ⟨a, ha, hpa⟩ : ∃ a ∈ A, Bare G p a := by
      by_contra! hn
      have hs : H.filter (Bare G p) ⊆ {w} := by
        intro v hv
        obtain ⟨hvH, hpv⟩ := mem_filter.mp hv
        have hvD : v ∈ D := mem_sdiff.mpr ⟨hvH, fun ha => hn v ha hpv⟩
        rw [hSplit, hW] at hvD
        exact (mem_union.mp hvD).resolve_left (fun hu => hTRInd (mem_union_right _ hp) hu hpv)
      have hc := card_le_card hs
      rw [card_singleton] at hc
      change bareContacts G H p ≤ 1 at hc
      have hd := all_nine_bare_degree_cut hB hpH
      omega
    obtain ⟨haH, ha7⟩ := mem_filter.mp ha
    obtain ⟨S, hSH, hI, hS6, _, hKeep, hDef, hCap⟩ :=
      rank_twelve_no_eight_all_nine_pure_probe ctx hH hAlpha hSp hB haH ha7
    have hpS := hKeep (mem_filter.mpr ⟨hpH, flipBare hpa⟩)
    have hδ2 : (∑ v ∈ S, (7 - spokes G H v)) = 2 := by
      have hd := single_le_sum (s := S) (f := fun v => 7 - spokes G H v) (fun _ _ => Nat.zero_le _) hpS
      omega
    have hqS : q ∉ S := by
      intro h
      have hd := pair_spoke_deficit_le_sum (G := G) (H := H) hpS h hpq
      omega
    have hqO : q ∈ H \ S := mem_sdiff.mpr ⟨hqH, hqS⟩
    have hCols := all_nine_six_high_saturated_columns hH hB hSp hSH hI hS6 hδ2 hCap
    have hs : (H \ S).filter (Bare G q) ⊆ {w} := by
      intro v hv
      obtain ⟨hvO, hqv⟩ := mem_filter.mp hv
      have hv7 := all_nine_saturated_omitted_edges_miss_a hB hSH hCols hqO hvO hqv
      have hvD : v ∈ D := mem_sdiff.mpr ⟨(mem_sdiff.mp hvO).1, fun h => hv7 (mem_filter.mp h).2⟩
      rw [hSplit, hW] at hvD
      exact (mem_union.mp hvD).resolve_left (fun hu => hTRInd (mem_union_right _ hq) hu hqv)
    have hc := card_le_card hs
    rw [card_singleton] at hc
    change bareContacts G (H \ S) q ≤ 1 at hc
    have hd := all_nine_bare_degree_cut hB hqH
    have hq2 := hCols q hqO
    have he := bareContacts_selected_add_omitted (G := G) hSH q
    omega
  have hT5 : T.card = 5 := by omega
  have hR : R = ∅ := card_eq_zero.mp hR0
  have hWExact : H.filter (Bare G w) = T := by rw [hwRow, hDE, hR, union_empty]
  have hAH : A ⊆ H := filter_subset _ _
  have hPPart : H.erase w = A ∪ T := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvw, hvH⟩ := mem_erase.mp hv
      by_cases ha : v ∈ A
      · exact mem_union_left _ ha
      · have hvD : v ∈ D := mem_sdiff.mpr ⟨hvH, ha⟩
        have h : v ∈ T ∪ R := hDE ▸ mem_erase.mpr ⟨hvw, hvD⟩
        rw [hR, union_empty] at h
        exact mem_union_right _ h
    · intro hv
      rcases mem_union.mp hv with hv | hv
      · obtain ⟨hvH, hv7⟩ := mem_filter.mp hv
        exact mem_erase.mpr ⟨fun e => by rw [e] at hv7; omega, hvH⟩
      · obtain ⟨hvH, hv6⟩ := mem_filter.mp hv
        exact mem_erase.mpr ⟨fun e => by rw [e] at hv6; omega, hvH⟩
  refine ⟨hT5, hPPart, hWExact, ?_⟩
  intro v hv
  have hvH := mem_of_mem_erase hv
  have hc := all_nine_bare_degree_cut hB hvH
  rcases mem_union.mp (hPPart ▸ hv) with hA | hT
  · have h7 := (mem_filter.mp hA).2
    have he : (H.erase w).filter (Bare G v) = H.filter (Bare G v) := by
      apply subset_antisymm (filter_subset_filter _ (erase_subset _ _))
      intro x hx
      obtain ⟨hxH, hvx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, hxH⟩, hvx⟩
      intro h
      have hvT := hWExact ▸ (mem_filter.mpr ⟨hvH, flipBare (h ▸ hvx)⟩ : v ∈ H.filter (Bare G w))
      have h6 := (mem_filter.mp hvT).2
      omega
    change ((H.erase w).filter (Bare G v)).card = 2
    rw [he]
    change bareContacts G H v = 2
    omega
  · have h6 := (mem_filter.mp hT).2
    have hwRowV : w ∈ H.filter (Bare G v) := mem_filter.mpr ⟨hwH, flipBare (mem_filter.mp (hWExact.symm ▸ hT)).2⟩
    have he : (H.erase w).filter (Bare G v) = (H.filter (Bare G v)).erase w := by
      ext x; simp only [mem_filter, mem_erase]; tauto
    change ((H.erase w).filter (Bare G v)).card = 2
    rw [he, card_erase_of_mem hwRowV]
    change bareContacts G H v - 1 = 2
    omega

#print axioms rank_twelve_no_eight_all_nine_seven_a_four_spoke_star
end Erdos151.Order67
