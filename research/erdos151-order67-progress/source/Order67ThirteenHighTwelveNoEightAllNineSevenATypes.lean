import Order67ThirteenHighTwelveNoEightAllNineExteriorTypes

/-! At seven seven-spoke highs, the only extra type is a single four-spoke hub. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_no_eight_all_nine_seven_a_exterior_types
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hA7 : (H.filter (fun v => spokes G H v = 7)).card = 7) :
    let A := H.filter (fun v => spokes G H v = 7)
    let D := H \ A
    let T := H.filter (fun v => spokes G H v = 6)
    let R := H.filter (fun v => spokes G H v = 5)
    let W := H.filter (fun v => spokes G H v = 4)
    D = T ∪ R ∪ W ∧ Disjoint T R ∧ Disjoint (T ∪ R) W ∧
      T.card + R.card + W.card = 6 ∧ Even (T.card + W.card) ∧ W.card ≤ 1 ∧
      (∀ w ∈ W, H.filter (Bare G w) = D.erase w) := by
  intro A D T R W
  change A.card = 7 at hA7
  have hAH : A ⊆ H := filter_subset _ _
  have hD6 : D.card = 6 := by change (H \ A).card = 6; rw [card_sdiff_of_subset hAH, hH, hA7]
  have hSpokeRay (v : Fin 67) (hv : v ∈ H) (a : Fin 67) (ha : a ∈ A) (hva : Bare G v a) : 5 ≤ spokes G H v := by
    obtain ⟨haH, ha7⟩ := mem_filter.mp ha
    obtain ⟨S, _, _, _, _, hKeep, hDef, _⟩ :=
      rank_twelve_no_eight_all_nine_pure_probe ctx hH hAlpha hSp hB haH ha7
    have hvS := hKeep (mem_filter.mpr ⟨hv, flipBare hva⟩)
    have h := single_le_sum (s := S) (f := fun w => 7 - spokes G H w) (fun _ _ => Nat.zero_le _) hvS
    omega
  have hNeighbors (v : Fin 67) (hv : v ∈ H) (h4 : spokes G H v ≤ 4) :
      H.filter (Bare G v) ⊆ D.erase v := by
    intro u hu
    obtain ⟨huH, hvu⟩ := mem_filter.mp hu
    refine mem_erase.mpr ⟨hvu.1.ne.symm, mem_sdiff.mpr ⟨huH, ?_⟩⟩
    intro huA
    have hh := hSpokeRay v hv u huA hvu
    omega
  have hBounds (v : Fin 67) (hv : v ∈ D) : 4 ≤ spokes G H v ∧ spokes G H v ≤ 6 := by
    obtain ⟨hvH, hvA⟩ := mem_sdiff.mp hv
    have h7 := hSp v hvH
    have hn7 : spokes G H v ≠ 7 := fun h => hvA (mem_filter.mpr ⟨hvH, h⟩)
    refine ⟨?_, by omega⟩
    by_contra! h
    have hc := card_le_card (hNeighbors v hvH (by omega))
    rw [card_erase_of_mem hv, hD6] at hc
    change bareContacts G H v ≤ 5 at hc
    have he := all_nine_bare_degree_cut hB hvH
    omega
  have hSplit : D = T ∪ R ∪ W := by
    ext v
    constructor
    · intro hv
      have hvH := (mem_sdiff.mp hv).1
      have hb := hBounds v hv
      rcases (show spokes G H v = 4 ∨ spokes G H v = 5 ∨ spokes G H v = 6 by omega) with h | h | h
      · exact mem_union_right _ (mem_filter.mpr ⟨hvH, h⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvH, h⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvH, h⟩))
    · intro h
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · obtain ⟨hvH, hv6⟩ := mem_filter.mp h
          exact mem_sdiff.mpr ⟨hvH, fun ha => by have h7 := (mem_filter.mp ha).2; omega⟩
        · obtain ⟨hvH, hv5⟩ := mem_filter.mp h
          exact mem_sdiff.mpr ⟨hvH, fun ha => by have h7 := (mem_filter.mp ha).2; omega⟩
      · obtain ⟨hvH, hv4⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨hvH, fun ha => by have h7 := (mem_filter.mp ha).2; omega⟩
  have hTR : Disjoint T R := disjoint_left.mpr fun v hv ht => by
    have h6 := (mem_filter.mp hv).2
    have h5 := (mem_filter.mp ht).2
    omega
  have hTRW : Disjoint (T ∪ R) W := disjoint_left.mpr fun v hv hw => by
    have h4 := (mem_filter.mp hw).2
    rcases mem_union.mp hv with h | h <;> have hs := (mem_filter.mp h).2 <;> omega
  have hCard : T.card + R.card + W.card = 6 := by rw [hSplit, card_union_of_disjoint hTRW, card_union_of_disjoint hTR] at hD6; exact hD6
  have hWRow (v : Fin 67) (hv : v ∈ W) : H.filter (Bare G v) = D.erase v := by
    obtain ⟨hvH, hv4⟩ := mem_filter.mp hv
    have hvD : v ∈ D := hSplit.symm ▸ mem_union_right _ hv
    apply eq_of_subset_of_card_le (hNeighbors v hvH hv4.le)
    rw [card_erase_of_mem hvD, hD6]
    change 5 ≤ bareContacts G H v
    have h := all_nine_bare_degree_cut hB hvH
    omega
  have hW1 : W.card ≤ 1 := by
    by_contra! h
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (show 1 < W.card from h)
    have hpD : p ∈ D := hSplit.symm ▸ mem_union_right _ hp
    have hqD : q ∈ D := hSplit.symm ▸ mem_union_right _ hq
    have hqE : q ∈ D.erase p := mem_erase.mpr ⟨hpq.symm, hqD⟩
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < ((D.erase p).erase q).card from by
      rw [card_erase_of_mem hqE, card_erase_of_mem hpD, hD6]
      decide)
    obtain ⟨htq, ht'⟩ := mem_erase.mp ht
    obtain ⟨htp, htD⟩ := mem_erase.mp ht'
    have hpqB := (mem_filter.mp ((hWRow p hp).symm ▸ hqE)).2
    have hpt := (mem_filter.mp ((hWRow p hp).symm ▸ ht')).2
    have hqt := (mem_filter.mp ((hWRow q hq).symm ▸ mem_erase.mpr ⟨htq, htD⟩)).2
    exact hpqB.2 ⟨t, hpt.1.symm, hqt.1.symm⟩
  have hDeg (U : Finset (Fin 67)) (k : ℕ) (hUH : U ⊆ H) (hUk : ∀ v ∈ U, spokes G H v = k) :
      (∑ v ∈ U, bareContacts G H v) = U.card * (9 - k) := by
    rw [show (∑ v ∈ U, bareContacts G H v) = ∑ _v ∈ U, (9 - k) from sum_congr rfl (by
      intro v hv
      have he := all_nine_bare_degree_cut hB (hUH hv)
      rw [hUk v hv] at he
      omega), sum_const, smul_eq_mul]
  have hSum := sum_sdiff (f := bareContacts G H) hAH
  change (∑ v ∈ D, bareContacts G H v) + _ = _ at hSum
  rw [hSplit, sum_union hTRW, sum_union hTR, hDeg A 7 hAH (fun _ h => (mem_filter.mp h).2),
    hDeg T 6 (filter_subset _ _) (fun _ h => (mem_filter.mp h).2),
    hDeg R 5 (filter_subset _ _) (fun _ h => (mem_filter.mp h).2),
    hDeg W 4 (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)] at hSum
  obtain ⟨n, hn⟩ := even_sum_bareContacts_self (G := G) H
  exact ⟨hSplit, hTR, hTRW, hCard, ⟨(T.card+W.card)/2, by omega⟩, hW1, hWRow⟩

#print axioms rank_twelve_no_eight_all_nine_seven_a_exterior_types
end Erdos151.Order67
