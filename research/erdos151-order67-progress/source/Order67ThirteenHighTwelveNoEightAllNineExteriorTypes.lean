import Order67ThirteenHighTwelveNoEightAllNineHighColumns

/-! For eight or more A highs the exterior only has five- and six-spoke highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_no_eight_all_nine_exterior_types
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hA8 : 8 ≤ (H.filter (fun v => spokes G H v = 7)).card) :
    let A := H.filter (fun v => spokes G H v = 7)
    let T := H.filter (fun v => spokes G H v = 6)
    let R := H.filter (fun v => spokes G H v = 5)
    H \ A = T ∪ R ∧ Disjoint T R ∧ A.card + T.card + R.card = 13 ∧ Even T.card ∧
      (∑ v ∈ H, bareContacts G H v) = 2 * A.card + 3 * T.card + 4 * R.card := by
  intro A T R
  change 8 ≤ A.card at hA8
  have hAH : A ⊆ H := filter_subset _ _
  have hTH : T ⊆ H := filter_subset _ _
  have hRH : R ⊆ H := filter_subset _ _
  let D := H \ A
  have hD5 : D.card ≤ 5 := by
    change (H \ A).card ≤ 5
    rw [card_sdiff_of_subset hAH, hH]
    omega
  have hType (v : Fin 67) (hv : v ∈ D) : spokes G H v = 5 ∨ spokes G H v = 6 := by
    obtain ⟨hvH, hvA⟩ := mem_sdiff.mp hv
    have hv7 := hSp v hvH
    have hn7 : spokes G H v ≠ 7 := fun h => hvA (mem_filter.mpr ⟨hvH, h⟩)
    have hv5 : 5 ≤ spokes G H v := by
      by_contra! h
      have hCut := all_nine_bare_degree_cut hB hvH
      obtain ⟨a, ha, hva⟩ : ∃ a ∈ A, Bare G v a := by
        by_contra! hn
        have hs : H.filter (Bare G v) ⊆ D.erase v := by
          intro w hw
          obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
          exact mem_erase.mpr ⟨hvw.1.ne.symm, mem_sdiff.mpr ⟨hwH, fun h => hn w h hvw⟩⟩
        have hc := card_le_card hs
        rw [card_erase_of_mem hv] at hc
        change bareContacts G H v ≤ D.card - 1 at hc
        omega
      obtain ⟨haH, ha7⟩ := mem_filter.mp ha
      obtain ⟨S, _, _, _, _, hKeep, hDef, _⟩ :=
        rank_twelve_no_eight_all_nine_pure_probe ctx hH hAlpha hSp hB haH ha7
      have hvS := hKeep (mem_filter.mpr ⟨hvH, flipBare hva⟩)
      have hu := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hvS
      omega
    omega
  have hSplit : D = T ∪ R := by
    ext v
    constructor
    · intro hv
      have hvH := (mem_sdiff.mp hv).1
      exact (hType v hv).elim (fun h => mem_union_right _ (mem_filter.mpr ⟨hvH, h⟩))
        (fun h => mem_union_left _ (mem_filter.mpr ⟨hvH, h⟩))
    · intro hv
      rcases mem_union.mp hv with h | h
      · obtain ⟨hvH, hv6⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨hvH, fun he => by have h7 := (mem_filter.mp he).2; omega⟩
      · obtain ⟨hvH, hv5⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨hvH, fun he => by have h7 := (mem_filter.mp he).2; omega⟩
  have hTR : Disjoint T R := disjoint_left.mpr fun v h ht => by
    have h6 := (mem_filter.mp h).2
    have h5 := (mem_filter.mp ht).2
    omega
  have hCounts : A.card + T.card + R.card = 13 := by
    have he := card_sdiff_of_subset hAH
    change D.card = H.card - A.card at he
    rw [hSplit, card_union_of_disjoint hTR, hH] at he
    have hc := (card_le_card hAH).trans hH.le
    omega
  have hDeg (U : Finset (Fin 67)) (k : ℕ) (hUH : U ⊆ H) (hUk : ∀ v ∈ U, spokes G H v = k) :
      (∑ v ∈ U, bareContacts G H v) = U.card * (9 - k) := by
    rw [show (∑ v ∈ U, bareContacts G H v) = ∑ _v ∈ U, (9 - k) from sum_congr rfl (by
      intro v hv
      have he := all_nine_bare_degree_cut hB (hUH hv)
      rw [hUk v hv] at he
      omega), sum_const, smul_eq_mul]
  have hSum := sum_sdiff (f := bareContacts G H) hAH
  change (∑ v ∈ D, bareContacts G H v) + _ = _ at hSum
  rw [hSplit, sum_union hTR, hDeg A 7 hAH (fun _ h => (mem_filter.mp h).2),
    hDeg T 6 hTH (fun _ h => (mem_filter.mp h).2), hDeg R 5 hRH (fun _ h => (mem_filter.mp h).2)] at hSum
  obtain ⟨n, hn⟩ := even_sum_bareContacts_self (G := G) H
  exact ⟨hSplit, hTR, hCounts, ⟨T.card / 2, by omega⟩, by omega⟩

#print axioms rank_twelve_no_eight_all_nine_exterior_types
end Erdos151.Order67
