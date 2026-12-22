import Order67RootCoverageGroup398Structure

/-! Actual XII costs, with the physical spoke deficits instead of degree caps. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors spokeDeficit)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_grade degreeSixLabel_neighbors)

theorem actual_global_price {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G e (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) :
    globalPrice rows (highLabels e K) (fun i => 7 - spokes i) ≤ 4 := by
  classical
  let H := (univ : Finset Vertex).map e
  let S := highLabels e K
  let O := univ \ S
  let w := S.card
  let adj := neighbors outside rows
  let k := fun j => (S ∩ adj j).card
  let E := ∑ j ∈ O, (k j - 2)
  let σ := ∑ j ∈ O, (2 - k j)
  let δ := ∑ i ∈ S, (7 - spokes i)
  let g := ∑ i ∈ S, ((adj i).card + spokes i)
  have hBare (i j : Vertex) : j ∈ adj i ↔ Bare G (e i) (e j) := by
    simpa only [adj, degreeSixLabel_neighbors] using h.bare i j
  have hHigh : S.map e = K ∩ H := highLabels_map e K
  have hCompl : O.map e = H \ K := by
    change (univ \ S).map e = H \ K
    rw [Finset.map_sdiff, hHigh]
    ext z
    simp only [mem_sdiff, mem_inter]
    tauto
  have hLowCount : (K \ H).card + w = 12 := by
    rw [show w = (K ∩ H).card by rw [← hHigh, card_map], card_sdiff_add_card_inter, hSize]
  have hOmittedCount : O.card + w = 14 := by
    change (univ \ S).card + S.card = 14
    simpa using card_sdiff_add_card_inter (univ : Finset Vertex) S
  have hh (i : Vertex) : bareDegree G (e i) = (adj i).card + spokes i :=
    (h.labelGrade i).trans (degreeSixLabel_grade outside rows spokes i)
  have hHighSum : (∑ z ∈ K ∩ H, bareDegree G z) = g := by
    rw [← hHigh, sum_map]
    exact sum_congr rfl fun i _ => hh i
  have hLowSum : (∑ z ∈ K \ H, bareDegree G z) ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := K \ H) (fun z hz => h.lowDegree z (mem_sdiff.mp hz).2)
  have hExcess : E ≤ ∑ j ∈ univ \ K, (bareContacts G K j - 2) := by
    calc
      E = ∑ j ∈ H \ K, (bareContacts G (S.map e) j - 2) := by
        rw [← hCompl, sum_map]
        simp only [E, k, bareContacts_map_high_labels e adj hBare]
      _ ≤ ∑ j ∈ H \ K, (bareContacts G K j - 2) := by
        apply sum_le_sum
        intro j _
        have hPart := bareContacts_partition (G := G) (I := K) (H := H) j
        rw [hHigh]
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (sdiff_subset_sdiff_left K (subset_univ H)) (fun _ _ _ => Nat.zero_le _)
  have hRaw : 84 + E ≤ 5 * (12 - w) + g := by
    have hFloor := (h.floors K hInd hLocal).2.2.2 hSize
    have hSum := bareDegree_sum_eq_effective_add_excess hInd
    have hSplit := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
    rw [sdiff_inter_self_left, hHighSum] at hSplit
    omega
  have hIndependent (i : Vertex) (hi : i ∈ S) (j : Vertex) (hj : j ∈ S) : j ∉ adj i := by
    intro hed
    have hEdge := ((hBare i j).mp hed).1
    exact hInd ((mem_highLabels e K i).mp hi) ((mem_highLabels e K j).mp hj) hEdge.ne hEdge
  have hSymm (i j : Vertex) : j ∈ adj i ↔ i ∈ adj j := by
    have reverse {a b : Fin n} (h : Bare G a b) : Bare G b a :=
      ⟨h.1.symm, fun ⟨v, hvb, hva⟩ => h.2 ⟨v, hva, hvb⟩⟩
    exact (hBare i j).trans ((Iff.intro reverse reverse).trans (hBare j i).symm)
  have hCut : (∑ i ∈ S, (adj i).card) + σ = 2 * O.card + E := by
    rw [zero_mark_global_high_cut adj S hSymm hIndependent]
    change (∑ j ∈ O, k j) + (∑ j ∈ O, (2 - k j)) = 2 * O.card + ∑ j ∈ O, (k j - 2)
    rw [← sum_add_distrib, show 2 * O.card = ∑ _ ∈ O, (2 : Nat) by simp [Nat.mul_comm], ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by omega
  have hSpokes : (∑ i ∈ S, spokes i) + δ = 7 * w := by
    change (∑ i ∈ S, spokes i) + (∑ i ∈ S, (7 - spokes i)) = 7 * S.card
    rw [← sum_add_distrib, show 7 * S.card = ∑ _ ∈ S, (7 : Nat) by simp [Nat.mul_comm]]
    exact sum_congr rfl fun i _ => by have := bounds.zeroMark i; omega
  have hGradeSum : g = (∑ i ∈ S, (adj i).card) + ∑ i ∈ S, spokes i := sum_add_distrib
  change δ + σ ≤ 4
  omega

theorem actual_global_all_old {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    {selected : Bool → Finset Vertex} {rank : Fin 7}
    (h : DegreeSixAmbient G e (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hn : Witnesses outside rows selected rank) (hS : selected false = highLabels e K)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) :
    rootVertex ∉ selected false ∧ outsideSelected (selected false) ⊆ B ∧
      2 ≤ (outsideSelected (selected false)).card ∧ oldSelected (selected false) = univ := by
  let S := selected false
  let U := outsideSelected S
  let O := oldSelected S
  let d := fun i => 7 - spokes i
  have hShape := optimistic_geometry hn
  have hCost : globalPrice rows S d ≤ 4 := by
    change globalPrice rows (selected false) d ≤ 4
    rw [hS]
    exact actual_global_price h bounds hInd hLocal hSize
  have hD (i : Vertex) : spokeDeficit (neighbors outside rows i).card ≤ d i := by
    change 7 - zeroMarkDegreeFiveSpokeCap (neighbors outside rows i).card ≤ 7 - spokes i
    exact Nat.sub_le_sub_left (bounds.spokes_le_cap outside i) _
  have hI : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j := hn.independent false
  have hSingle (i : Old) {j : Outside} (hi : rows i = {j}) (hj : j ∈ regular) : 1 ≤ d (oldVertex i) := by
    have hCap := regular_singleton_cap h bounds hShape hi hj
    change 1 ≤ 7 - spokes (oldVertex i)
    omega
  obtain ⟨hRoot, hKind⟩ := global_mixed_or_B rows S d hn.degree hD hI hn.globalLower hCost
  have hB : U ⊆ B := by
    rcases hKind with hB | ⟨hZ, _, hDef, hWidth⟩
    · exact hB
    · have hFail (u : Outside) (hu : u ∈ weakA) (hPair : U = {0, u}) : False := by
        have hBase : ∀ j ∈ weakA, outsideBaseline {0, j} = 4 := by decide +kernel
        have hBaseU : outsideBaseline U = 4 := by rw [hPair]; exact hBase u hu
        obtain ⟨_, _, _, hShort⟩ := outside_tight rows S d hn.degree hD hRoot hCost hBaseU
        have hTable : ∀ j ∈ weakA, (1 : Outside) ∉ ({0, j} : Finset Outside) ∧
            outsideCross {0, j} 1 = 1 ∧ 2 - (outsideCross {0, j} 1 + outsideCap 1) = 0 := by
          decide +kernel
        obtain ⟨hN, hCross, hZero⟩ := hTable u hu
        have hN' : (1 : Outside) ∉ U := by rw [hPair]; exact hN
        have hShort1 := hShort 1 hN'
        change 2 - (outsideCross U 1 + attachments rows O 1) =
          2 - (outsideCross U 1 + outsideCap 1) at hShort1
        rw [hPair, hZero, hCross] at hShort1
        have ha : 0 < attachments rows O 1 := by omega
        obtain ⟨i, hi⟩ := card_pos.mp ha
        obtain ⟨hiO, hiRow⟩ := mem_filter.mp hi
        have hRow : rows i = {(1 : Outside)} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hiRow) (by rw [hWidth i, card_singleton])).symm
        have hPositive := hSingle i hRow (by decide)
        have hLe := single_le_sum (f := fun j => d (oldVertex j)) (fun _ _ => Nat.zero_le _) hiO
        change oldDef O d = 0 at hDef
        change d (oldVertex i) ≤ oldDef O d at hLe
        omega
      obtain ⟨_, hCases⟩ := global_root_and_outside rows S d hn.degree hD hI hn.globalLower hCost
      rcases hCases with hB | hSeven | hFive | hSix
      · exact hB
      · have hN : (0 : Outside) ∉ outsideSelected S := by rw [hSeven]; decide
        exact False.elim (hN hZ)
      · exact False.elim (hFail 5 (by decide) hFive)
      · exact False.elim (hFail 6 (by decide) hSix)
  obtain ⟨hTwo, hOld⟩ :=
    B_support_layout rows S d hn.degree hD hn.independentRows hI hRoot hB hn.globalLower hCost
  refine ⟨hRoot, hB, hTwo, hOld.resolve_right ?_⟩
  rintro ⟨hFour, h0, hCases⟩
  let Q := B \ U
  let D := oldDef O d
  let L := ∑ j ∈ Q, attachments rows O j
  change (U.card = 3 ∧ D ≤ 1 ∧ 3 + D ≤ L) ∨
    (U.card = 4 ∧ D = 0 ∧ 2 ≤ L) at hCases
  have hQ : Q ⊆ regular := fun j hj =>
    mem_erase.mpr ⟨fun h => (mem_sdiff.mp hj).2 (h.symm ▸ h0), (mem_sdiff.mp hj).1⟩
  have hBound : L ≤ 2 * D := by
    change (∑ j ∈ Q, attachments rows O j) ≤ 2 * ∑ i ∈ O, d (oldVertex i)
    rw [← attachment_cut, mul_sum]
    apply sum_le_sum
    intro i _
    have hCard : (rows i ∩ Q).card ≤ (rows i).card := card_le_card inter_subset_left
    by_cases hSome : (rows i ∩ Q).Nonempty
    · obtain ⟨j, hj⟩ := hSome
      by_cases hSmall : (rows i).card = 1
      · have hRow : rows i = {j} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr (mem_inter.mp hj).1) (by rw [hSmall, card_singleton])).symm
        have hPositive := hSingle i hRow (hQ (mem_inter.mp hj).2)
        omega
      · have hPos : 0 < (rows i).card := card_pos.mpr ⟨j, (mem_inter.mp hj).1⟩
        have hMax := hShape.oldWidth i
        have hOpt := hD (oldVertex i)
        rw [degree_old] at hOpt
        unfold spokeDeficit at hOpt
        split at hOpt <;> (try split at hOpt) <;> omega
    · rw [not_nonempty_iff_eq_empty.mp hSome, card_empty]
      exact Nat.zero_le _
  rcases hCases with h | h <;> omega

end Erdos151.Order67.RootCoverageGroup398
