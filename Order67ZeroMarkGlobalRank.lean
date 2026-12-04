import Order67HighLabelProjection

/-! The global XII support screen for the zero-mark degree-five census. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- Optimistic spoke counts for high degrees zero through five in the
zero-mark branch with no six- or seven-spoke grade ten. -/
def zeroMarkDegreeFiveSpokeCap (h : Nat) : Nat :=
  if h < 3 then 7 else if h < 4 then 6 else 5

theorem zero_mark_degree_five_spokes_le_cap {h c : Nat}
    (hDegree : h ≤ 5) (hGrade : h + c ≤ 10) (hZeroMark : c ≤ 7)
    (hNoTD : h + c = 10 → c ≤ 5) : c ≤ zeroMarkDegreeFiveSpokeCap h := by
  by_cases hTen : h + c = 10
  · have hc := hNoTD hTen
    unfold zeroMarkDegreeFiveSpokeCap
    split <;> (try split) <;> omega
  · unfold zeroMarkDegreeFiveSpokeCap
    split <;> (try split) <;> omega

/-- Pointwise grade bound behind the global width-six screen. -/
theorem zero_mark_degree_five_cap_grade (h : Nat) (hh : h ≤ 5) :
    2 * (h + zeroMarkDegreeFiveSpokeCap h) ≤ 18 + (7 - zeroMarkDegreeFiveSpokeCap h) := by
  unfold zeroMarkDegreeFiveSpokeCap
  split <;> (try split) <;> omega

/-- The conditions tested by the global root-coverage CNF witness. -/
structure ZeroMarkGlobalSupport (neighbors : Fin 14 → Finset (Fin 14))
    (S : Finset (Fin 14)) : Prop where
  independent : ∀ i ∈ S, ∀ j ∈ S, j ∉ neighbors i
  widthLower : 6 ≤ S.card
  widthUpper : S.card ≤ 12
  budget : (∑ i ∈ S, (7 - zeroMarkDegreeFiveSpokeCap (neighbors i).card)) +
    (∑ j ∈ univ \ S, (2 - (S ∩ neighbors j).card)) ≤ 4

/-- Independent high rows count every high edge from the selected side
to the omitted side once. -/
private theorem zero_mark_global_high_cut (neighbors : Fin 14 → Finset (Fin 14))
    (S : Finset (Fin 14)) (hSymm : ∀ i j, j ∈ neighbors i ↔ i ∈ neighbors j)
    (hIndependent : ∀ i ∈ S, ∀ j ∈ S, j ∉ neighbors i) :
    (∑ i ∈ S, (neighbors i).card) = ∑ j ∈ univ \ S, (S ∩ neighbors j).card := by
  classical
  let R := fun i j : Fin 14 => j ∈ neighbors i
  calc
    _ = ∑ i ∈ S, ((univ \ S).bipartiteAbove R i).card := by
      apply sum_congr rfl
      intro i hi
      congr 1
      ext j
      simp only [R, mem_bipartiteAbove, mem_sdiff, mem_univ, true_and]
      exact ⟨fun hj => ⟨fun hjS => hIndependent i hi j hjS hj, hj⟩, And.right⟩
    _ = ∑ j ∈ univ \ S, (S.bipartiteBelow R j).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ = _ := by
      apply sum_congr rfl
      intro j _
      congr 1
      ext i
      simp only [R, mem_bipartiteBelow, mem_inter, hSymm i j]

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- The actual global XII endpoint yields the optimistic labeled support
used by the census. In the raw inequality, `E` is the sum of excess at
omitted highs from the selected highs alone. In the marked budget this
same excess cancels from the two sides of the high-cut identity. -/
theorem zero_mark_global_rank
    (e : Fin 14 ↪ Fin n) (neighbors : Fin 14 → Finset (Fin 14)) {K : Finset (Fin n)}
    (hBare : ∀ i j, j ∈ neighbors i ↔ Bare G (e i) (e j))
    (hInd : G.IsIndepSet K) (hSize : K.card = 12)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hDegree : ∀ i, (neighbors i).card ≤ 5)
    (hGrade : ∀ i, bareDegree G (e i) ≤ 10)
    (hZeroMark : ∀ i, bareContacts G (univ \ univ.map e) (e i) ≤ 7)
    (hNoTD : ∀ i, bareDegree G (e i) = 10 → bareContacts G (univ \ univ.map e) (e i) ≤ 5)
    (hFloor : 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) :
    let S := highLabels e K
    let cap := fun i => zeroMarkDegreeFiveSpokeCap (neighbors i).card
    ZeroMarkGlobalSupport neighbors S ∧
      84 + (∑ j ∈ univ \ S, ((S ∩ neighbors j).card - 2)) ≤
        5 * (12 - S.card) + ∑ i ∈ S, ((neighbors i).card + cap i) := by
  classical
  let H := (univ : Finset (Fin 14)).map e
  let S := highLabels e K
  let O := univ \ S
  let w := S.card
  let cap := fun i => zeroMarkDegreeFiveSpokeCap (neighbors i).card
  let δ := ∑ i ∈ S, (7 - cap i)
  let σ := ∑ j ∈ O, (2 - (S ∩ neighbors j).card)
  let E := ∑ j ∈ O, ((S ∩ neighbors j).card - 2)
  let g := ∑ i ∈ S, ((neighbors i).card + cap i)
  change ZeroMarkGlobalSupport neighbors S ∧ 84 + E ≤ 5 * (12 - w) + g
  have hSelected : S.map e = K ∩ H := highLabels_map e K
  have hOmitted : O.map e = H \ K := by
    change (univ \ S).map e = H \ K
    rw [Finset.map_sdiff, hSelected]
    ext z
    simp only [mem_sdiff, mem_inter]
    tauto
  have hCount : (K \ H).card + w = 12 := by
    rw [show w = (K ∩ H).card by rw [← hSelected, card_map], card_sdiff_add_card_inter, hSize]
  have hOffCount : O.card + w = 14 := by
    change (univ \ S).card + S.card = 14
    simpa using card_sdiff_add_card_inter (univ : Finset (Fin 14)) S
  have hIndependent : ∀ i ∈ S, ∀ j ∈ S, j ∉ neighbors i := by
    intro i hi j hj hEdge
    have hBareEdge := ((hBare i j).mp hEdge).1
    exact hInd ((mem_highLabels e K i).mp hi) ((mem_highLabels e K j).mp hj)
      hBareEdge.ne hBareEdge
  have hSymm (i j : Fin 14) : j ∈ neighbors i ↔ i ∈ neighbors j := by
    have reverse {a b : Fin n} (h : Bare G a b) : Bare G b a :=
      ⟨h.1.symm, fun ⟨v, hvb, hva⟩ => h.2 ⟨v, hva, hvb⟩⟩
    exact (hBare i j).trans ((Iff.intro reverse reverse).trans (hBare j i).symm)
  have hCapGrade (i : Fin 14) : bareDegree G (e i) ≤ (neighbors i).card + cap i := by
    have hSplit := bareContacts_partition (G := G) (I := univ) (H := H) (e i)
    rw [univ_inter] at hSplit
    change bareContacts G (univ \ H) (e i) + bareContacts G H (e i) = bareDegree G (e i)
      at hSplit
    have hHigh : bareContacts G H (e i) = (neighbors i).card := by
      simpa only [H, univ_inter] using bareContacts_map_high_labels e neighbors hBare univ i
    rw [hHigh] at hSplit
    have hSpokeGrade : (neighbors i).card + bareContacts G (univ \ H) (e i) =
        bareDegree G (e i) := by omega
    have hSpokeCap := zero_mark_degree_five_spokes_le_cap (hDegree i)
      (hSpokeGrade.le.trans (hGrade i)) (hZeroMark i) (fun h => hNoTD i (hSpokeGrade.symm.trans h))
    change bareContacts G (univ \ H) (e i) ≤ cap i at hSpokeCap
    omega
  have hExcess : E ≤ ∑ j ∈ univ \ K, (bareContacts G K j - 2) := by
    calc
      E = ∑ j ∈ H \ K, (bareContacts G (S.map e) j - 2) := by
        rw [← hOmitted, sum_map]
        simp only [E, bareContacts_map_high_labels e neighbors hBare]
      _ ≤ ∑ j ∈ H \ K, (bareContacts G K j - 2) := by
        apply sum_le_sum
        intro j _
        have hPart := bareContacts_partition (G := G) (I := K) (H := H) j
        rw [hSelected]
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (sdiff_subset_sdiff_left K (subset_univ H)) (fun _ _ _ => Nat.zero_le _)
  have hRaw : 84 + E ≤ 5 * (12 - w) + g := by
    have hSum := bareDegree_sum_eq_effective_add_excess hInd
    have hSplit := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
    rw [sdiff_inter_self_left, ← hSelected, sum_map] at hSplit
    have hLowSum : (∑ j ∈ K \ H, bareDegree G j) ≤ 5 * (K \ H).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := K \ H) (fun j hj => hLow j (mem_sdiff.mp hj).2)
    have hHighSum : (∑ i ∈ S, bareDegree G (e i)) ≤ g :=
      sum_le_sum fun i _ => hCapGrade i
    omega
  have hCross : (∑ i ∈ S, (neighbors i).card) + σ = 2 * O.card + E := by
    rw [zero_mark_global_high_cut neighbors S hSymm hIndependent]
    change (∑ j ∈ O, (S ∩ neighbors j).card) + (∑ j ∈ O, (2 - (S ∩ neighbors j).card)) =
      2 * O.card + ∑ j ∈ O, ((S ∩ neighbors j).card - 2)
    rw [← sum_add_distrib]
    rw [show 2 * O.card = ∑ _ ∈ O, (2 : Nat) by simp [Nat.mul_comm], ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by omega
  have hDeficit : (∑ i ∈ S, cap i) + δ = 7 * w := by
    change (∑ i ∈ S, cap i) + (∑ i ∈ S, (7 - cap i)) = 7 * S.card
    have hCap (i : Fin 14) : cap i ≤ 7 := by
      change zeroMarkDegreeFiveSpokeCap (neighbors i).card ≤ 7
      unfold zeroMarkDegreeFiveSpokeCap
      split <;> (try split) <;> decide
    rw [← sum_add_distrib, show 7 * S.card = ∑ _ ∈ S, (7 : Nat) by simp [Nat.mul_comm]]
    exact sum_congr rfl fun i _ => by have := hCap i; omega
  have hGradeSum : g = (∑ i ∈ S, (neighbors i).card) + ∑ i ∈ S, cap i :=
    sum_add_distrib
  have hBudget : δ + σ ≤ 4 := by omega
  have hWidthGrade : 2 * g ≤ 18 * w + δ := by
    change 2 * (∑ i ∈ S, ((neighbors i).card + cap i)) ≤ 18 * S.card + ∑ i ∈ S, (7 - cap i)
    rw [mul_sum, show 18 * S.card = ∑ _ ∈ S, (18 : Nat) by simp [Nat.mul_comm],
      ← sum_add_distrib]
    exact sum_le_sum fun i _ => zero_mark_degree_five_cap_grade _ (hDegree i)
  exact ⟨⟨hIndependent, by omega, by omega, hBudget⟩, hRaw⟩

/-- Apply the screen at the XII endpoint of an ordinary two-step
enlargement from a ten-set. The endpoint's floor and independence are
explicit, and the enlargement chain supplies its size. -/
theorem zero_mark_global_rank_of_two_step
    (e : Fin 14 ↪ Fin n) (neighbors : Fin 14 → Finset (Fin 14)) {I K : Finset (Fin n)}
    (hBare : ∀ i j, j ∈ neighbors i ↔ Bare G (e i) (e j))
    (hI : I.card = 10) (hInd : G.IsIndepSet K) (hChain : OrdinaryEnlargementChain G I K 2)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hDegree : ∀ i, (neighbors i).card ≤ 5)
    (hGrade : ∀ i, bareDegree G (e i) ≤ 10)
    (hZeroMark : ∀ i, bareContacts G (univ \ univ.map e) (e i) ≤ 7)
    (hNoTD : ∀ i, bareDegree G (e i) = 10 → bareContacts G (univ \ univ.map e) (e i) ≤ 5)
    (hFloor : 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) :
    ZeroMarkGlobalSupport neighbors (highLabels e K) := by
  have hSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  rw [hI] at hSize
  exact (zero_mark_global_rank e neighbors hBare hInd hSize hLow hDegree hGrade hZeroMark hNoTD hFloor).1

end Erdos151.Order67
