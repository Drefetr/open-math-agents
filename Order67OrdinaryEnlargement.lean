import Order67Reduction

/-!
# Enlarging an ordinary independent set

The retained-neighborhood arguments enlarge an independent set either by adding a
missed vertex or by replacing one anchor with a nonadjacent pair of its private vertices.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def OrdinaryPrivateAt (G : SimpleGraph V) (I : Finset V) (a x : V) : Prop :=
  x ∉ I ∧ G.Adj x a ∧ ∀ y ∈ I, y ≠ a → ¬ G.Adj x y

def OrdinaryLocal (G : SimpleGraph V) (I : Finset V) : Prop :=
  (∀ x ∉ I, ∃ a ∈ I, G.Adj x a) ∧
    ∀ a ∈ I, ∀ x y, OrdinaryPrivateAt G I a x → OrdinaryPrivateAt G I a y →
      x ≠ y → G.Adj x y

private theorem indep_insert_of_misses {I : Finset V} {x : V}
    (hI : G.IsIndepSet I) (hMiss : ∀ a ∈ I, ¬ G.Adj x a) :
    G.IsIndepSet (↑(insert x I) : Set V) := by
  intro u hu v hv hne hAdj
  change u ∈ insert x I at hu
  change v ∈ insert x I at hv
  rcases mem_insert.mp hu with rfl | huI
  · rcases mem_insert.mp hv with rfl | hvI
    · exact hne rfl
    · exact hMiss v hvI hAdj
  · rcases mem_insert.mp hv with rfl | hvI
    · exact hMiss u huI hAdj.symm
    · exact hI huI hvI hne hAdj

/-- An ordinary enlargement remembers the edges from a removed anchor to its replacements. -/
structure OrdinaryEnlargementStep (G : SimpleGraph V) (I J : Finset V) : Prop where
  size : J.card = I.card + 1
  lost : (I \ J).card ≤ 1
  replacement_adj : ∀ a ∈ I \ J, ∀ x ∈ J \ I, G.Adj x a

/-- A failure of locality gives an independent append or a private-pair swap. -/
theorem exists_ordinary_enlargement_step {I : Finset V} (hI : G.IsIndepSet I)
    (hNonlocal : ¬ OrdinaryLocal G I) :
    ∃ J : Finset V, G.IsIndepSet J ∧ OrdinaryEnlargementStep G I J := by
  classical
  by_cases hDom : ∀ x ∉ I, ∃ a ∈ I, G.Adj x a
  · have hPair : ∃ a ∈ I, ∃ x y, OrdinaryPrivateAt G I a x ∧
          OrdinaryPrivateAt G I a y ∧ x ≠ y ∧ ¬ G.Adj x y := by
      by_contra! hNoPair
      exact hNonlocal ⟨hDom, hNoPair⟩
    obtain ⟨a, ha, x, y, hx, hy, hxy, hNotAdj⟩ := hPair
    let J := insert x (insert y (I.erase a))
    have hErase : G.IsIndepSet (↑(I.erase a) : Set V) :=
      fun _ hu _ hv => hI (mem_of_mem_erase hu) (mem_of_mem_erase hv)
    have hY : G.IsIndepSet (↑(insert y (I.erase a)) : Set V) :=
      indep_insert_of_misses hErase (fun v hv => hy.2.2 v (mem_of_mem_erase hv) (ne_of_mem_erase hv))
    have hJ : G.IsIndepSet J := indep_insert_of_misses hY (by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hNotAdj
      · exact hx.2.2 v (mem_of_mem_erase hv) (ne_of_mem_erase hv))
    have hMissX : x ∉ insert y (I.erase a) := by
      simp [hxy, hx.1]
    have hMissY : y ∉ I.erase a := fun hyI => hy.1 (mem_of_mem_erase hyI)
    have hLost : I \ J ⊆ {a} := by
      intro v hv
      rw [mem_singleton]
      by_contra hvne
      obtain ⟨hvI, hvJ⟩ := mem_sdiff.mp hv
      exact hvJ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hvne, hvI⟩)))
    refine ⟨J, hJ, ⟨?_, by simpa using card_le_card hLost, ?_⟩⟩
    · dsimp [J]
      rw [card_insert_of_notMem hMissX, card_insert_of_notMem hMissY, card_erase_of_mem ha]
      have hPos := card_pos.mpr ⟨a, ha⟩
      omega
    · intro v hv w hw
      have hvEq := mem_singleton.mp (hLost hv)
      subst v
      obtain ⟨hwJ, hwI⟩ := mem_sdiff.mp hw
      rcases mem_insert.mp hwJ with rfl | hwJ
      · exact hx.2.1
      rcases mem_insert.mp hwJ with rfl | hwJ
      · exact hy.2.1
      · exact (hwI (mem_of_mem_erase hwJ)).elim
  · push Not at hDom
    obtain ⟨x, hxI, hxMiss⟩ := hDom
    have hLost : I \ insert x I = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert x I)
    refine ⟨insert x I, indep_insert_of_misses hI hxMiss,
      ⟨card_insert_of_notMem hxI, by simp [hLost], ?_⟩⟩
    simp [hLost]

/-- A failure of locality gives an independent set of order one greater after at most one removal. -/
theorem exists_ordinary_enlargement {I : Finset V} (hI : G.IsIndepSet I)
    (hNonlocal : ¬ OrdinaryLocal G I) :
    ∃ J : Finset V, G.IsIndepSet J ∧ J.card = I.card + 1 ∧ (I \ J).card ≤ 1 := by
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNonlocal
  exact ⟨J, hJ, hStep.size, hStep.lost⟩

/-- A chain records only the cardinality and removal bounds of each ordinary enlargement. -/
inductive EnlargementChain : Finset V → Finset V → ℕ → Prop
  | refl (I : Finset V) : EnlargementChain I I 0
  | step {I J K : Finset V} {m : ℕ} (size : J.card = I.card + 1)
      (lost : (I \ J).card ≤ 1) (rest : EnlargementChain J K m) :
      EnlargementChain I K (m + 1)

/-- An ordinary chain retains the replacement edges at each step. -/
inductive OrdinaryEnlargementChain (G : SimpleGraph V) : Finset V → Finset V → ℕ → Prop
  | refl (I : Finset V) : OrdinaryEnlargementChain G I I 0
  | step {I J K : Finset V} {m : ℕ} (enlarge : OrdinaryEnlargementStep G I J)
      (rest : OrdinaryEnlargementChain G J K m) : OrdinaryEnlargementChain G I K (m + 1)

theorem OrdinaryEnlargementChain.toEnlargementChain {I J : Finset V} {m : ℕ}
    (h : OrdinaryEnlargementChain G I J m) : EnlargementChain I J m := by
  induction h with
  | refl I => exact .refl I
  | step enlarge _ ih => exact .step enlarge.size enlarge.lost ih

private theorem difference_card_triangle (I J K : Finset V) :
    (I \ K).card ≤ (I \ J).card + (J \ K).card := by
  have hSub : I \ K ⊆ (I \ J) ∪ (J \ K) := by
    intro x hx
    obtain ⟨hxI, hxK⟩ := mem_sdiff.mp hx
    by_cases hxJ : x ∈ J
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hxJ, hxK⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hxI, hxJ⟩)
  exact (card_le_card hSub).trans (card_union_le _ _)

/-- After `m` enlargements at most `m` old anchors are lost and at most `2*m` new ones are used. -/
theorem enlargement_chain_bounds {I J : Finset V} {m : ℕ} (h : EnlargementChain I J m) :
    J.card = I.card + m ∧ (I \ J).card ≤ m ∧ (J \ I).card ≤ 2 * m := by
  induction h with
  | refl => simp
  | @step I J K m hSize hLost hRest ih =>
    have hGain : (J \ I).card ≤ 2 := by
      have hIJ := card_sdiff_add_card I J
      have hJI := card_sdiff_add_card J I
      rw [union_comm J I] at hJI
      omega
    have hLoss := difference_card_triangle I J K
    have hAdded := difference_card_triangle K J I
    obtain ⟨hCard, hMissing, hNew⟩ := ih
    exact ⟨by omega, by omega, by omega⟩

/-- Lost high anchors use the same removal allowance as lost low anchors. -/
theorem enlargement_chain_retains_lows {I J H L : Finset V} {m : ℕ}
    (h : EnlargementChain I J m) (hH : H ⊆ I) (hL : L ⊆ I) (hDisj : Disjoint H L) :
    L.card - (m - (H \ J).card) ≤ (L ∩ J).card := by
  have hSeparated : Disjoint (H \ J) (L \ J) := Finset.disjoint_left.mpr (by
    intro v hvH hvL
    exact Finset.disjoint_left.mp hDisj (mem_sdiff.mp hvH).1 (mem_sdiff.mp hvL).1)
  have hCovered : (H \ J) ∪ (L \ J) ⊆ I \ J := by
    intro v hv
    rcases mem_union.mp hv with hvH | hvL
    · exact mem_sdiff.mpr ⟨hH (mem_sdiff.mp hvH).1, (mem_sdiff.mp hvH).2⟩
    · exact mem_sdiff.mpr ⟨hL (mem_sdiff.mp hvL).1, (mem_sdiff.mp hvL).2⟩
  have hLost := (card_le_card hCovered).trans (enlargement_chain_bounds h).2.1
  rw [card_union_of_disjoint hSeparated] at hLost
  have hPartition : (L \ J).card + (L ∩ J).card = L.card := by
    have hSub : L ∩ J ⊆ L := inter_subset_left
    have hDiff : L \ (L ∩ J) = L \ J := by
      ext v
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [← hDiff]
    exact card_sdiff_add_card_eq_card hSub
  omega

private theorem added_highs_card_add_old (I J H : Finset V) :
    ((J \ I) ∩ H).card + (I ∩ H).card =
      (J ∩ H).card + ((I ∩ H) \ J).card := by
  let shared := I ∩ J ∩ H
  have hSubI : shared ⊆ I ∩ H := by
    intro v hv
    simp only [shared, mem_inter] at hv ⊢
    exact ⟨hv.1.1, hv.2⟩
  have hSubJ : shared ⊆ J ∩ H := by
    intro v hv
    simp only [shared, mem_inter] at hv ⊢
    exact ⟨hv.1.2, hv.2⟩
  have hOld : (I ∩ H) \ shared = (I ∩ H) \ J := by
    ext v
    simp only [shared, mem_sdiff, mem_inter]
    tauto
  have hNew : (J ∩ H) \ shared = (J \ I) ∩ H := by
    ext v
    simp only [shared, mem_sdiff, mem_inter]
    tauto
  have hOldCount := card_sdiff_add_card_eq_card hSubI
  have hNewCount := card_sdiff_add_card_eq_card hSubJ
  rw [hOld] at hOldCount
  rw [hNew] at hNewCount
  omega

/-- A lost high anchor reduces the possible net increase in the number of highs. -/
theorem enlargement_chain_high_count {I J H : Finset V} {m : ℕ}
    (h : EnlargementChain I J m) :
    (J ∩ H).card + ((I ∩ H) \ J).card ≤ (I ∩ H).card + 2 * m := by
  have hCount := added_highs_card_add_old I J H
  have hNew := (card_le_card (inter_subset_left : (J \ I) ∩ H ⊆ J \ I)).trans
    (enlargement_chain_bounds h).2.2
  omega

/-- Equality in the high-growth bound identifies all endpoint additions as
highs and accounts for every removal, including lost old highs. -/
theorem enlargement_chain_of_saturated_high_gain {I J H : Finset V} {m : ℕ}
    (h : EnlargementChain I J m)
    (hGain : (J ∩ H).card + ((I ∩ H) \ J).card = (I ∩ H).card + 2 * m) :
    (J \ I).card = 2 * m ∧ (I \ J).card = m ∧ J \ I ⊆ H := by
  have hHigh := added_highs_card_add_old I J H
  have hNewHighCount : ((J \ I) ∩ H).card = 2 * m := by omega
  obtain ⟨hSize, _, hNewBound⟩ := enlargement_chain_bounds h
  have hAll : (J \ I) ∩ H = J \ I :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  have hNewCount : (J \ I).card = 2 * m := by rw [← hAll, hNewHighCount]
  have hIJ := card_sdiff_add_card I J
  have hJI := card_sdiff_add_card J I
  rw [union_comm J I] at hJI
  refine ⟨hNewCount, by omega, ?_⟩
  rw [← hAll]
  exact inter_subset_right

/-- At the first step of a chain attaining the high-growth bound, the swap
adds two distinct final highs and removes one permanently lost old anchor.
The remaining chain also attains its high-growth bound. -/
theorem enlargement_step_of_saturated_high_gain {I J K H : Finset V} {m : ℕ}
    (hSize : J.card = I.card + 1) (hLost : (I \ J).card ≤ 1)
    (hRest : EnlargementChain J K m)
    (hGain : (K ∩ H).card + ((I ∩ H) \ K).card = (I ∩ H).card + 2 * (m + 1)) :
    (I \ J).card = 1 ∧ (J \ I).card = 2 ∧
      J \ I ⊆ (K \ I) ∩ H ∧ I \ J ⊆ I \ K ∧
      (K ∩ H).card + ((J ∩ H) \ K).card = (J ∩ H).card + 2 * m := by
  let first := (J \ I) ∩ H
  let later := (K \ J) ∩ H
  let final := (K \ I) ∩ H
  have hFinal := added_highs_card_add_old I K H
  have hC : final.card = 2 * (m + 1) := by
    dsimp [final]
    omega
  have hCover : final ⊆ first ∪ later := by
    intro v hv
    obtain ⟨hvK, hvH⟩ := mem_inter.mp hv
    obtain ⟨hvK, hvI⟩ := mem_sdiff.mp hvK
    by_cases hvJ : v ∈ J
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvJ, hvI⟩, hvH⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvK, hvJ⟩, hvH⟩)
  have hFirst : EnlargementChain I J 1 := .step hSize hLost (.refl J)
  have hA : first.card ≤ 2 := (card_le_card (inter_subset_left : first ⊆ J \ I)).trans
    (enlargement_chain_bounds hFirst).2.2
  have hB : later.card ≤ 2 * m := (card_le_card (inter_subset_left : later ⊆ K \ J)).trans
    (enlargement_chain_bounds hRest).2.2
  have hCombined := (card_le_card hCover).trans (card_union_le first later)
  have hACard : first.card = 2 := by omega
  have hBCard : later.card = 2 * m := by omega
  have hEqual : final = first ∪ later := eq_of_subset_of_card_le hCover (by
    have hUnion := card_union_le first later
    omega)
  have hFirstCount := added_highs_card_add_old I J H
  have hFirstGain : (J ∩ H).card + ((I ∩ H) \ J).card = (I ∩ H).card + 2 * 1 := by
    change ((J \ I) ∩ H).card = 2 at hACard
    omega
  have hTailCount := added_highs_card_add_old J K H
  have hTailGain : (K ∩ H).card + ((J ∩ H) \ K).card = (J ∩ H).card + 2 * m := by
    change ((K \ J) ∩ H).card = 2 * m at hBCard
    omega
  obtain ⟨hFirstNew, hFirstLost, hFirstHigh⟩ :=
    enlargement_chain_of_saturated_high_gain hFirst hFirstGain
  obtain ⟨_, _, hTailHigh⟩ :=
    enlargement_chain_of_saturated_high_gain hRest hTailGain
  refine ⟨hFirstLost, by simpa using hFirstNew, ?_, ?_, hTailGain⟩
  · intro v hv
    have hvA : v ∈ first := mem_inter.mpr ⟨hv, hFirstHigh hv⟩
    change v ∈ final
    rw [hEqual]
    exact mem_union_left later hvA
  · intro v hv
    obtain ⟨hvI, hvJ⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨hvI, fun hvK => ?_⟩
    have hvAdded : v ∈ K \ J := mem_sdiff.mpr ⟨hvK, hvJ⟩
    have hvB : v ∈ later := mem_inter.mpr ⟨hvAdded, hTailHigh hvAdded⟩
    have hvC : v ∈ final := hEqual ▸ mem_union_right first hvB
    exact (mem_sdiff.mp (mem_inter.mp hvC).1).2 hvI

/-- A net gain of two highs per enlargement retains every old high and uses the
entire removal allowance on old lows. All new vertices are high. -/
theorem enlargement_chain_of_full_high_gain {I J H : Finset V} {m : ℕ}
    (h : EnlargementChain I J m)
    (hGain : (J ∩ H).card = (I ∩ H).card + 2 * m) :
    I ∩ H ⊆ J ∧ (I \ J).card = m ∧ J \ I ⊆ H := by
  have hHigh := enlargement_chain_high_count (H := H) h
  have hNoLost : ((I ∩ H) \ J).card = 0 := by omega
  have hKeep := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hNoLost)
  obtain ⟨_, hLost, hAddedHigh⟩ :=
    enlargement_chain_of_saturated_high_gain (H := H) h (by omega)
  exact ⟨hKeep, hLost, hAddedHigh⟩

theorem exists_ordinary_local_after_adjacency_enlargements [Fintype V] {I : Finset V}
    (hI : G.IsIndepSet I) :
    ∃ J : Finset V, ∃ m : ℕ, G.IsIndepSet J ∧ OrdinaryLocal G J ∧ OrdinaryEnlargementChain G I J m := by
  classical
  suffices aux : ∀ k (S : Finset V), Fintype.card V - S.card = k → G.IsIndepSet S →
      ∃ J : Finset V, ∃ m : ℕ, G.IsIndepSet J ∧ OrdinaryLocal G J ∧ OrdinaryEnlargementChain G S J m by
    exact aux _ I rfl hI
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hSize hS
    by_cases hLocal : OrdinaryLocal G S
    · exact ⟨S, 0, hS, hLocal, .refl S⟩
    · obtain ⟨T, hT, hStep⟩ := exists_ordinary_enlargement_step hS hLocal
      have hTSize := hStep.size
      have hTBound := card_le_univ T
      have hLt : Fintype.card V - T.card < k := by omega
      obtain ⟨J, m, hJ, hJLocal, hChain⟩ := ih _ hLt T rfl hT
      exact ⟨J, m + 1, hJ, hJLocal, .step hStep hChain⟩

theorem exists_ordinary_local_after_enlargements [Fintype V] {I : Finset V}
    (hI : G.IsIndepSet I) :
    ∃ J : Finset V, ∃ m : ℕ, G.IsIndepSet J ∧ OrdinaryLocal G J ∧ EnlargementChain I J m := by
  obtain ⟨J, m, hJ, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hI
  exact ⟨J, m, hJ, hLocal, hChain.toEnlargementChain⟩

end Erdos151.Order67
