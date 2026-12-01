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

/-- A failure of locality gives an independent set of order one greater after at most one removal. -/
theorem exists_ordinary_enlargement {I : Finset V} (hI : G.IsIndepSet I)
    (hNonlocal : ¬ OrdinaryLocal G I) :
    ∃ J : Finset V, G.IsIndepSet J ∧ J.card = I.card + 1 ∧ (I \ J).card ≤ 1 := by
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
    refine ⟨J, hJ, ?_, ?_⟩
    · dsimp [J]
      rw [card_insert_of_notMem hMissX, card_insert_of_notMem hMissY, card_erase_of_mem ha]
      have hPos := card_pos.mpr ⟨a, ha⟩
      omega
    · have hSub : I \ J ⊆ {a} := by
        intro v hv
        rw [mem_singleton]
        by_contra hvne
        obtain ⟨hvI, hvJ⟩ := mem_sdiff.mp hv
        exact hvJ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hvne, hvI⟩)))
      simpa using card_le_card hSub
  · push Not at hDom
    obtain ⟨x, hxI, hxMiss⟩ := hDom
    refine ⟨insert x I, indep_insert_of_misses hI hxMiss, card_insert_of_notMem hxI, ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr (subset_insert x I)]
    simp

/-- A chain records only the cardinality and removal bounds of each ordinary enlargement. -/
inductive EnlargementChain : Finset V → Finset V → ℕ → Prop
  | refl (I : Finset V) : EnlargementChain I I 0
  | step {I J K : Finset V} {m : ℕ} (size : J.card = I.card + 1)
      (lost : (I \ J).card ≤ 1) (rest : EnlargementChain J K m) :
      EnlargementChain I K (m + 1)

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

/-- A lost high anchor reduces the possible net increase in the number of highs. -/
theorem enlargement_chain_high_count {I J H : Finset V} {m : ℕ}
    (h : EnlargementChain I J m) :
    (J ∩ H).card + ((I ∩ H) \ J).card ≤ (I ∩ H).card + 2 * m := by
  let shared := I ∩ J ∩ H
  have hNew : ((J ∩ H) \ shared).card ≤ 2 * m := by
    refine (card_le_card ?_).trans (enlargement_chain_bounds h).2.2
    intro v hv
    obtain ⟨hvJH, hvShared⟩ := mem_sdiff.mp hv
    obtain ⟨hvJ, hvH⟩ := mem_inter.mp hvJH
    exact mem_sdiff.mpr ⟨hvJ, fun hvI => hvShared (mem_inter.mpr ⟨mem_inter.mpr ⟨hvI, hvJ⟩, hvH⟩)⟩
  have hSharedI : shared ⊆ I ∩ H := by
    intro v hv
    obtain ⟨hvIJ, hvH⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨(mem_inter.mp hvIJ).1, hvH⟩
  have hSharedJ : shared ⊆ J ∩ H := by
    intro v hv
    obtain ⟨hvIJ, hvH⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨(mem_inter.mp hvIJ).2, hvH⟩
  have hMissing : (I ∩ H) \ shared = (I ∩ H) \ J := by
    ext v
    simp only [shared, mem_sdiff, mem_inter]
    tauto
  have hI := card_sdiff_add_card_eq_card hSharedI
  have hJ := card_sdiff_add_card_eq_card hSharedJ
  rw [hMissing] at hI
  omega

/-- A net gain of two highs per enlargement retains every old high and uses the
entire removal allowance on old lows. All new vertices are high. -/
theorem enlargement_chain_of_full_high_gain {I J H : Finset V} {m : ℕ}
    (h : EnlargementChain I J m)
    (hGain : (J ∩ H).card = (I ∩ H).card + 2 * m) :
    I ∩ H ⊆ J ∧ (I \ J).card = m ∧ J \ I ⊆ H := by
  have hHigh := enlargement_chain_high_count (H := H) h
  have hNoLost : ((I ∩ H) \ J).card = 0 := by omega
  have hKeep := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hNoLost)
  let addedHigh := (J \ I) ∩ H
  have hDisjoint : Disjoint (I ∩ H) addedHigh := by
    apply Finset.disjoint_left.mpr
    intro v hv hadd
    exact (mem_sdiff.mp (mem_inter.mp hadd).1).2 (mem_inter.mp hv).1
  have hUnion : (I ∩ H) ∪ addedHigh = J ∩ H := by
    ext v
    have hvKeep (hv : v ∈ I ∧ v ∈ H) : v ∈ J := hKeep (mem_inter.mpr hv)
    simp only [addedHigh, mem_union, mem_inter, mem_sdiff]
    tauto
  have hNewHigh := card_union_of_disjoint hDisjoint
  rw [hUnion] at hNewHigh
  obtain ⟨hSize, _, hAdded⟩ := enlargement_chain_bounds h
  have hAllHigh : addedHigh = J \ I :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  have hAddedSize : (J \ I).card = 2 * m := by
    rw [← hAllHigh]
    omega
  have hIJ := card_sdiff_add_card I J
  have hJI := card_sdiff_add_card J I
  rw [union_comm J I] at hJI
  refine ⟨hKeep, by omega, ?_⟩
  rw [← hAllHigh]
  exact inter_subset_right

theorem exists_ordinary_local_after_enlargements [Fintype V] {I : Finset V}
    (hI : G.IsIndepSet I) :
    ∃ J : Finset V, ∃ m : ℕ, G.IsIndepSet J ∧ OrdinaryLocal G J ∧ EnlargementChain I J m := by
  classical
  suffices aux : ∀ k (S : Finset V), Fintype.card V - S.card = k → G.IsIndepSet S →
      ∃ J : Finset V, ∃ m : ℕ, G.IsIndepSet J ∧ OrdinaryLocal G J ∧ EnlargementChain S J m by
    exact aux _ I rfl hI
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hSize hS
    by_cases hLocal : OrdinaryLocal G S
    · exact ⟨S, 0, hS, hLocal, .refl S⟩
    · obtain ⟨T, hT, hTSize, hLost⟩ := exists_ordinary_enlargement hS hLocal
      have hTBound := card_le_univ T
      have hLt : Fintype.card V - T.card < k := by omega
      obtain ⟨J, m, hJ, hJLocal, hChain⟩ := ih _ hLt T rfl hT
      exact ⟨J, m + 1, hJ, hJLocal, .step hTSize hLost hChain⟩

end Erdos151.Order67
