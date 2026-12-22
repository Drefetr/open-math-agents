import Order67RootCoverageGroup408Structure

/-! The global XII after the singly attached old rows lose one spoke. -/
namespace Erdos151.Order67.RootCoverageGroup408

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors spokeDeficit)
open scoped BigOperators

def pairLayout (rows : Rows) (Q : Finset Outside) : Prop :=
  Q ⊆ regular ∧ Q.card = 2 ∧ (∀ i, rows i ⊆ Q) ∧
    2 ≤ (univ.filter fun i : Old => Q ⊆ rows i).card

private theorem empty_from_zero_deficit {rows : Rows} {O : Finset Old} {d : Vertex → Nat}
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hSingleton : ∀ i : Old, (rows i).card = 1 → 1 ≤ d (oldVertex i))
    (hZero : oldDef O d = 0) (i : Old) (hi : i ∈ O) : rows i = ∅ := by
  apply card_eq_zero.mp
  have hWidth := old_def_zero_width rows O d hD hZero i hi
  have hD0 := (old_defs_point rows O d hD i hi).2
  by_contra! hne
  have hs := hSingleton i (by omega)
  omega

private theorem B_all_layout (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hRows : ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ outside.Adj j k)
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    (hSingleton : ∀ i : Old, (rows i).card = 1 → 1 ≤ d (oldVertex i))
    (hRoot : rootVertex ∉ S) (hU : outsideSelected S ⊆ B) (hTwo : 2 ≤ (outsideSelected S).card)
    (hOld : oldSelected S = univ) (hBudget : globalPrice rows S d ≤ 4) :
    (∀ i, rows i = ∅) ∨ ∃ Q, pairLayout rows Q := by
  let U := outsideSelected S
  let Q := B \ U
  let e : Nat := if (0 : Outside) ∈ U then 1 else 0
  let a := attachments rows univ 5
  let D := oldDef univ d
  let L := ∑ j ∈ Q, attachments rows univ j
  let N := (univ.filter fun i : Old => 2 ≤ (rows i ∩ Q).card).card
  change 2 ≤ U.card at hTwo
  have hQ : Q.card + U.card = 5 := B_part_card hU
  have hQmax : Q.card ≤ 3 := by omega
  have ha : a ≤ 1 := (attachment_le rows hDegree univ 5).trans (by decide +kernel)
  have hNotSel (i : Old) (j : Outside) (hj : j ∈ U) : j ∉ rows i := by
    have hi : i ∈ oldSelected S := by rw [hOld]; exact mem_univ _
    exact unattached_in_chosen_old hInd hi hj
  have hRowSub (i : Old) : rows i ⊆ insert 5 Q := by
    intro j hj
    rcases mem_insert.mp (row_sub_unsaturated rows hDegree i hj) with rfl | hB
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hB, fun hu => hNotSel i j hu hj⟩)
  have hFold : L = ∑ i : Old, (rows i ∩ Q).card := (attachment_cut rows univ Q).symm
  have hNAtMost : 2 * N ≤ L := by
    rw [hFold]
    calc
      _ = ∑ _ ∈ (univ.filter fun i : Old => 2 ≤ (rows i ∩ Q).card), (2 : Nat) := by simp [N, Nat.mul_comm]
      _ ≤ ∑ i ∈ (univ.filter fun i : Old => 2 ≤ (rows i ∩ Q).card), (rows i ∩ Q).card :=
        sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hLocalDef (i : Old) :
      (rows i ∩ Q).card ≤ d (oldVertex i) + if 2 ≤ (rows i ∩ Q).card then 1 else 0 := by
    have hX : (rows i ∩ Q).card ≤ 3 := (card_le_card inter_subset_right).trans hQmax
    have hY : (rows i ∩ Q).card ≤ (rows i).card := card_le_card inter_subset_left
    have hd := (old_defs_point rows univ d hD i (mem_univ _)).1
    have hOneD (hpos : 0 < (rows i).card) : 1 ≤ d (oldVertex i) := by
      by_cases hOne : (rows i).card = 1
      · exact hSingleton i hOne
      · unfold spokeDeficit at hd
        split at hd <;> (try split at hd) <;> omega
    by_cases hLarge : 2 ≤ (rows i ∩ Q).card
    · rw [if_pos hLarge]
      unfold spokeDeficit at hd
      split at hd <;> (try split at hd) <;> omega
    · rw [if_neg hLarge, Nat.add_zero]
      by_cases h0 : (rows i ∩ Q).card = 0
      · omega
      · have := hOneD (by omega)
        omega
  have hMain : L ≤ D + N := by
    rw [hFold]
    calc
      _ ≤ ∑ i : Old, (d (oldVertex i) + if 2 ≤ (rows i ∩ Q).card then 1 else 0) :=
        sum_le_sum fun i _ => hLocalDef i
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [D, N, oldDef]
  have hStrength (h0 : (0 : Outside) ∈ U) : L + a ≤ D + N := by
    have hAttach : a = ∑ i : Old, (if (5 : Outside) ∈ rows i then 1 else 0) := by
      rw [← sum_filter]
      simp [a, attachments]
    rw [hFold, hAttach, ← sum_add_distrib]
    calc
      _ ≤ ∑ i : Old, (d (oldVertex i) + if 2 ≤ (rows i ∩ Q).card then 1 else 0) := by
        apply sum_le_sum
        intro i _
        by_cases hA : (5 : Outside) ∈ rows i
        · have hSub : rows i ⊆ ({5} : Finset Outside) := by
            intro j hj
            have hPair := A5_row_subset rows hDegree hRows i hA hj
            simp only [mem_insert, mem_singleton] at hPair ⊢
            exact hPair.resolve_left (fun hj0 => hNotSel i 0 h0 (hj0 ▸ hj))
          have hOne : (rows i).card = 1 := by
            have heq : rows i = {5} := eq_of_subset_of_card_le hSub (by
              simpa using card_pos.mpr ⟨5, hA⟩)
            rw [heq, card_singleton]
          have hEmpty : rows i ∩ Q = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
            have hJ := mem_singleton.mp (hSub (mem_inter.mp hj).1)
            subst j
            exact (show (5 : Outside) ∉ B by decide) (mem_sdiff.mp (mem_inter.mp hj).2).1
          simpa [hA, hEmpty] using hSingleton i hOne
        · simpa only [if_neg hA, Nat.add_zero] using hLocalDef i
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [D, N, oldDef]
  have hQBudget : 2 * (5 - U.card) - L ≤ ∑ j ∈ Q, (2 - attachments rows univ j) := by
    have hBoth : 2 * Q.card ≤ (∑ j ∈ Q, (2 - attachments rows univ j)) + L := by
      unfold L
      rw [← sum_add_distrib]
      simpa [Nat.mul_comm] using sum_le_sum (s := Q)
        (fun j _ => show 2 ≤ (2 - attachments rows univ j) + attachments rows univ j by omega)
    omega
  have hUpper : L ≤ 2 * Q.card + (if (0 : Outside) ∈ Q then 1 else 0) := by
    calc
      _ ≤ ∑ j ∈ Q, (2 + if j = (0 : Outside) then 1 else 0) := by
        apply sum_le_sum
        intro j hj
        have hb := (mem_sdiff.mp hj).1
        have hc := attachment_le rows hDegree univ j
        by_cases hz : j = 0 <;> simp [outsideCap, outsideDegree_eq, hb, hz] at hc ⊢ <;> exact hc
      _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  have hPrice := global_price_lower rows S d hRoot
  rw [hOld] at hPrice
  have hDout : U.card - e ≤ outsideDef U d := by
    have := outside_def_lower hU hD
    change U.card - e + (U.filter fun j => 0 < attachments rows univ j).card ≤ outsideDef U d at this
    omega
  have hSout : outsideShort rows univ U = (∑ j ∈ Q, (2 - attachments rows univ j)) +
      2 * (2 - U.card) + (2 - (U.card - e + a)) := outside_short_exact_B rows univ hU hDegree
  change D + outsideDef U d + outsideShort rows univ U + oldShort rows univ U ≤ _ at hPrice
  have hBudget' : D + (U.card - e) + (2 * (5 - U.card) - L) + (2 - (U.card - e + a)) ≤ 4 := by
    omega
  have hSpecial : (0 : Outside) ∈ U := by
    by_contra h0
    have he : e = 0 := if_neg h0
    have hCap : L ≤ 2 * Q.card + 1 := by
      by_cases h : (0 : Outside) ∈ Q <;> simp [h] at hUpper <;> omega
    omega
  have he : e = 1 := if_pos hSpecial
  have hLStrong := hStrength hSpecial
  have hQ0 : (0 : Outside) ∉ Q := fun h => (mem_sdiff.mp h).2 hSpecial
  rw [if_neg hQ0, Nat.add_zero] at hUpper
  have hCases : U.card = 2 ∨ U.card = 3 ∨ U.card = 4 ∨ U.card = 5 := by omega
  rcases hCases with h2 | h3 | h4 | h5
  · omega
  · have hN : 2 ≤ N := by omega
    have hA0 : a = 0 := by omega
    have hSub (i : Old) : rows i ⊆ Q := by
      intro j hj
      rcases mem_insert.mp (hRowSub i hj) with rfl | hjQ
      · have hPos : 0 < a := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
        omega
      · exact hjQ
    have hQReg : Q ⊆ regular := by
      intro j hj
      exact mem_erase.mpr ⟨fun hj0 => hQ0 (hj0 ▸ hj), (mem_sdiff.mp hj).1⟩
    have hQTwo : Q.card = 2 := by omega
    refine Or.inr ⟨Q, hQReg, hQTwo, hSub, hN.trans (card_le_card fun i hi => ?_)⟩
    obtain ⟨_, hCard⟩ := mem_filter.mp hi
    have hEq : rows i = Q := eq_of_subset_of_card_le (hSub i) (by
      rwa [inter_eq_left.mpr (hSub i), ← hQTwo] at hCard)
    exact mem_filter.mpr ⟨mem_univ _, hEq.symm ▸ subset_rfl⟩
  · have hEmpty : (univ.filter fun i : Old => 2 ≤ (rows i ∩ Q).card) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hCard := (mem_filter.mp hi).2
      have hLe : (rows i ∩ Q).card ≤ Q.card := card_le_card inter_subset_right
      omega
    have hN0 : N = 0 := by simp [N, hEmpty]
    omega
  · have hDZero : D = 0 := by omega
    exact Or.inl fun i => empty_from_zero_deficit hD hSingleton hDZero i (mem_univ i)

/-- After reducing the singleton spokes, the global XII permits only the
empty old layout or the two-column layout tested by the root's own rank. -/
theorem actual_layout (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hRows : ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ outside.Adj j k)
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    (hSingleton : ∀ i : Old, (rows i).card = 1 → 1 ≤ d (oldVertex i))
    (hWidth : 6 ≤ S.card) (hBudget : globalPrice rows S d ≤ 4) :
    (∀ i, rows i = ∅) ∨ ∃ Q, pairLayout rows Q := by
  obtain ⟨hRoot, hKind⟩ := global_root_omitted rows S d hDegree hD hInd hWidth hBudget
  rcases hKind with hU | hPair
  · obtain ⟨hTwo, hCase⟩ := B_support_layout rows S d hDegree hD hRows hRoot hU hWidth hBudget
    rcases hCase with hAll | ⟨_, _, _, hZero, hFour⟩
    · exact B_all_layout rows S d hDegree hD hRows hInd hSingleton hRoot hU hTwo hAll hBudget
    · have hEmpty (j : Outside) : attachments rows (oldSelected S) j = 0 := by
        apply card_eq_zero.mpr
        exact eq_empty_iff_forall_notMem.mpr fun i hi => by
          obtain ⟨hiO, hij⟩ := mem_filter.mp hi
          simp [empty_from_zero_deficit hD hSingleton hZero i hiO] at hij
      simp [hEmpty] at hFour
  · obtain ⟨hAll, hZero, _, hReg⟩ := mixed_layout rows S d hDegree hD hRoot hPair hBudget
    have h := hReg 1 (by decide +kernel)
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < attachments rows (oldSelected S) 1 by omega)
    obtain ⟨hiO, hij⟩ := mem_filter.mp hi
    simp [empty_from_zero_deficit hD hSingleton hZero i hiO] at hij

end Erdos151.Order67.RootCoverageGroup408
