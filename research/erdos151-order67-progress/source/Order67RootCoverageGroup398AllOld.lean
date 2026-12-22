import Order67RootCoverageGroup398Actual
import Order67RootCoverageGroup398Root

/-! The all-old branch when no singleton old vertex has grade nine. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors spokeDeficit)

private theorem weak_B_count_bound {rows : Rows} (S : Finset Vertex)
    (hU : outsideSelected S ⊆ B) :
    let U := outsideSelected S
    let Q := B \ U
    let e : Nat := if (0 : Outside) ∈ U then 1 else 0
    (∑ j ∈ Q, (2 - attachments rows univ j)) +
      (4 - 2 * (U.card - e) - ∑ j ∈ weakA, attachments rows univ j) ≤
      outsideShort rows univ U := by
  let U := outsideSelected S
  let Q := B \ U
  let e : Nat := if (0 : Outside) ∈ U then 1 else 0
  let p := fun j => 2 - (outsideCross U j + attachments rows univ j)
  have hDisj : Disjoint Q weakA := by
    apply Finset.disjoint_left.mpr
    exact fun j hj hk => Finset.disjoint_left.mp disjoint_sides (mem_sdiff.mp hj).1 (by
      rw [A_eq]; exact mem_insert_of_mem hk)
  have hSub : Q ∪ weakA ⊆ univ \ U := by
    intro j hj
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_union.mp hj).elim (fun hj => (mem_sdiff.mp hj).2)
      (fun hj hjU => Finset.disjoint_left.mp disjoint_sides (hU hjU) (by rw [A_eq]; exact mem_insert_of_mem hj))⟩
  have hPrice : (∑ j ∈ Q, p j) + ∑ j ∈ weakA, p j ≤ outsideShort rows univ U := by
    rw [← sum_union hDisj]
    exact sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
  have hQcost : (∑ j ∈ Q, p j) = ∑ j ∈ Q, (2 - attachments rows univ j) := by
    apply sum_congr rfl
    intro j hj
    dsimp [p]
    rw [cross_B_same hU (mem_sdiff.mp hj).1, Nat.zero_add]
  have hWeakCost : 4 ≤ (∑ j ∈ weakA, p j) +
      (2 * (U.card - e) + ∑ j ∈ weakA, attachments rows univ j) := by
    have hPoint (j : Outside) (hj : j ∈ weakA) :
        2 ≤ p j + ((U.card - e) + attachments rows univ j) := by
      dsimp [p]
      rw [cross_B_weakA hU hj]
      change 2 ≤ 2 - (U.card - e + attachments rows univ j) + (U.card - e + attachments rows univ j)
      omega
    simpa [sum_add_distrib, weakA_card, Nat.mul_comm] using sum_le_sum (s := weakA) hPoint
  change (∑ j ∈ Q, (2 - attachments rows univ j)) +
    (4 - 2 * (U.card - e) - ∑ j ∈ weakA, attachments rows univ j) ≤ outsideShort rows univ U
  calc
    _ ≤ (∑ j ∈ Q, (2 - attachments rows univ j)) + ∑ j ∈ weakA, p j := by omega
    _ = (∑ j ∈ Q, p j) + ∑ j ∈ weakA, p j := by rw [hQcost]
    _ ≤ _ := hPrice

theorem all_old_rows_cold_impossible {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (h : Witnesses outside rows selected rank) (d : Vertex → Nat)
    (hRoot : rootVertex ∉ selected false) (hU : outsideSelected (selected false) ⊆ B)
    (hTwo : 2 ≤ (outsideSelected (selected false)).card) (hAll : oldSelected (selected false) = univ)
    (hBudget : globalPrice rows (selected false) d ≤ 4)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hCold : ∀ i : Old, (rows i).card = 1 → 1 ≤ d (oldVertex i)) : False := by
  let S := selected false
  let U := outsideSelected S
  let Q := B \ U
  let e : Nat := if (0 : Outside) ∈ U then 1 else 0
  let D := oldDef univ d
  let L := ∑ j ∈ Q, attachments rows univ j
  let sh := ∑ j ∈ Q, (2 - attachments rows univ j)
  let a := ∑ j ∈ weakA, attachments rows univ j
  let F := univ.filter fun i : Old => 2 ≤ (rows i ∩ Q).card
  let W := univ.filter fun i : Old => (rows i ∩ weakA).Nonempty
  change globalPrice rows S d ≤ 4 at hBudget
  have hShape := optimistic_geometry h
  have hI : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j := h.independent false
  have hRow (i : Old) : rows i ⊆ Q ∪ weakA := by
    intro j hj
    rcases mem_union.mp (row_sub_unsaturated rows h.degree i hj) with hb | ha
    · have hi : i ∈ oldSelected S := hAll.symm ▸ mem_univ _
      exact mem_union_left _ (mem_sdiff.mpr ⟨hb, fun hjU => unattached_in_chosen_old hI hi hjU hj⟩)
    · exact mem_union_right _ ha
  have hSplit : Q.card + U.card = 5 := B_part_card hU
  have hL : 2 * (5 - U.card) ≤ L + sh := by
    change 2 * (5 - U.card) ≤ (∑ j ∈ Q, attachments rows univ j) + ∑ j ∈ Q, (2 - attachments rows univ j)
    rw [← sum_add_distrib, show 5 - U.card = Q.card by omega]
    simpa [Nat.mul_comm] using sum_le_sum (s := Q) (fun j _ => show
      2 ≤ attachments rows univ j + (2 - attachments rows univ j) by omega)
  have hDD (i : Old) : (rows i).card ≤ 1 + d (oldVertex i) := by
    have hd := hD (oldVertex i)
    rw [degree_old] at hd
    have hw := hShape.oldWidth i
    unfold spokeDeficit at hd
    split at hd <;> (try split at hd) <;> omega
  have hCover (i : Old) : 0 < (rows i).card → 1 ≤ d (oldVertex i) := by
    intro hb
    rcases eq_or_lt_of_le (show 1 ≤ (rows i).card by omega) with h1 | h2
    · exact hCold i h1.symm
    · have := hDD i
      omega
  have hNF : F.card ≤ D := by
    change F.card ≤ ∑ i : Old, d (oldVertex i)
    calc
      _ = ∑ _ ∈ F, (1 : Nat) := by simp
      _ ≤ ∑ i ∈ F, d (oldVertex i) := sum_le_sum fun i hi => hCover i
        (by have hh := card_le_card (inter_subset_left : rows i ∩ Q ⊆ rows i)
            have hTwo := (mem_filter.mp hi).2
            omega)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hFL : 2 * F.card ≤ L := by
    change 2 * F.card ≤ ∑ j ∈ Q, attachments rows univ j
    rw [← attachment_cut]
    calc
      _ = ∑ _ ∈ F, (2 : Nat) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ F, (rows i ∩ Q).card := sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hWeak : a ≤ 2 := by
    change (∑ j ∈ weakA, attachments rows univ j) ≤ 2
    have hLim : ∀ j ∈ weakA, outsideCap j = 1 := by decide +kernel
    calc
      _ ≤ ∑ j ∈ weakA, (1 : Nat) := sum_le_sum fun j hj => (hLim j hj) ▸ attachment_le rows h.degree univ j
      _ = _ := by simp [weakA_card]
  have hMW : a ≤ 2 * W.card := by
    change (∑ j ∈ weakA, attachments rows univ j) ≤ _
    rw [← attachment_cut]
    have hZ : (∑ i : Old, (rows i ∩ weakA).card) = ∑ i ∈ W, (rows i ∩ weakA).card := by
      symm
      exact sum_filter_of_ne (fun i _ hi => card_pos.mp (Nat.pos_of_ne_zero hi))
    rw [hZ]
    simpa [weakA_card, Nat.mul_comm] using sum_le_sum (s := W)
      (fun i _ => card_le_card (inter_subset_right : rows i ∩ weakA ⊆ weakA))
  have hFCut (i : Old) : (rows i ∩ Q).card ≤ d (oldVertex i) + if i ∈ F then 1 else 0 := by
    have hCard : (rows i ∩ Q).card ≤ (rows i).card := card_le_card inter_subset_left
    have hWidth := hDD i
    by_cases hf : i ∈ F
    · rw [if_pos hf]
      omega
    · rw [if_neg hf]
      have hh : ¬ 2 ≤ (rows i ∩ Q).card := fun hp => hf (mem_filter.mpr ⟨mem_univ _, hp⟩)
      by_cases hz : (rows i ∩ Q).card = 0
      · omega
      · have := hCover i (by omega)
        omega
  have hSumCut : L ≤ D + F.card := by
    change (∑ j ∈ Q, attachments rows univ j) ≤ (∑ i : Old, d (oldVertex i)) + F.card
    rw [← attachment_cut]
    simpa [sum_add_distrib, ← sum_filter, F] using sum_le_sum (s := univ) (fun i _ => hFCut i)
  have hWeakCut : e = 1 → L + W.card ≤ D + F.card := by
    intro he
    have hz : (0 : Outside) ∈ U := by dsimp [e] at he; split at he <;> simp_all
    have hPoint (i : Old) : (rows i ∩ Q).card + (if i ∈ W then 1 else 0) ≤
        d (oldVertex i) + (if i ∈ F then 1 else 0) := by
      by_cases hw : i ∈ W
      · obtain ⟨j, hj⟩ := (mem_filter.mp hw).2
        have hs := weakA_row_subset rows h.degree h.independentRows (mem_inter.mp hj).1 (mem_inter.mp hj).2
        have hn : Disjoint (rows i) Q := disjoint_left.mpr fun k hki hkQ => by
          have ht := hs hki
          have hWeakSub : ∀ k ∈ ({0, 5, 6} : Finset Outside), k = 0 ∨ k ∉ B := by decide +kernel
          rcases hWeakSub k ht with rfl | hb
          · exact (mem_sdiff.mp hkQ).2 hz
          · exact hb (mem_sdiff.mp hkQ).1
        rw [disjoint_iff_inter_eq_empty.mp hn, card_empty, if_pos hw, Nat.zero_add]
        exact (hCover i (card_pos.mpr ⟨j, (mem_inter.mp hj).1⟩)).trans (Nat.le_add_right _ _)
      · simpa [hw] using hFCut i
    change (∑ j ∈ Q, attachments rows univ j) + W.card ≤ (∑ i : Old, d (oldVertex i)) + F.card
    rw [← attachment_cut]
    simpa [sum_add_distrib, ← sum_filter, W, F] using sum_le_sum (s := univ) (fun i _ => hPoint i)
  have hQreg : e = 1 → Q ⊆ regular := by
    intro he j hj
    have hz : (0 : Outside) ∈ U := by dsimp [e] at he; split at he <;> simp_all
    refine mem_erase.mpr ⟨?_, (mem_sdiff.mp hj).1⟩
    rintro rfl
    exact (mem_sdiff.mp hj).2 hz
  have hCapQ : L ≤ 2 * (5 - U.card) ∨ e = 0 := by
    by_cases he : e = 0
    · exact Or.inr he
    · have he1 : e = 1 := by dsimp [e] at *; split at he <;> simp_all
      left
      calc
        L ≤ ∑ _ ∈ Q, (2 : Nat) := by
          change (∑ j ∈ Q, attachments rows univ j) ≤ _
          apply sum_le_sum
          intro j hj
          have ht := attachment_le rows h.degree univ j
          have hh : ∀ k ∈ regular, outsideCap k = 2 := by decide +kernel
          rwa [hh j (hQreg he1 hj)] at ht
        _ = _ := by simp [Nat.mul_comm]; omega
  have hOne : e = 1 → U.card = 4 → F.card = 0 := by
    intro _ h4
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have := card_le_card (inter_subset_right : rows i ∩ Q ⊆ Q)
    have := (mem_filter.mp hi).2
    omega
  have hPrice := global_price_lower rows S d hRoot
  rw [hAll] at hPrice
  have hLow := selected_B_price rows U d hU hD
  have hDef : U.card - e ≤ outsideDef U d := by
    dsimp [e]
    split <;> rename_i hh <;> simp only [hh, if_true, if_false] at hLow ⊢ <;> omega
  have hShort := weak_B_count_bound (rows := rows) S hU
  change sh + (4 - 2 * (U.card - e) - a) ≤ outsideShort rows univ U at hShort
  change D + outsideDef U d + outsideShort rows univ U + oldShort rows univ U ≤ _ at hPrice
  have hBudget' : D + (U.card - e) + sh + (4 - 2 * (U.card - e) - a) ≤ 4 := by omega
  have he : e ≤ 1 := by dsimp [e]; split <;> omega
  obtain ⟨heOne, hc⟩ := all_singletons_cold_numeric U.card e D sh L a W.card F.card hTwo
    ((card_le_card hU).trans B_card.le) he hBudget' hL hNF hFL hCapQ hOne hWeak hMW hSumCut hWeakCut
  apply root_layout_impossible h
  rcases hc with ⟨h3, _, ha, hF⟩ | ⟨h5, hDz⟩
  · have hNoWeak (i : Old) : rows i ⊆ Q := by
      intro j hj
      rcases mem_union.mp (hRow i hj) with hq | hw
      · exact hq
      · have hOne : 1 ≤ attachments rows univ j := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
        have hSum := single_le_sum (f := attachments rows univ) (fun _ _ => Nat.zero_le _) hw
        change attachments rows univ j ≤ a at hSum
        omega
    right
    refine ⟨Q, hQreg heOne, by omega, hNoWeak, ?_⟩
    have hSub : F ⊆ univ.filter fun i : Old => Q ⊆ rows i := by
      intro i hi
      have hh := (mem_filter.mp hi).2
      have hEq : rows i ∩ Q = Q := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact mem_filter.mpr ⟨mem_univ _, hEq ▸ inter_subset_left⟩
    exact hF.ge.trans (card_le_card hSub)
  · left
    intro i
    apply card_eq_zero.mp
    by_contra! hn
    have hp := hCover i (by omega)
    have hs := single_le_sum (f := fun j => d (oldVertex j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    change d (oldVertex i) ≤ D at hs
    omega

end Erdos151.Order67.RootCoverageGroup398
