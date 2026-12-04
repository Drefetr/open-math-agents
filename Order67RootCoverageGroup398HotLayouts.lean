import Order67RootCoverageGroup398Hot
import Order67RootCoverageGroup398Orbit

/-! Closing the all-old branch when a singleton can keep grade nine. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors spokeDeficit)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_grade)

private theorem mixed_total (rows : Rows) (hWidth : ∀ i, (rows i).card ≤ 1) :
    attachments rows univ 0 + attachments rows univ 5 + attachments rows univ 6 ≤ 5 := by
  have hSum : (∑ j ∈ mixedTriple, attachments rows univ j) ≤ 5 := by
    rw [← attachment_cut]
    simpa using (sum_le_sum fun i _ => (card_le_card inter_subset_left).trans (hWidth i) :
      (∑ i : Old, (rows i ∩ mixedTriple).card) ≤ ∑ _ : Old, 1)
  rw [mixedTriple, sum_insert (by decide : (0 : Outside) ∉ ({5, 6} : Finset Outside)),
    sum_insert (by decide : (5 : Outside) ∉ ({6} : Finset Outside)), sum_singleton] at hSum
  omega

private theorem positive_deficit_width (rows : Rows) (d : Vertex → Nat) (i : Old)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hWidth : (rows i).card ≤ 3) : (rows i).card ≤ 1 + d (oldVertex i) := by
  have hd := hD (oldVertex i)
  rw [degree_old] at hd
  unfold spokeDeficit at hd
  split at hd <;> (try split at hd) <;> omega

private theorem mixed_scope (rows : Rows) (S : Finset Vertex)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    (hAll : oldSelected S = univ) (hQ : B \ outsideSelected S = {0}) :
    ∀ i, rows i ⊆ mixedTriple := by
  intro i j hj
  rcases mem_union.mp (row_sub_unsaturated rows hDegree i hj) with hb | ha
  · have hjQ : j ∈ B \ outsideSelected S := mem_sdiff.mpr ⟨hb, fun hjU =>
      unattached_in_chosen_old hInd (hAll.symm ▸ mem_univ i) hjU hj⟩
    rw [hQ] at hjQ
    rw [mem_singleton.mp hjQ]
    decide
  · exact mem_insert_of_mem (by simpa [weakA] using ha)

private theorem attach_bound_at_weak (rows : Rows) (j : Outside) (hj : j ∈ weakA)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5) : attachments rows univ j ≤ 1 := by
  have h := attachment_le rows hDegree univ j
  have hA : ∀ j ∈ weakA, outsideCap j = 1 := by decide +kernel
  rwa [hA j hj] at h

theorem all_old_hot_layout_impossible {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (ambient : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (h : Witnesses outside rows selected rank)
    (hRootGrade : (degreeSixLabel outside rows spokes).grade 13 = 10)
    (hRoot : rootVertex ∉ selected false) (hU : outsideSelected (selected false) ⊆ B)
    (hAll : oldSelected (selected false) = univ) (hTwo : 2 ≤ (outsideSelected (selected false)).card)
    (hBudget : globalPrice rows (selected false) (fun i => 7 - spokes i) ≤ 4)
    (hTriple : let L := degreeSixLabel outside rows spokes
      29 ≤ L.grade (outsideVertex 0) + L.grade (outsideVertex 5) + L.grade (outsideVertex 6)) : False := by
  let S := selected false
  let U := outsideSelected S
  let Q := B \ U
  let d := fun v => 7 - spokes v
  let D := oldDef univ d
  let L := ∑ j ∈ Q, attachments rows univ j
  let sh := ∑ j ∈ Q, (2 - attachments rows univ j)
  let a := ∑ j ∈ weakA, attachments rows univ j
  let a0 := attachments rows univ 0
  let a5 := attachments rows univ 5
  let a6 := attachments rows univ 6
  let c := (degreeSixLabel outside rows spokes).grade
  have hD (i : Vertex) : spokeDeficit (neighbors outside rows i).card ≤ d i :=
    Nat.sub_le_sub_left (bounds.spokes_le_cap outside i) _
  have hI : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w := h.independent false
  change oldSelected S = univ at hAll
  change globalPrice rows S d ≤ 4 at hBudget
  change 29 ≤ c (outsideVertex 0) + c (outsideVertex 5) + c (outsideVertex 6) at hTriple
  have hNo0 : (0 : Outside) ∉ U := by
    intro h0
    have hAtt := selected_attachment_bound hI h0
    rw [hAll, card_univ, Fintype.card_fin] at hAtt
    have hG0 : c (outsideVertex 0) ≤ 8 := by
      change (degreeSixLabel outside rows spokes).grade (outsideVertex 0) ≤ 8
      rw [degreeSixLabel_grade, degree_outside, show outsideDegree 0 = 1 by decide +kernel]
      have hC := bounds.zeroMark (outsideVertex 0)
      omega
    have h5 : c (outsideVertex 5) ≤ 10 := bounds.grade _
    have h6 : c (outsideVertex 6) ≤ 10 := bounds.grade _
    omega
  have hU4 : U.card ≤ 4 := by
    have hSub : U ⊆ regular := fun j hj => mem_erase.mpr ⟨by rintro rfl; exact hNo0 hj, hU hj⟩
    exact (card_le_card hSub).trans regular_card.le
  have hQ0 : (0 : Outside) ∈ Q := mem_sdiff.mpr ⟨by decide, hNo0⟩
  have hQCount : Q.card + U.card = 5 := B_part_card hU
  have hShape := optimistic_geometry h
  have hDef := selected_B_price rows U d hU hD
  rw [if_neg hNo0, if_neg hNo0] at hDef
  have hShort : sh ≤ outsideShort rows univ U := chosen_old_outside_short rows univ U hU
  have hPrice := global_price_lower rows S d hRoot
  rw [hAll] at hPrice
  change D + outsideDef U d + outsideShort rows univ U + oldShort rows univ U ≤ _ at hPrice
  have hBudget' : D + U.card + sh ≤ 4 := by omega
  have hWidthSum : L + a ≤ 5 + D := all_old_width_budget rows Q d sdiff_subset hShape.oldWidth hD
  have ha : a = a5 + a6 := by
    dsimp [a, a5, a6]
    rw [weakA, sum_insert (by decide : (5 : Outside) ∉ ({6} : Finset Outside)), sum_singleton]
  have ha5 : a5 ≤ 1 := attach_bound_at_weak rows 5 (by decide) h.degree
  have ha6 : a6 ≤ 1 := attach_bound_at_weak rows 6 (by decide) h.degree
  have ht0 : 5 ≤ (neighbors outside rows (outsideVertex 0)).card → a0 = 4 := by
    intro hh
    have hd := h.degree (outsideVertex 0)
    rw [degree_outside, show outsideDegree 0 = 1 by decide +kernel] at hh hd
    change 1 + a0 ≤ 5 at hd
    change 5 ≤ 1 + a0 at hh
    omega
  have ht5 : 5 ≤ (neighbors outside rows (outsideVertex 5)).card → a5 = 1 := by
    intro hh
    rw [degree_outside, show outsideDegree 5 = 4 by decide +kernel] at hh
    change 5 ≤ 4 + a5 at hh
    omega
  have ht6 : 5 ≤ (neighbors outside rows (outsideVertex 6)).card → a6 = 1 := by
    intro hh
    rw [degree_outside, show outsideDegree 6 = 4 by decide +kernel] at hh
    change 5 ≤ 4 + a6 at hh
    omega
  have hDpoint (i : Old) : d (oldVertex i) ≤ D :=
    single_le_sum (f := fun j => d (oldVertex j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hRow4 (hFour : U.card = 4) : Q = {0} := by
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hQ0) (by rw [card_singleton]; omega)).symm
  have hFourShape (hFour : U.card = 4) :
      (∀ i, rows i ⊆ mixedTriple) ∧ (∀ i, (rows i).card ≤ 1) ∧ 2 ≤ a0 := by
    have hScope := mixed_scope rows S h.degree hI hAll (hRow4 hFour)
    have hWidths (i : Old) : (rows i).card ≤ 1 := by
      have hw := positive_deficit_width rows d i hD (hShape.oldWidth i)
      have := hDpoint i
      omega
    have hSh : sh = 2 - a0 := by dsimp [sh, a0]; rw [hRow4 hFour, sum_singleton]
    exact ⟨hScope, hWidths, by omega⟩
  rcases hot_triple_two_active bounds hTriple with ⟨h0, hOneWeak⟩ | ⟨h5, h6⟩
  · have ha0 := ht0 h0
    have haPos : 1 ≤ a := by
      rcases hOneWeak with h5 | h6
      · have := ht5 h5
        omega
      · have := ht6 h6
        omega
    have hBound := special_hot_bounds rows S d h.degree hD hI hRoot hU hAll hShape.oldWidth hBudget h0
    change 3 ≤ U.card ∧ a ≤ U.card - 3 at hBound
    have hFour : U.card = 4 := by omega
    have haOne : a = 1 := by omega
    obtain ⟨hSub, hw, _⟩ := hFourShape hFour
    have hFinish (q : outside ≃g outside) (hq : mixedTriple.map q.toEquiv.toEmbedding = mixedTriple)
        (hAtt : ∀ j ∈ mixedTriple, attachments rows univ j = attachments residueRows univ (q j)) : False := by
      have hMono : Monotone (rootMaskCode ∘ residueRows) := by decide +kernel
      have hR : ∀ i, residueRows i ⊆ mixedTriple := by decide +kernel
      have hW : ∀ i, (residueRows i).card ≤ 1 := by decide +kernel
      obtain ⟨f, hFix⟩ := iso_of_mixed_triple_counts q hMono hq hSub hw hR hW hAtt
      exact no_ambient_of_residue_iso f hFix ambient bounds hRootGrade
    rcases hOneWeak with h5 | h6
    · have ha5 := ht5 h5
      have ha6 : a6 = 0 := by omega
      apply hFinish SimpleGraph.Iso.refl (by decide +kernel)
      have hh : ∀ j ∈ mixedTriple, attachments residueRows univ j =
          (if j = 0 then 4 else if j = 5 then 1 else 0) := by decide +kernel
      intro j hj
      change attachments rows univ j = attachments residueRows univ j
      rw [hh j hj]
      have hKind : ∀ j ∈ mixedTriple, j = 0 ∨ j = 5 ∨ j = 6 := by decide +kernel
      rcases hKind j hj with rfl | rfl | rfl
      · exact ha0
      · exact ha5
      · exact ha6
    · have ha6 := ht6 h6
      have ha5 : a5 = 0 := by omega
      apply hFinish swapWeak (by decide +kernel)
      have hh : ∀ j ∈ mixedTriple, attachments residueRows univ (swapWeak j) =
          (if j = 0 then 4 else if j = 6 then 1 else 0) := by decide +kernel
      intro j hj
      rw [hh j hj]
      have hKind : ∀ j ∈ mixedTriple, j = 0 ∨ j = 5 ∨ j = 6 := by decide +kernel
      rcases hKind j hj with rfl | rfl | rfl
      · exact ha0
      · exact ha5
      · exact ha6
  · have ha5 := ht5 h5
    have ha6 := ht6 h6
    have haTwo : a = 2 := by omega
    have hL : 2 * (5 - U.card) ≤ L + sh := by
      change 2 * (5 - U.card) ≤ (∑ j ∈ Q, attachments rows univ j) + ∑ j ∈ Q, (2 - attachments rows univ j)
      rw [← sum_add_distrib, show 5 - U.card = Q.card by omega]
      simpa [Nat.mul_comm] using sum_le_sum (s := Q) (fun j _ => show
        2 ≤ attachments rows univ j + (2 - attachments rows univ j) by omega)
    have hQ3 : 3 ≤ U.card := by omega
    by_cases hFour : U.card = 4
    · obtain ⟨hSub, hw, ha0⟩ := hFourShape hFour
      have hTotal : a0 + a5 + a6 ≤ 5 := mixed_total rows hw
      have hCount : a0 = 2 ∨ a0 = 3 := by omega
      have hFinish (b : Bool) (hb : a0 = if b then 3 else 2) : False := by
        have hMono : ∀ b, Monotone (rootMaskCode ∘ weakPairRows b) := by decide +kernel
        have hR : ∀ b i, weakPairRows b i ⊆ mixedTriple := by decide +kernel
        have hW : ∀ b i, (weakPairRows b i).card ≤ 1 := by decide +kernel
        have hKind : ∀ j ∈ mixedTriple, j = 0 ∨ j = 5 ∨ j = 6 := by decide +kernel
        have hh : ∀ b j, j ∈ mixedTriple → attachments (weakPairRows b) univ j =
            (if j = 0 then if b then 3 else 2 else 1) := by decide +kernel
        have hAtt : ∀ j ∈ mixedTriple, attachments rows univ j = attachments (weakPairRows b) univ j := by
          intro j hj
          rw [hh b j hj]
          rcases hKind j hj with rfl | rfl | rfl
          · exact hb
          · exact ha5
          · exact ha6
        obtain ⟨f, hFix⟩ := iso_of_mixed_triple_counts SimpleGraph.Iso.refl
          (hMono b) (by decide +kernel) hSub hw (hR b) (hW b) hAtt
        exact no_ambient_of_weakPair_iso b f hFix ambient bounds hRootGrade
      exact hCount.elim (hFinish false) (hFinish true)
    · have hThree : U.card = 3 := by omega
      have hEq := both_weak_three_exact D sh L (by omega) (by omega) (by omega)
      have hCQ : Q.card = 2 := by omega
      obtain ⟨j, hj⟩ := card_eq_one.mp (show (Q.erase 0).card = 1 by rw [card_erase_of_mem hQ0, hCQ])
      have hjQ : j ∈ Q.erase 0 := hj.symm ▸ mem_singleton_self j
      have hjReg : j ∈ regular := mem_erase.mpr ⟨(mem_erase.mp hjQ).1, (mem_sdiff.mp (mem_erase.mp hjQ).2).1⟩
      have hScope : Q = {0, j} := by rw [← insert_erase hQ0, hj]
      let aj := attachments rows univ j
      have hLL : L = a0 + aj := by
        dsimp [L, a0, aj]
        rw [hScope, sum_insert (by simpa using (mem_erase.mp hjQ).1.symm), sum_singleton]
      have hSS : sh = (2 - a0) + (2 - aj) := by
        dsimp [sh, a0, aj]
        rw [hScope, sum_insert (by simpa using (mem_erase.mp hjQ).1.symm), sum_singleton]
      have hjMany : D + 1 ≤ aj := by omega
      have hSingle : ∃ i : Old, rows i = {j} := by
        by_contra! hn
        have hLess : aj ≤ D := by
          let C := univ.filter fun i : Old => j ∈ rows i
          change C.card ≤ ∑ i : Old, d (oldVertex i)
          calc
            _ = ∑ _ ∈ C, (1 : Nat) := by simp
            _ ≤ ∑ i ∈ C, d (oldVertex i) := by
              apply sum_le_sum
              intro i hi
              have he := (mem_filter.mp hi).2
              have hc : 1 < (rows i).card := by
                by_contra! hs
                exact hn i (eq_of_subset_of_card_le (singleton_subset_iff.mpr he) (by simpa using hs)).symm
              have hw := positive_deficit_width rows d i hD (hShape.oldWidth i)
              omega
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        omega
      obtain ⟨i, hi⟩ := hSingle
      have hCold := regular_singleton_cap ambient bounds hShape hi hjReg
      have h1 : (rows i).card ≤ d (oldVertex i) := by
        rw [hi, card_singleton]
        change 1 ≤ 7 - spokes (oldVertex i)
        omega
      have hStronger : L + a ≤ 4 + D := by
        change (∑ j ∈ Q, attachments rows univ j) + (∑ j ∈ weakA, attachments rows univ j) ≤ 4 + D
        rw [Q_weak_attachments rows univ Q sdiff_subset]
        calc
          _ ≤ ∑ k : Old, (d (oldVertex k) + if k = i then 0 else 1) := by
            apply sum_le_sum
            intro k _
            have hk := card_le_card (inter_subset_left : rows k ∩ (Q ∪ weakA) ⊆ rows k)
            by_cases hk' : k = i
            · subst k
              simp only [↓reduceIte, Nat.add_zero]
              exact hk.trans h1
            · have hw := positive_deficit_width rows d k hD (hShape.oldWidth k)
              rw [if_neg hk']
              omega
          _ = _ := by
            rw [sum_add_distrib]
            have hCount : (∑ k : Old, (if k = i then 0 else 1)) = 4 := by
              have hSplit := sum_erase_add (univ : Finset Old)
                (fun k => if k = i then (0 : Nat) else 1) (mem_univ i)
              rw [if_pos rfl, Nat.add_zero] at hSplit
              calc
                _ = ∑ k ∈ (univ : Finset Old).erase i, (if k = i then 0 else 1) := hSplit.symm
                _ = ∑ _ ∈ (univ : Finset Old).erase i, (1 : Nat) :=
                  sum_congr rfl fun k hk => if_neg (mem_erase.mp hk).1
                _ = _ := by simp
            rw [hCount]
            exact Nat.add_comm _ _
      omega

end Erdos151.Order67.RootCoverageGroup398
