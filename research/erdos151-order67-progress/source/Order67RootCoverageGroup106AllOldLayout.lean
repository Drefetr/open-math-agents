import Order67RootCoverageGroup106AllOldCore
import Order67RootCoverageGroup106PairRoot

/-! Tight regular-column layouts after the physical singleton cuts. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses neighbors spokeDeficit)
open RootCoverageAmbient (Bounds degreeSixLabel)
open RootCoverageGroup398 (oldVertex outsideVertex oldSelected outsideSelected attachments attachment_cut
  regular A B)

structure TightRegular (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat) : Prop where
  deficit_eq : oldDef univ d = (leftRegular S).card
  fullCount : (univ.filter fun i : Old => 0 < d (oldVertex i)).card = (leftRegular S).card
  rowShape : ∀ i : Old, (d (oldVertex i) = 0 ∧ (rows i).card ≤ 1 ∧ Disjoint (rows i) (leftRegular S)) ∨
    (d (oldVertex i) = 1 ∧ (leftRegular S).card = 2 ∧ rows i = leftRegular S)

theorem tight_regular_layout {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d) (hAll : oldSelected S = univ)
    (hDrop : ∀ i : Old, ∀ j ∈ leftRegular S, rows i = {j} → 1 ≤ d (oldVertex i)) :
    TightRegular rows S d := by
  let O := oldSelected S
  let Q := leftRegular S
  let q := (chosenRegular S).card
  let k := Q.card
  let D := oldDef O d
  let L := leftContacts rows S
  let σ := leftShort rows S
  have hP := B_price_bound h
  have hP' := regular_contact_balance h
  have hCount := regular_left_count S
  have hMin : 2 ≤ q := h.twoRegular
  change k + q = 4 at hCount
  change L + σ = 2 * k at hP'
  change D + q + (usedChosen rows S).card + oldShort rows O (outsideSelected S) + σ + zeroShort rows S ≤ 4 at hP
  have hSmall : k ≤ 2 := by omega
  have hPint (i : Old) : (rows i ∩ Q).card ≤ 2 * d (oldVertex i) := by
    have hWidth : (rows i ∩ Q).card ≤ (rows i).card := card_le_card inter_subset_left
    have hWQ : (rows i ∩ Q).card ≤ k := card_le_card inter_subset_right
    by_cases hE : (rows i ∩ Q).card = 0
    · omega
    · obtain ⟨j, hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hE)
      by_cases h1 : (rows i).card = 1
      · have hr : rows i = {j} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mp hj).1)
          (by rw [card_singleton, h1])).symm
        have hp := hDrop i j (mem_inter.mp hj).2 hr
        omega
      · have hd := h.deficit (oldVertex i)
        rw [degree_old] at hd
        unfold spokeDeficit at hd
        split at hd <;> (try split at hd) <;> omega
  have hSum : L = ∑ i : Old, (rows i ∩ Q).card := by
    change (∑ j ∈ Q, attachments rows O j) = _
    change O = univ at hAll
    rw [hAll, ← attachment_cut]
  have hDsum : D = ∑ i : Old, d (oldVertex i) := by
    change oldDef O d = _
    change O = univ at hAll
    rw [hAll]
    rfl
  have hAllow : L ≤ 2 * D := by
    rw [hSum, hDsum, mul_sum]
    exact sum_le_sum fun i _ => hPint i
  have hD : D = k := by omega
  have hL : L = 2 * k := by omega
  have hEach : ∀ i : Old, (rows i ∩ Q).card = 2 * d (oldVertex i) := by
    have hSums : (∑ i : Old, (rows i ∩ Q).card) = ∑ i : Old, 2 * d (oldVertex i) := by
      rw [← hSum, ← mul_sum, ← hDsum, hL, hD]
    exact fun i => (sum_eq_sum_iff_of_le (fun j _ => hPint j)).mp hSums i (mem_univ _)
  have hRow (i : Old) : (d (oldVertex i) = 0 ∧ (rows i).card ≤ 1 ∧ Disjoint (rows i) Q) ∨
      (d (oldVertex i) = 1 ∧ k = 2 ∧ rows i = Q) := by
    have he := hEach i
    have hq : (rows i ∩ Q).card ≤ k := card_le_card inter_subset_right
    have hd := h.deficit (oldVertex i)
    rw [degree_old] at hd
    by_cases h0 : d (oldVertex i) = 0
    · refine Or.inl ⟨h0, ?_, ?_⟩
      · rw [h0] at hd
        unfold spokeDeficit at hd
        split at hd <;> (try split at hd) <;> omega
      · exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    · have h1 : d (oldVertex i) = 1 := by omega
      have hk : k = 2 := by omega
      have hw : (rows i).card ≤ 2 := by
        rw [h1] at hd
        unfold spokeDeficit at hd
        split at hd <;> (try split at hd) <;> omega
      have hIncl : rows i ∩ Q = Q := eq_of_subset_of_card_le inter_subset_right (by change k ≤ _; omega)
      have hIncl' : rows i ∩ Q = rows i := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact Or.inr ⟨h1, hk, hIncl'.symm.trans hIncl⟩
  refine ⟨?_, ?_, hRow⟩
  · change O = univ at hAll
    simpa only [D, hAll] using hD
  · have hCountD : (univ.filter fun i : Old => 0 < d (oldVertex i)).card = ∑ i : Old, d (oldVertex i) := by
      calc
        _ = ∑ i : Old, (if 0 < d (oldVertex i) then 1 else 0) := by rw [← sum_filter]; simp
        _ = _ := by
          apply sum_congr rfl
          intro i _
          rcases hRow i with ⟨h0, _, _⟩ | ⟨h1, _, _⟩
          · simp [h0]
          · simp [h1]
    rw [hCountD, ← hDsum]
    exact hD

theorem no_cold_zero_omitted {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {S : Finset Vertex}
    (ambient : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (h : GlobalSupport rows S (fun v => 7 - spokes v)) (hAll : oldSelected S = univ)
    (hMiss : (0 : Outside) ∉ outsideSelected S) (h0 : attachments rows univ 0 ≤ 1) : False := by
  let d := fun v => 7 - spokes v
  let D := oldDef univ d
  have hPrice := B_price_bound h
  rw [hAll] at hPrice
  change D + (chosenRegular S).card + (usedChosen rows S).card + oldShort rows univ (outsideSelected S) +
    leftShort rows S + zeroShort rows S ≤ 4 at hPrice
  have hZ : 1 ≤ zeroShort rows S := by
    change 1 ≤ if (0 : Outside) ∈ outsideSelected S then 0 else 2 - attachments rows (oldSelected S) 0
    rw [if_neg hMiss, hAll]
    omega
  have hMin := h.twoRegular
  change 2 ≤ (chosenRegular S).card at hMin
  have hD : D ≤ 1 := by omega
  have hNoOldTen (i : Old) : (degreeSixLabel outside rows spokes).grade (oldVertex i) ≤ 9 := by
    have hDi : d (oldVertex i) ≤ D := single_le_sum (f := fun j => d (oldVertex j))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hb := bounds.grade (oldVertex i)
    by_contra! hn
    have he : (degreeSixLabel outside rows spokes).grade (oldVertex i) = 10 := by omega
    have hs := bounds.noTD _ he
    change 7 - spokes (oldVertex i) ≤ D at hDi
    omega
  have hT := tight_regular_layout h hAll (fun i j hj he => by
    have hx : (rows i).card = 1 := by rw [he, card_singleton]
    have h6 := all_old_cold_singleton_drop ambient bounds h hAll h0 hNoOldTen hx
    omega)
  have hEq := hT.deficit_eq
  have hCard := regular_left_count S
  change D = (leftRegular S).card at hEq
  omega

theorem no_all_old_zero_chosen {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (ambient : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (h : GlobalSupport rows (selected false) (fun v => 7 - spokes v)) (hn : Witnesses outside rows selected rank)
    (hAll : oldSelected (selected false) = univ) (h0 : (0 : Outside) ∈ outsideSelected (selected false)) : False := by
  let S := selected false
  let Q := leftRegular S
  let d := fun v => 7 - spokes v
  have hAtt := chosen_column_empty h hAll h0
  have hNoHot (i : Old) : (degreeSixLabel outside rows spokes).grade (oldVertex i) ≤ 9 := by
    apply grade_le_of_degree_four bounds
    rw [degree_old]
    have hD := h.degree (oldVertex i)
    rw [degree_old] at hD
    by_contra! hh
    have he := all_old_width_four_hits_A_zero h hAll (show (rows i).card = 4 by omega)
    have hiO : i ∈ oldSelected S := by rw [hAll]; exact mem_univ _
    have hiN := Finset.disjoint_left.mp (chosen_old_misses h hiO) (show (0 : Outside) ∈ rows i by rw [he]; exact mem_insert_self _ _)
    exact hiN h0
  have hDrop (i : Old) (hi : (rows i).card = 1) : 1 ≤ d (oldVertex i) := by
    have h6 := all_old_cold_singleton_drop ambient bounds h hAll (by omega) hNoHot hi
    change 1 ≤ 7 - spokes (oldVertex i)
    omega
  have ht := tight_regular_layout h hAll (fun i j hj he => hDrop i (by rw [he, card_singleton]))
  have hFull (i : Old) : rows i = ∅ ∨ (d (oldVertex i) = 1 ∧ Q.card = 2 ∧ rows i = Q) := by
    rcases ht.rowShape i with ⟨hDi, hw, _⟩ | hf
    · left
      apply card_eq_zero.mp
      by_contra! hc
      have hOne : (rows i).card = 1 := by omega
      have hPos := hDrop i hOne
      change d (oldVertex i) = 0 at hDi
      omega
    · exact Or.inr hf
  have hCount := ht.fullCount
  change (univ.filter fun i : Old => 0 < d (oldVertex i)).card = Q.card at hCount
  apply root_layout_impossible hn
  by_cases hEmpty : Q.card = 0
  · exact Or.inl (fun i => (hFull i).resolve_right (fun hf => by omega))
  · obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (univ.filter fun i : Old => 0 < d (oldVertex i)).card by omega)
    have hiD := (mem_filter.mp hi).2
    have hQ2 : Q.card = 2 := by
      rcases ht.rowShape i with ⟨hDi, _, _⟩ | ⟨_, hTwo, _⟩
      · change d (oldVertex i) = 0 at hDi
        omega
      · exact hTwo
    right
    refine ⟨Q, sdiff_subset, hQ2, fun i => ?_, ?_⟩
    · rcases hFull i with he | ⟨_, _, he⟩
      · rw [he]
        exact empty_subset _
      · rw [he]
    · have hSub : (univ.filter fun i : Old => 0 < d (oldVertex i)) ⊆ univ.filter (fun i : Old => Q ⊆ rows i) := by
        intro i hi
        have hiD := (mem_filter.mp hi).2
        rcases ht.rowShape i with ⟨hDi, _, _⟩ | ⟨_, _, he⟩
        · change d (oldVertex i) = 0 at hDi
          omega
        · exact mem_filter.mpr ⟨mem_univ _, by rw [he]⟩
      exact (show 2 ≤ (univ.filter fun i : Old => 0 < d (oldVertex i)).card by rw [hCount, hQ2]).trans
        (card_le_card hSub)

end Erdos151.Order67.RootCoverageGroup106
