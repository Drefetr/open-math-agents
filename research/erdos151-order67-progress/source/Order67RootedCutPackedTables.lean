import Order67ResidualDensityTwelveFourRootSemantics
import Order67RootedCutPairSearch

/-! Packed row and pair tests for cuts in `(4,5)` graphs. -/

namespace Erdos151.Order67

private theorem rootedCutBitColumn_at {s j : Nat} (hj : j < s) (m : Nat) :
    (rootedCutBitColumn s j).testBit m = (decide (m < 2 ^ s) && m.testBit j) := by
  induction s generalizing m with
  | zero => omega
  | succ s ih =>
      rw [rootedCutBitColumn, Nat.pow_succ]
      by_cases he : s = j
      · subst j
        rw [if_pos rfl, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
        by_cases hm : m < 2 ^ s
        · simp [not_le.mpr hm, Nat.testBit_lt_two_pow hm]
        · have hlo := not_lt.mp hm
          by_cases hm' : m < 2 ^ s * 2
          · have hb : m.testBit s = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hlo
              (by simpa only [Nat.pow_succ] using hm')
            have hsub : m - 2 ^ s < 2 ^ s := by omega
            simp [hlo, hm', hb, hsub]
          · have hsub : ¬ m - 2 ^ s < 2 ^ s := by omega
            simp [hm', hsub]
      · have hjs : j < s := by omega
        rw [if_neg he, Nat.testBit_or, Nat.testBit_shiftLeft, ih hjs, ih hjs]
        by_cases hm : m < 2 ^ s
        · have hm' : m < 2 ^ s * 2 := by omega
          simp [hm, hm', not_le.mpr hm]
        · have hlo := not_lt.mp hm
          have hsub : m - 2 ^ s < 2 ^ s ↔ m < 2 ^ s * 2 := by omega
          have hbit : (m - 2 ^ s).testBit j = m.testBit j := by
            conv_rhs => rw [show m = 2 ^ s + (m - 2 ^ s) by omega]
            exact (Nat.testBit_two_pow_add_gt hjs _).symm
          simp [hm, hlo, hsub, hbit]

private theorem rootedCutPackedAll_at {α : Type} {s m : Nat} (hm : m < 2 ^ s)
    (xs : List α) (f : α → Nat) :
    ((xs.map f).foldr (· &&& ·) (rootedCutFullTable s)).testBit m =
      xs.all (fun x => (f x).testBit m) := by
  induction xs with
  | nil => simp [rootedCutFullTable, hm]
  | cons x rest ih => simp only [List.map_cons, List.foldr_cons, Nat.testBit_and, List.all_cons, ih]

private theorem rootedCutListAllCongr {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ a ∈ xs, p a = q a) : xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.all_cons]
      rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

theorem rooted_cut_packed_row_at {s m : Nat} (far : Array Nat) (hm : m < 2 ^ s) :
    (rootedCutPackedTables s far).row.testBit m = (rootedCutFarTriangles s far).all
      (fun (a, b, c) => !(m.testBit a && m.testBit b && m.testBit c)) := by
  unfold rootedCutPackedTables
  rw [rootedCutPackedAll_at hm]
  apply rootedCutListAllCongr
  rintro ⟨a, b, c⟩ h
  obtain ⟨ha, hb, hc, _, _⟩ := (residual_root_triples_membership s a b c).mp (List.mem_filter.mp h).1
  simp [rootedCutFullTable, hm, rootedCutBitColumn_at ha, rootedCutBitColumn_at hb,
    rootedCutBitColumn_at hc]

theorem rooted_cut_packed_common_at {s m : Nat} (far : Array Nat) (hm : m < 2 ^ s) :
    (rootedCutPackedTables s far).common.testBit m = (rootedCutFarEdges s far).all
      (fun (a, b) => !(m.testBit a && m.testBit b)) := by
  unfold rootedCutPackedTables
  rw [rootedCutPackedAll_at hm]
  apply rootedCutListAllCongr
  rintro ⟨a, b⟩ h
  obtain ⟨ha, hb, _⟩ := (residual_root_pairs_membership s a b).mp (List.mem_filter.mp h).1
  simp [rootedCutFullTable, hm, rootedCutBitColumn_at ha, rootedCutBitColumn_at hb]

theorem rooted_cut_packed_touching_at {s m : Nat} (far : Array Nat) (hm : m < 2 ^ s) :
    (rootedCutPackedTables s far).touching.testBit m = (rootedCutFarIndependentTriples s far).all
      (fun (a, b, c) => m.testBit a || m.testBit b || m.testBit c) := by
  unfold rootedCutPackedTables
  rw [rootedCutPackedAll_at hm]
  apply rootedCutListAllCongr
  rintro ⟨a, b, c⟩ h
  obtain ⟨ha, hb, hc, _, _⟩ := (residual_root_triples_membership s a b c).mp (List.mem_filter.mp h).1
  simp [hm, rootedCutBitColumn_at ha, rootedCutBitColumn_at hb, rootedCutBitColumn_at hc]

private theorem rooted_cut_mask_card_succ (s m : Nat) :
    residualRootMaskCard (s + 1) m = residualRootMaskCard s m + if m.testBit s then 1 else 0 := by
  unfold residualRootMaskCard
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : m.testBit s <;> simp [h]

private theorem rooted_cut_mask_card_pow_add (s m : Nat) :
    residualRootMaskCard s (2 ^ s + m) = residualRootMaskCard s m := by
  unfold residualRootMaskCard
  congr 1
  apply List.filter_congr
  intro i hi
  exact Nat.testBit_two_pow_add_gt (List.mem_range.mp hi) m

private theorem rooted_cut_width_masks_mem {s m : Nat} (hm : m < 2 ^ s) :
    m ∈ rootedCutWidthMasks s (residualRootMaskCard s m) := by
  induction s generalizing m with
  | zero =>
      have he : m = 0 := by simpa using hm
      subst m
      decide
  | succ s ih =>
      rw [rootedCutWidthMasks, if_neg (not_lt.mpr (residual_root_mask_card_le_size _ _)), List.mem_append]
      by_cases hlo : m < 2 ^ s
      · left
        have hbit : m.testBit s = false := Nat.testBit_lt_two_pow hlo
        simpa [rooted_cut_mask_card_succ, hbit] using ih hlo
      · right
        let k := m - 2 ^ s
        have he : m = 2 ^ s + k := by dsimp [k]; omega
        have hk : k < 2 ^ s := by rw [Nat.pow_succ] at hm; dsimp [k]; omega
        have hbit : m.testBit s = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (not_lt.mp hlo) hm
        have hcard : residualRootMaskCard (s + 1) m = residualRootMaskCard s k + 1 := by
          rw [rooted_cut_mask_card_succ, hbit, if_pos rfl, he, rooted_cut_mask_card_pow_add]
        rw [hcard, if_neg (by omega), Nat.add_sub_cancel]
        exact List.mem_map.mpr ⟨k, ih hk, he.symm⟩

theorem rooted_cut_mask_options_mem {s m w : Nat} (hm : m < 2 ^ s) (hw : w ≤ s)
    (hcard : residualRootMaskCard s m = w) : m ∈ (rootedCutMaskOptions s)[w]?.getD [] := by
  have h := rooted_cut_width_masks_mem hm
  rw [hcard] at h
  simpa [rootedCutMaskOptions, show w < s + 1 by omega] using h

theorem rooted_cut_packed_options_mem {tables : RootedCutPackedTables} {masks : Array (List Nat)}
    {m w : Nat} (h : m ∈ masks[w]?.getD []) (hb : tables.row.testBit m = true) :
    m ∈ (rootedCutPackedOptions tables masks)[w]?.getD [] := by
  unfold rootedCutPackedOptions
  rw [Array.getElem?_map]
  cases he : masks[w]? with
  | none => simp [he] at h
  | some l =>
      have hm : m ∈ l := by simpa only [he, Option.getD_some] using h
      simpa only [Option.map_some, Option.getD_some, List.mem_filter] using And.intro hm hb

end Erdos151.Order67
