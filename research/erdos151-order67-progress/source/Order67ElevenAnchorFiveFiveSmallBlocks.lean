import Order67ElevenAnchorFiveFive

/-! Split the ordinary-link check into blocks of eight first-anchor masks. -/
namespace Erdos151.Order67

def elevenFiveFiveSmallBlockCheck (i : Fin 14) (block : Fin 4) : Bool :=
  let rows := elevenAtlasResidualRow (z := 5) (atlasLevel5Rows[i.val]?.getD #[])
  (List.finRange 8).all fun offset => elevenFiveFiveSmallProfiles.all fun sizes =>
    !(elevenFiveFiveHeadSearch rows (sizes.headD 0) (8 * block.val + offset.val) sizes.tail)

theorem eleven_five_five_small_of_blocks (i : Fin 14)
    (hBlocks : ∀ block : Fin 4, elevenFiveFiveSmallBlockCheck i block = true) :
    elevenFiveFiveSmallProfiles.all (fun sizes =>
      !(elevenFiveFiveSearch (elevenAtlasResidualRow (z := 5) (atlasLevel5Rows[i.val]?.getD #[])) sizes)) = true := by
  apply List.all_eq_true.mpr
  intro sizes hSizes
  cases sizes with
  | nil => simp [elevenFiveFiveSmallProfiles] at hSizes
  | cons p tail =>
    have hNo : elevenFiveFiveSearch (elevenAtlasResidualRow (z := 5) (atlasLevel5Rows[i.val]?.getD #[]))
        (p :: tail) = false := by
      apply eleven_five_five_search_false_of_heads
      intro m
      let block : Fin 4 := ⟨m.val / 8, by have hm := m.isLt; omega⟩
      let offset : Fin 8 := ⟨m.val % 8, Nat.mod_lt _ (by decide)⟩
      have hBlock := hBlocks block
      unfold elevenFiveFiveSmallBlockCheck at hBlock
      have hOffset := List.all_eq_true.mp hBlock offset (List.mem_finRange offset)
      have hSize := List.all_eq_true.mp hOffset (p :: tail) hSizes
      have hMask : 8 * block.val + offset.val = m.val := Nat.div_add_mod m.val 8
      simp only [List.headD_cons, List.tail_cons, hMask] at hSize
      cases h : elevenFiveFiveHeadSearch (elevenAtlasResidualRow (z := 5) (atlasLevel5Rows[i.val]?.getD #[]))
          p m.val tail <;> simp [h] at hSize ⊢
    simp [hNo]

end Erdos151.Order67
