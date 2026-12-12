import Order67ThirteenHighTwelvePackedCut
import Order67ThirteenHighTwelveSmallCutOriginal

/-! Adjacency words for every representative of the two- to five-vertex omitted atlas. -/
namespace Erdos151.Order67.RankTwelveSupport

def coreWords : Nat → Array Nat
  | 2 => #[0,34]
  | 3 => #[0,2176,3204]
  | 4 => #[0,139264,205056,139298,206084,206118,237832]
  | 5 => #[0,8912896,13123584,8915072,13189376,13191552,15221248,13123618,13190404,13190438,15254024,14240144,16269840,7594776]
  | _ => #[]

private theorem coreWordAt2 : ∀ (k : Fin 2) (i j : Fin 2),
    (packedMask (RankTwelveWord.row (coreWords 2) k) i.val).testBit j.val = true ↔
      (atlasGraphOfRows (atlasLevel2Rows[k.val]?.getD #[])).Adj i j := by decide +kernel

private theorem coreWordAt3 : ∀ (k : Fin 3) (i j : Fin 3),
    (packedMask (RankTwelveWord.row (coreWords 3) k) i.val).testBit j.val = true ↔
      (atlasGraphOfRows (atlasLevel3Rows[k.val]?.getD #[])).Adj i j := by decide +kernel

private theorem coreWordAt4 : ∀ (k : Fin 7) (i j : Fin 4),
    (packedMask (RankTwelveWord.row (coreWords 4) k) i.val).testBit j.val = true ↔
      (atlasGraphOfRows (atlasLevel4Rows[k.val]?.getD #[])).Adj i j := by decide +kernel

private theorem coreWordAt5 : ∀ (k : Fin 14) (i j : Fin 5),
    (packedMask (RankTwelveWord.row (coreWords 5) k) i.val).testBit j.val = true ↔
      (atlasGraphOfRows (atlasLevel5Rows[k.val]?.getD #[])).Adj i j := by decide +kernel

theorem core_words_cover {r : Nat} (hr : 2 ≤ r) (ht : r ≤ 5) {B : SimpleGraph (Fin r)}
    (hB : B ∈ smallCoreList r) : ∃ k : Fin (coreWords r).size, ∀ i j : Fin r,
      (packedMask (RankTwelveWord.row (coreWords r) k) i.val).testBit j.val = true ↔ B.Adj i j := by
  interval_cases r
  · change B ∈ atlasGraphList (n := 2) (m := 2) atlasLevel2Rows at hB
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hB
    exact ⟨k,coreWordAt2 k⟩
  · change B ∈ atlasGraphList (n := 3) (m := 3) atlasLevel3Rows at hB
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hB
    exact ⟨k,coreWordAt3 k⟩
  · change B ∈ atlasGraphList (n := 4) (m := 7) atlasLevel4Rows at hB
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hB
    exact ⟨k,coreWordAt4 k⟩
  · change B ∈ atlasGraphList (n := 5) (m := 14) atlasLevel5Rows at hB
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hB
    exact ⟨k,coreWordAt5 k⟩

#print axioms core_words_cover
end Erdos151.Order67.RankTwelveSupport
