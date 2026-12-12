import Order67ThirteenHighTwelveWideFloorMenu

/-! Restrict the marked-cut floor replay to the genuinely large omitted degrees. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def wideTall (r core inner : ℕ) : Bool := (List.finRange r).all
  (fun j => decide (7 ≤ pop13 (row (packedCutRows r core inner) j.val)))

theorem tall_floor_group_covered {q r core : Nat} (blocks : List (List (Nat × Nat)))
    (hCover : wideZeroMenus q r core (fun n => !wideTall r core n || packedFound blocks n) = true)
    (hCheck : ∀ block ∈ blocks, block.all (fun z => wideFloorReplay q r core z.1 z.2) = true)
    {rows : List Nat} (hr : WideMarkedRows q r core rows) (ht : wideTall r core (packMasks rows) = true) :
    ∃ tr, positiveFloorTraceRejected (packedCutRows r core (packMasks rows)) ((2^q-1) <<< r) tr = true := by
  have hf := wide_zero_menu_covers hr hCover
  simp only [ht,Bool.not_true,Bool.false_or] at hf
  obtain ⟨p,hp⟩ := packedFound_sound hf
  obtain ⟨b,hb,hp⟩ := List.mem_flatten.mp hp
  exact ⟨packedSteps 16 p,List.all_eq_true.mp (hCheck b hb) (packMasks rows,p) hp⟩

#print axioms tall_floor_group_covered
end Erdos151.Order67.RankTwelveSupport
