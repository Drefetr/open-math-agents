import Order67ThirteenHighTwelveGradeElevenTrace
import Order67ThirteenHighTwelveMarkedRowsCheck
import Order67ThirteenHighTwelvePackedLookup

/-! Check sorted positive-mark cuts while allowing additional zero rows belonging to unmarked highs. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def WideMarkedRows (q r core : Nat) (rows : List Nat) : Prop :=
  rows.length = 13-r ∧ rows.Pairwise (· ≤ ·) ∧
  (∀ v ∈ rows, v < 2^r ∧ maskAllowed r core v = true) ∧ q ≤ rows.count 0

def wideZeroMenus (q r core : Nat) (found : Nat → Bool) : Bool :=
  ((List.range (13-r+1)).filter (fun z => decide (q ≤ z))).all (fun z =>
    markedRowsCheck ((List.range (2^r)).filter (maskAllowed r core)) found (13-r) 0 z [])

def wideFloorReplay (q r core inside pick : Nat) : Bool :=
  positiveFloorTraceRejected (packedCutRows r core inside) ((2^q-1) <<< r) (packedSteps 16 pick)

theorem wide_zero_menu_covers {q r core : Nat} {found : Nat → Bool} {rows : List Nat}
    (hr : WideMarkedRows q r core rows) (hCover : wideZeroMenus q r core found = true) :
    found (packMasks rows) = true := by
  obtain ⟨hL,hPair,hAll,hZ⟩ := hr
  have hCnt := List.count_le_length (a := 0) (l := rows)
  have hM : rows.count 0 ∈ (List.range (13-r+1)).filter (fun z => decide (q ≤ z)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true hZ⟩
  apply markedRowsCheck_covers ((List.range (2^r)).filter (maskAllowed r core)) found rows 0 [] hPair
    (fun _ _ => Nat.zero_le _)
  · exact fun v hv _ => List.mem_filter.mpr ⟨List.mem_range.mpr (hAll v hv).1,(hAll v hv).2⟩
  · rw [hL]
    unfold wideZeroMenus at hCover
    exact List.all_eq_true.mp hCover (rows.count 0) hM

theorem wide_floor_group_covered {q r core : Nat} (blocks : List (List (Nat × Nat)))
    (hCover : wideZeroMenus q r core (packedFound blocks) = true)
    (hCheck : ∀ block ∈ blocks, block.all (fun z => wideFloorReplay q r core z.1 z.2) = true)
    {rows : List Nat} (hr : WideMarkedRows q r core rows) :
    ∃ tr, positiveFloorTraceRejected (packedCutRows r core (packMasks rows)) ((2^q-1) <<< r) tr = true := by
  have hf := wide_zero_menu_covers (found := packedFound blocks) hr hCover
  obtain ⟨p,hp⟩ := packedFound_sound (blocks := blocks) (s := packMasks rows) hf
  obtain ⟨b,hb,hp⟩ := List.mem_flatten.mp hp
  have hh := List.all_eq_true.mp (hCheck b hb) (packMasks rows,p) hp
  exact ⟨packedSteps 16 p,hh⟩

#print axioms wide_zero_menu_covers
#print axioms wide_floor_group_covered
end Erdos151.Order67.RankTwelveSupport
