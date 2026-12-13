import Order67ThirteenHighTwelveWideFloorMenu
import Order67ThirteenHighTwelveMenuLookup
import Order67ThirteenHighTwelveFloorReplayComputation

/-! Transfer a checked floor trace from the bucket containing the actual packed high rows. -/
namespace Erdos151.Order67.RankTwelveSupport

theorem wide_floor_replay_eq_computation (q r core inside picks : Nat) :
    wideFloorReplay q r core inside picks = floorReplayComputation q r core inside picks := rfl

theorem wide_floor_bucket_covered {q r core : Nat} (blocks : List (List (Nat × Nat)))
    (bucket : Nat → Nat)
    (hCover : wideZeroMenus q r core (bucketFound blocks bucket) = true)
    (hChecked : ∀ b ∈ blocks, b.all (fun z => floorReplayComputation q r core z.1 z.2) = true)
    {rows : List Nat} (hr : WideMarkedRows q r core rows) :
    ∃ tr, positiveFloorTraceRejected (packedCutRows r core (packMasks rows)) ((2^q-1) <<< r) tr = true := by
  obtain ⟨p,hp⟩ := bucketFound_sound (wide_zero_menu_covers hr hCover)
  obtain ⟨b,hb,hp⟩ := List.mem_flatten.mp hp
  have hh := List.all_eq_true.mp (hChecked b hb) (packMasks rows,p) hp
  exact ⟨packedSteps 16 p,hh⟩

#print axioms wide_floor_replay_eq_computation
#print axioms wide_floor_bucket_covered
end Erdos151.Order67.RankTwelveSupport
