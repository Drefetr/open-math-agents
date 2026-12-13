import Order67ThirteenHighTwelveElevenReplayEquality
import Order67ThirteenHighTwelveMenuLookup

/-! A checked positive lookup in the specified bucket retrieves the actual certified trace. -/
namespace Erdos151.Order67.RankTwelveSupport

theorem eleven_indexed_group_covered {q r core u : Nat} (blocks : List (List (Nat × Nat)))
    (bucket : Nat → Nat)
    (hCover : markedRowsCheck (positiveRowMenu r core u) (bucketFound blocks bucket)
      (13-r) 0 q [] = true)
    (hChecked : ∀ block ∈ blocks, block.all (fun z => elevenReplayComputation q r core u z.1 z.2) = true)
    {rows : List Nat} (hr : MarkedRootRows q r core u rows) :
    ∃ tr, gradeElevenTraceRejected (packedCutRows r core (packMasks rows)) ((2^q-1) <<< r) u tr = true := by
  have hF := eleven_menu_covers (found := bucketFound blocks bucket) hr hCover
  obtain ⟨p,hp⟩ := bucketFound_sound hF
  obtain ⟨block,hb,hp⟩ := List.mem_flatten.mp hp
  have hc := List.all_eq_true.mp (hChecked block hb) (packMasks rows,p) hp
  rw [← eleven_group_replay_eq_computation] at hc
  exact ⟨packedSteps 16 p,hc⟩

#print axioms eleven_indexed_group_covered
end Erdos151.Order67.RankTwelveSupport
