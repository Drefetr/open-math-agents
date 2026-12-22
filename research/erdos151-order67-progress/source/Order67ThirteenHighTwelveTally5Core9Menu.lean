import Order67ThirteenHighTwelveMenuLookup

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def tally_5_9_menu : List MenuRow := [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩]
theorem tally_5_9_menu_complete : completeMenu 5 13190438 tally_5_9_menu := by decide +kernel
def tally_5_9_bucket (s : Nat) : Nat := 0
def tally_5_9_found : Nat → Bool := bucketFound ([] : List (List (Nat × Nat))) tally_5_9_bucket
end Erdos151.Order67.RankTwelveSupport
