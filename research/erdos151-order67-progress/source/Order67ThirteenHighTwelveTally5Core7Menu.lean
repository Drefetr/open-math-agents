import Order67ThirteenHighTwelveMenuLookup
import Order67ThirteenHighTwelvePacked5Core7

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def tally_5_7_menu : List MenuRow := [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩]
theorem tally_5_7_menu_complete : completeMenu 5 13123618 tally_5_7_menu := by decide +kernel
def tally_5_7_bucket (s : Nat) : Nat := (if s ≤ 567486619714 then (if s ≤ 567486318657 then (if s ≤ 567419144257 then (if s ≤ 567385657410 then 1 else 2) else (if s ≤ 567420159009 then (if s ≤ 567419211841 then 2 else (if s ≤ 567419347009 then 2 else 3)) else (if s ≤ 567420260385 then 3 else (if s ≤ 567420395553 then 3 else 0)))) else (if s ≤ 567486484546 then (if s ≤ 567486451778 then 0 else (if s ≤ 567486452802 then 0 else (if s ≤ 567486453825 then 0 else 1))) else (if s ≤ 567486613568 then (if s ≤ 567486517313 then 1 else (if s ≤ 567486580801 then 1 else 2)) else (if s ≤ 567486613570 then 1 else (if s ≤ 567486615618 then 1 else 2))))) else (if s ≤ 567487664193 then (if s ≤ 567487502369 then 0 else (if s ≤ 567487629345 then 1 else (if s ≤ 567487662113 then (if s ≤ 567487662112 then 3 else 2) else 2))) else (if s ≤ 567487701025 then (if s ≤ 567487693857 then (if s ≤ 567487668289 then 2 else (if s ≤ 567487693856 then 4 else 3)) else 3) else (if s ≤ 567489804321 then (if s ≤ 567489770562 then 2 else (if s ≤ 567489803329 then 3 else 4)) else (if s ≤ 601847238721 then (if s ≤ 601846190146 then 3 else 4) else (if s ≤ 636205928513 then 3 else 4))))))
def tally_5_7_found : Nat → Bool := bucketFound packed_5_7_blocks tally_5_7_bucket
end Erdos151.Order67.RankTwelveSupport
