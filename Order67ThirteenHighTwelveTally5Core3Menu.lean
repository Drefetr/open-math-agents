import Order67ThirteenHighTwelveMenuLookup
import Order67ThirteenHighTwelvePacked5Core3

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def tally_5_3_menu : List MenuRow := [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
theorem tally_5_3_menu_complete : completeMenu 5 8915072 tally_5_3_menu := by decide +kernel
def tally_5_3_bucket (s : Nat) : Nat := (if s ≤ 670568980610 then (if s ≤ 567489703044 then (if s ≤ 567383560322 then 0 else (if s ≤ 567385589826 then (if s ≤ 567383695490 then 0 else 1) else (if s ≤ 567385657410 then 1 else (if s ≤ 567385792578 then 1 else 0)))) else (if s ≤ 670392656004 then (if s ≤ 567489770562 then (if s ≤ 567489768578 then 0 else 1) else 0) else (if s ≤ 670459629698 then 1 else (if s ≤ 670459764866 then 1 else (if s ≤ 670568915076 then 0 else 1))))) else (if s ≤ 739179241538 then (if s ≤ 739111995458 then (if s ≤ 673513083012 then 2 else (if s ≤ 673513218180 then 2 else (if s ≤ 673790042244 then 2 else 1))) else (if s ≤ 739112132738 then 1 else 2)) else (if s ≤ 742232694914 then (if s ≤ 739288457282 then (if s ≤ 739288391810 then 1 else 2) else 2) else (if s ≤ 744379975746 then (if s ≤ 742509518978 then 2 else 3) else 3))))
def tally_5_3_found : Nat → Bool := bucketFound packed_5_3_blocks tally_5_3_bucket
end Erdos151.Order67.RankTwelveSupport
