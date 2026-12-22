import Order67ThirteenHighTwelveMenuLookup
import Order67ThirteenHighTwelvePacked5Core8

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def tally_5_8_menu : List MenuRow := [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩]
theorem tally_5_8_menu_complete : completeMenu 5 13190404 tally_5_8_menu := by decide +kernel
def tally_5_8_bucket (s : Nat) : Nat := (if s ≤ 670561472642 then (if s ≤ 670291988611 then (if s ≤ 670291857538 then 0 else (if s ≤ 670291988545 then (if s ≤ 670291857539 then 1 else (if s ≤ 670291923073 then 1 else 0)) else (if s ≤ 670291988609 then 0 else (if s ≤ 670291988610 then 0 else 1)))) else (if s ≤ 670560292929 then (if s ≤ 670325543042 then 1 else (if s ≤ 670426075201 then 1 else (if s ≤ 670426206273 then 1 else 0))) else (if s ≤ 670560424066 then 0 else 1))) else (if s ≤ 673513083010 then (if s ≤ 672439472257 then (if s ≤ 671365730434 then (if s ≤ 670564618305 then 1 else 2) else 2) else (if s ≤ 673513082946 then 2 else (if s ≤ 673513083008 then 3 else 2))) else (if s ≤ 673513218180 then (if s ≤ 673513214081 then (if s ≤ 673513083012 then 3 else (if s ≤ 673513214080 then 3 else 2)) else 3) else (if s ≤ 673781649538 then (if s ≤ 673781649536 then 3 else (if s ≤ 673781649537 then 2 else 3)) else 3))))
def tally_5_8_found : Nat → Bool := bucketFound packed_5_8_blocks tally_5_8_bucket
end Erdos151.Order67.RankTwelveSupport
