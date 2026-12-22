import order67_lean.master.CensusCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 400000000

namespace Erdos151.Order67.Master.Region14

/-- Packed representatives of order 4 (16 bits per row, 14 rows). -/
def childList03 : List Nat := [
  0x30003000d000e,
  ]

def certs03 : List (Prod (List Nat) Nat) := [
  ([
   0x12400007000000000003102000030000600000000000312000003000050000000000032100000300003,
   ], 20),
  ]

end Erdos151.Order67.Master.Region14
