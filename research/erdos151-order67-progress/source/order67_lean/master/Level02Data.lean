import order67_lean.master.CensusCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 400000000

namespace Erdos151.Order67.Master.Region14

/-- Packed representatives of order 3 (16 bits per row, 14 rows). -/
def childList02 : List Nat := [
  0x300050006,
  ]

def certs02 : List (Prod (List Nat) Nat) := [
  ([
   0x2100000300003,
   ], 5),
  ]

end Erdos151.Order67.Master.Region14
