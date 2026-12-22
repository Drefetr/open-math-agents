import order67_lean.master.CensusCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 400000000

namespace Erdos151.Order67.Master.Region14

/-- Packed representatives of order 5 (16 bits per row, 14 rows). -/
def childList04 : List Nat := [
  0x300030003001d001e,
  0xd00130013000d001e,
  ]

def certs04 : List (Prod (List Nat) Nat) := [
  ([
   0x43201000130000e000000000043210000130000d0000000000432100000300003,
   ], 15),
  ]

end Erdos151.Order67.Master.Region14
