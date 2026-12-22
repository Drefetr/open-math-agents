import order67_lean.master.CensusSplit
import order67_lean.master.Level04Data
import order67_lean.master.Level05Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

def seg_05_0_0 : Seg := { chunks := [0x5432100000300003], cnt := 5, acc := 0x8 }
def segs_05_0 : List Seg := [seg_05_0_0]

def seg_05_1_0 : Seg := { chunks := [0x543210000330001e001410000000002453100001300151003440001900141000000000425310000130015100244000150000000005341200002300013000000000543210000230000d002310000000005423100001300141001340000b0023100000000054321000013001410012400007], cnt := 47, acc := 0x42282880 }
def segs_05_1 : List Seg := [seg_05_1_0]

def splits_05 : List (List Seg) := [segs_05_0, segs_05_1]

end Erdos151.Order67.Master.Region14
