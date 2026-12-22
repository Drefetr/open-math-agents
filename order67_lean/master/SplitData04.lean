import order67_lean.master.CensusSplit
import order67_lean.master.Level03Data
import order67_lean.master.Level04Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

def seg_04_0_0 : Seg := { chunks := [0x43201000130000e000000000043210000130000d0000000000432100000300003], cnt := 15, acc := 0x6008 }
def segs_04_0 : List Seg := [seg_04_0_0]

def splits_04 : List (List Seg) := [segs_04_0]

end Erdos151.Order67.Master.Region14
