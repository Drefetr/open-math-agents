import order67_lean.master.CensusSplit
import order67_lean.master.Level01Data
import order67_lean.master.Level02Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

def seg_02_0_0 : Seg := { chunks := [0x2100000300003], cnt := 5, acc := 0x8 }
def segs_02_0 : List Seg := [seg_02_0_0]

def splits_02 : List (List Seg) := [segs_02_0]

end Erdos151.Order67.Master.Region14
