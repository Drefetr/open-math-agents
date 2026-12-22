import order67_lean.master.CensusSplit
import order67_lean.master.Level02Data
import order67_lean.master.Level03Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

def seg_03_0_0 : Seg := { chunks := [0x12400007000000000003102000030000600000000000312000003000050000000000032100000300003], cnt := 20, acc := 0xe8 }
def segs_03_0 : List Seg := [seg_03_0_0]

def splits_03 : List (List Seg) := [segs_03_0]

end Erdos151.Order67.Master.Region14
