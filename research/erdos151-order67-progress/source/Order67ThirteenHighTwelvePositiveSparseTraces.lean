import Order67ThirteenHighTwelvePositivePacked

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem positive_sparse_trace_0 : positivePackedTrace 1 0 37191016277639168 [1] = true := by decide +kernel

theorem positive_sparse_trace_1 : positivePackedTrace 2 0 1162219258675200 [2] = true := by decide +kernel

theorem positive_sparse_trace_2 : positivePackedTrace 2 0 3414019072360448 [1,2] = true := by decide +kernel

theorem positive_sparse_trace_3 : positivePackedTrace 2 0 3484387816538112 [1,2] = true := by decide +kernel

theorem positive_sparse_trace_4 : positivePackedTrace 2 0 3486586839793664 [1,2] = true := by decide +kernel

theorem positive_sparse_trace_5 : positivePackedTrace 2 0 3486655559270400 [2] = true := by decide +kernel

theorem positive_sparse_trace_6 : positivePackedTrace 2 0 3486657706754048 [1,2] = true := by decide +kernel

theorem positive_sparse_trace_7 : positivePackedTrace 2 0 3486657773862912 [2] = true := by decide +kernel

theorem positive_sparse_trace_8 : positivePackedTrace 2 0 3486657775960064 [2] = true := by decide +kernel

theorem positive_sparse_trace_9 : positivePackedTrace 2 0 3486657776025600 [2] = true := by decide +kernel

#print axioms positive_sparse_trace_0
#print axioms positive_sparse_trace_1
#print axioms positive_sparse_trace_2
#print axioms positive_sparse_trace_3
#print axioms positive_sparse_trace_4
#print axioms positive_sparse_trace_5
#print axioms positive_sparse_trace_6
#print axioms positive_sparse_trace_7
#print axioms positive_sparse_trace_8
#print axioms positive_sparse_trace_9
end Erdos151.Order67.RankTwelveSupport
