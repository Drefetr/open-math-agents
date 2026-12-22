import Order67FourFiveSeventeenTriangleFreeTwelveSearch

/-! Kernel replay of one exact five-row extension case. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SeventeenE20N1W3

private abbrev near := atlasLevel5Rows[1]?.getD #[]
private abbrev widths : List Nat := [4, 4, 5, 4, 4]
private abbrev buckets : List (List Nat) := [[99, 120, 135, 156], [263, 408, 624, 652], [904, 1122, 1157, 1285], [2104, 2115, 2608, 3138]]

private theorem coverage :
    residualRootOptionsBucketCoverage (seventeenTriangleFreeOutsideOptions triangleFreeTwelveRows20)
      widths (seventeenTriangleFreeOutsideSelected widths) buckets = true := by
  decide +kernel

private theorem bucket0 :
    seventeenTriangleFreeOutsideBucket triangleFreeTwelveRows20 near widths [99, 120, 135, 156] = false := by
  decide +kernel

private theorem bucket1 :
    seventeenTriangleFreeOutsideBucket triangleFreeTwelveRows20 near widths [263, 408, 624, 652] = false := by
  decide +kernel

private theorem bucket2 :
    seventeenTriangleFreeOutsideBucket triangleFreeTwelveRows20 near widths [904, 1122, 1157, 1285] = false := by
  decide +kernel

private theorem bucket3 :
    seventeenTriangleFreeOutsideBucket triangleFreeTwelveRows20 near widths [2104, 2115, 2608, 3138] = false := by
  decide +kernel

theorem excluded : seventeenTriangleFreeOutsideSearch triangleFreeTwelveRows20 near widths = false := by
  apply residual_root_selected_rows_excluded_by_buckets (buckets := buckets) coverage
  intro bucket h
  simp only [buckets, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact bucket0
  · exact bucket1
  · exact bucket2
  · exact bucket3

end SeventeenE20N1W3
end Erdos151.Order67
