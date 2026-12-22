import order67_lean.master.SmallCensusTenData
import order67_lean.master.SmallCensusTenLogic

/-! Discharge the 882-matrix ten-link census. -/
namespace Erdos151.Order67.Master

theorem ten_census : LowerDensity.Ten.Census := ten_from_tree ten_checked_tree

end Erdos151.Order67.Master
