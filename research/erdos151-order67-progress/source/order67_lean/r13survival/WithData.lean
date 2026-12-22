import order67_lean.r13survival.Small
import order67_lean.r13prices.Data
namespace Erdos151.Order67.R13
open Reduction Exterior41
theorem survival_filtered {G : Host} (h : K4Free G)
    (c : Certificate filteredRows) : Survival G filteredRows rates :=
  survival_of_certificate h c rates_positive
#print axioms survival_filtered
end Erdos151.Order67.R13
