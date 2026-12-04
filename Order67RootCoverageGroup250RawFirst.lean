import Order67RootCoverageGroup250Raw

/-! Kernel checks for the first four topology-250 representatives. -/
namespace Erdos151.Order67

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem group250RawCheck0 : Group250RawChecks 0 :=
  ⟨by decide +kernel, by decide, by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem group250RawCheck1 : Group250RawChecks 1 :=
  ⟨by decide +kernel, by decide, by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem group250RawCheck2 : Group250RawChecks 2 :=
  ⟨by decide +kernel, by decide, by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem group250RawCheck3 : Group250RawChecks 3 :=
  ⟨by decide +kernel, by decide, by decide +kernel⟩

end Erdos151.Order67
