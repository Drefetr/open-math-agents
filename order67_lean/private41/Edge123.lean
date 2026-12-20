import order67_lean.private41.Transport
import order67_lean.private41.Collision

/-! A direct edge bound which does not need the full private table. -/
namespace Erdos151.Order67.Private41
open Reduction Exterior41

theorem noFive : Excludes 10 6 3 [(5,5)] :=
  fiveQuads FiveQuads.clash

theorem edge123_direct {G Q : Host} (h4 : K4Free G) (cap : Cap G)
    (h : 30 ≤ highCount G) (w : Witness G Q) (small : order Q ≤ 26) :
    edges Q ≤ 123 :=
  edge123_of_noFive h4 cap h noFive w small

end Erdos151.Order67.Private41
