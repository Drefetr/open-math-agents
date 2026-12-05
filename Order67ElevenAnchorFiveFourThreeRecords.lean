import Order67ElevenAnchorPrefixRecords
import Order67ElevenAnchorFiveFourThreeLocals

/-! The three candidate records for one five-vertex residue profile. -/

namespace Erdos151.Order67

def elevenFiveFourThreeRecords : List (List (Nat × Nat)) :=
  [[(1,27),(2,5),(2,6)] ++ List.replicate 8 (3,0),
   [(1,29),(2,3),(2,6)] ++ List.replicate 8 (3,0),
   [(1,30),(2,3),(2,5)] ++ List.replicate 8 (3,0)]

end Erdos151.Order67
