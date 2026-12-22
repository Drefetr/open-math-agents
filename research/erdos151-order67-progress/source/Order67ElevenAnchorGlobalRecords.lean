import Order67ElevenAnchorAnchorSortedTuples
import Order67ElevenAnchorGlobalCheck

/-! The finite global candidate list for one size sequence and residue shape. -/

namespace Erdos151.Order67

def elevenRecordAt (records : List (Nat × Nat)) (i : Fin 11) : Nat × Nat :=
  records[i.val]?.getD (0,0)

/-- Enumerate sorted anchor records and retain the global necessary checks. -/
def elevenGlobalRecordCandidates {z : Nat} (rows : Fin z → Nat) (edges : Nat)
    (sizes : List Nat) : List (List (Nat × Nat)) :=
  (elevenSortedAnchorRecords rows 0 sizes).filter fun records =>
    elevenGlobalCandidateCheck rows edges
      (fun k => (elevenRecordAt records k).1)
      (fun k => (elevenRecordAt records k).2)

end Erdos151.Order67
