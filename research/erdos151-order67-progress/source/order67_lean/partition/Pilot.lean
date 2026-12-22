import order67_lean.partition.Transfer

namespace Erdos151.Order67.Partition

def charge (t : Table) (l : Label) :=
  (((removals t).filter fun c => c.label == l).map fun c => population c.item.mask 128).sum

namespace Transfer

def floor132 : Label := ⟨"","Floor132"⟩
def mixed : Label := ⟨"","Mixed"⟩
def pureCase : Label := ⟨"","Pure"⟩
def saturated : Label := ⟨"","Saturated"⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem totals :
    charge table floor132 = 112 ∧ charge table mixed = 2 ∧
    charge table pureCase = 37 ∧ charge table saturated = 11 := by decide +kernel

theorem only_four (l : Label) (hl : l ∈ labels table) :
    l = floor132 ∨ l = mixed ∨ l = pureCase ∨ l = saturated := by
  have h : (labels table).all (fun c =>
    c == floor132 || c == mixed || c == pureCase || c == saturated) = true := by decide +kernel
  simpa only [Bool.or_eq_true, beq_iff_eq, or_assoc] using List.all_eq_true.mp h l hl

theorem once {k : Key} {x : Nat} (h : Contains (inputs table) k x) :
    (removals table).countP (assigned k x) = 1 :=
  verified.toClosed.once h

theorem exclude {G : Type} {eligible : G → Prop} {realizes : G → Key → Nat → Prop}
    (bridge : Bridge table eligible realizes)
    (floorProof : Obligation table realizes floor132)
    (mixedProof : Obligation table realizes mixed)
    (pureProof : Obligation table realizes pureCase)
    (saturatedProof : Obligation table realizes saturated) :
    ∀ g, ¬ eligible g := by
  apply verified.toClosed.exclude bridge
  intro l hl
  rcases only_four l hl with rfl | rfl | rfl | rfl
  · exact floorProof
  · exact mixedProof
  · exact pureProof
  · exact saturatedProof

end Transfer
end Erdos151.Order67.Partition
