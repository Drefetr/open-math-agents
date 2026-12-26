import EdgeUnit178
import EdgeHalf178
import MarkedPayment

/-! Existence over the full host domain at (94,35,−20). No restriction
    to the support of any earlier profile is imposed. -/
namespace Erdos151.Cap21.Limit
open Erdos151.Adaptive.Trial

def JointWithEdgesAt178 (D : ℤ) : Prop :=
  ∃ (L : Profile) (tags : List Tag), jointWithEdges 178 D L tags

theorem edgeDenominators178 : JointWithEdgesAt178 1 ∧ JointWithEdgesAt178 2 :=
  ⟨⟨EdgeUnit178Hosts,EdgeUnit178Tags,EdgeUnit178Joint⟩,
   ⟨EdgeHalf178Hosts,EdgeHalf178Tags,EdgeHalf178Joint⟩⟩

theorem minimumEdgeDenominator178 : IsLeast {D : ℤ | JointWithEdgesAt178 D} 1 := by
  refine ⟨edgeDenominators178.1, ?_⟩
  rintro d ⟨L,tags,h⟩
  exact Int.add_one_le_of_lt h.1.2.1.1

private def sideData (L : Profile) (tags : List Tag) (i : Bool) : ℤ × ℤ :=
  let side := terminalSide L tags i
  (ws side (fun y => y.d), ws side (fun y => y.z 178))

/-- Both sides use the original degree and comparison functions. The
    edge reports contain X, terminal marked mass, L, required edges and
    twice the available edges, in numerator units throughout. -/
theorem edgeData178 :
    sideData EdgeUnit178Hosts EdgeUnit178Tags false = (2144,4) ∧
    sideData EdgeUnit178Hosts EdgeUnit178Tags true = (2146,6) ∧
    (jointEdges EdgeUnit178Hosts EdgeUnit178Tags).report = (0,458,226,331,2*331) ∧
    sideData EdgeHalf178Hosts EdgeHalf178Tags false = (4290,4) ∧
    sideData EdgeHalf178Hosts EdgeHalf178Tags true = (4288,20) ∧
    (jointEdges EdgeHalf178Hosts EdgeHalf178Tags).report = (4,906,448,667,2*667) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

/-- In both profiles there are no marked contacts from a deletion to
    an initially inactive vertex. The paid surplus is also zero. -/
theorem edgePayment178 :
    exteriorMarked EdgeUnit178Hosts = 0 ∧
    ws (withTags EdgeUnit178Hosts EdgeUnit178Tags) Sample.paid = 0 ∧
    exteriorMarked EdgeHalf178Hosts = 0 ∧
    ws (withTags EdgeHalf178Hosts EdgeHalf178Tags) Sample.paid = 0 := by
  decide +kernel

theorem newEdgeHosts178 :
    usesHosts EdgeUnit178Hosts pairs178 = false ∧
    usesHosts EdgeHalf178Hosts pairs178 = false := by decide +kernel

#print axioms edgeDenominators178
#print axioms minimumEdgeDenominator178
#print axioms edgeData178
#print axioms edgePayment178
#print axioms newEdgeHosts178
end Erdos151.Cap21.Limit
