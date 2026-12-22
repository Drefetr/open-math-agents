import Order67ThirteenHighTenEqualityColumnsBlock10Terra
import Order67ThirteenHighTenEqualityColumnsBlock11Terra
import Order67ThirteenHighTenEqualityColumnsBlock12Terra
import Order67ThirteenHighTenEqualityColumnsBlock13Terra
import Order67ThirteenHighTenEqualityColumnsBlock20Terra
import Order67ThirteenHighTenEqualityColumnsBlock21Terra
import Order67ThirteenHighTenEqualityColumnsBlock22Terra
import Order67ThirteenHighTenEqualityColumnsBlock23Terra

import Order67ThirteenHighTenExteriorGradeIncidenceTerra
namespace Erdos151.Order67.RankTenJoint.EqualityColumns

theorem selected_block_true {n s : Nat} (hn : n=1 ∨ n=2) (hs : s<4) :
    noColumnWitnessBlock n s=true := by
  have hs' : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
  rcases hn with rfl | rfl <;> rcases hs' with rfl | rfl | rfl | rfl
  · exact block_1_0
  · exact block_1_1
  · exact block_1_2
  · exact block_1_3
  · exact block_2_0
  · exact block_2_1
  · exact block_2_2
  · exact block_2_3

theorem column_witness_false {n c0 c1 c2 c f0 f1 f2 s : Nat}
    (hn : n=1 ∨ n=2) (hc0 : c0<9) (hc1 : c1<9) (hc2 : c2<9) (hc : c<9)
    (hf0 : f0<2) (hf1 : f1<2) (hf2 : f2<2) (hs : s<4) :
    columnWitness n c0 c1 c2 c f0 f1 f2 s=false := by
  have h0 := selected_block_true hn hs
  have h1 := List.all_eq_true.mp h0 c0 (List.mem_range.mpr hc0)
  have h2 := List.all_eq_true.mp h1 c1 (List.mem_range.mpr hc1)
  have h3 := List.all_eq_true.mp h2 c2 (List.mem_range.mpr hc2)
  have h4 := List.all_eq_true.mp h3 c (List.mem_range.mpr hc)
  have h5 := List.all_eq_true.mp h4 f0 (List.mem_range.mpr hf0)
  have h6 := List.all_eq_true.mp h5 f1 (List.mem_range.mpr hf1)
  have h7 := List.all_eq_true.mp h6 f2 (List.mem_range.mpr hf2)
  cases h : columnWitness n c0 c1 c2 c f0 f1 f2 s <;> simp_all

#print axioms selected_block_true
#print axioms column_witness_false
end Erdos151.Order67.RankTenJoint.EqualityColumns
