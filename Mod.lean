import Order67ThirteenHighThirteenPSixFloor
import Order67ThirteenHighThirteenPSevenNoEdges
import Order67ThirteenHighThirteenPSevenOneEdge
import Order67ThirteenHighThirteenPSevenPathThree
import Order67ThirteenHighThirteenPSevenPathTwin
import Order67ThirteenHighThirteenPSevenPathGroups

/-!
# Check module for the six `(10,8)` high branch and seven-`P` edge exclusions

This module re-exports the verified floor and width results at `|P| = 6`, the
exclusion of an edgeless induced graph on seven `(10,8)` highs, the exclusion of
a single edge plus five isolates, and the structural reduction of the path-three
case to two `R,R` twin groups.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

#print axioms P_six_F_ge_34
#print axioms P_six_width_le_seven
#print axioms P_six_width_eq_six_or_seven
#print axioms P_seven_no_edges_impossible
#print axioms P_seven_one_edge_impossible
#print axioms path_isolate_dichotomy
#print axioms path_first_kind_impossible
#print axioms path_isolate_twin_unique
#print axioms path_twin_pair_RR
#print axioms path_twin_groups

end Erdos151.Order67.ThirteenHighThirteen
