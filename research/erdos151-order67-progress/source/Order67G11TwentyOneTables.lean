import Order67G11TwentyOneTablesData
import Order67G11TriangleSevenCoverage
import Order67G11LargeRows
import Order67G11CoreSizeTwenty

/-! Use the order-26 and order-27 gains on the colourable branch.
The noncolourable branch uses twenty active vertices in one core. -/
namespace Erdos151.Order67.G11.TwentyOne
open Finset SimpleGraph Generalisation12.Luna RootedColoring G11Core
open scoped Classical

theorem pool_checked_table_sound {H D s : Nat} {p T : Table} {duals : List Dual}
    (prev : p.Sound H D (s-1)) (ok : poolCheckTable 20 p T H D s duals = true) :
    T.Sound H D s := by
  obtain ⟨hu,hj,hs,len⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  apply table_of_rows hj len
  intro i hi G h4 cap hH hD
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr hi)
  simp only [poolCheckRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at row
  by_cases good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c
  · exact checkColourAt_sound (TriangleSeven.seven_covered hs) G h4 cap hH hD hj row.1 good
  obtain ⟨Q,core⟩ := exists_critical G h4 good
  obtain ⟨v,_,high⟩ := core.large
  have hv := high.trans (core.degree_le v)
  have popsize : 20 ≤ (univ.filter fun w => 8 ≤ G.degree w - bareDegree G w).card := by
    refine core.twenty.trans (card_le_card ?_)
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,(core.positive w hw).trans (core.degree_le w)⟩
  have hd : G.degree v ≤ s := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  obtain ⟨pop,scan⟩ := row.2.resolve_left (by omega)
  exact large_checkTotal_sound pop (large_physical_bound G hs hu prev scan h4 cap hH hD popsize)

theorem table21_8_sound : table21_8.Sound 21 13 8 :=
  pool_checked_table_sound empty_table_sound checked21_8

theorem table21_9_sound : table21_9.Sound 21 13 9 :=
  pool_checked_table_sound table21_8_sound checked21_9

theorem table21_10_sound : table21_10.Sound 21 13 10 :=
  pool_checked_table_sound table21_9_sound checked21_10

theorem table21_11_sound : table21_11.Sound 21 13 11 :=
  pool_checked_table_sound table21_10_sound checked21_11

private theorem previous {K : Nat} (hk : K ≤ 21) : table21_11.Sound K 13 11 := by
  intro V _ _ L _ _ h4 cap hH hD
  exact table21_11_sound L h4 cap (hH.trans hk) hD

theorem table21_sound : table21.Sound 21 13 12 :=
  pool_checked_table_sound (previous (by decide : 21 ≤ 21)) checked21

#print axioms table21_sound

theorem table20_sound : table20.Sound 20 13 12 :=
  pool_checked_table_sound (previous (by decide : 20 ≤ 21)) checked20

#print axioms table20_sound

theorem table19_sound : table19.Sound 19 13 12 :=
  pool_checked_table_sound (previous (by decide : 19 ≤ 21)) checked19

#print axioms table19_sound

theorem table18_sound : table18.Sound 18 13 12 :=
  pool_checked_table_sound (previous (by decide : 18 ≤ 21)) checked18

#print axioms table18_sound

theorem table17_sound : table17.Sound 17 13 12 :=
  pool_checked_table_sound (previous (by decide : 17 ≤ 21)) checked17

#print axioms table17_sound

theorem table16_sound : table16.Sound 16 13 12 :=
  pool_checked_table_sound (previous (by decide : 16 ≤ 21)) checked16

#print axioms table16_sound

theorem table15_sound : table15.Sound 15 13 12 :=
  pool_checked_table_sound (previous (by decide : 15 ≤ 21)) checked15

#print axioms table15_sound

theorem table14_sound : table14.Sound 14 13 12 :=
  pool_checked_table_sound (previous (by decide : 14 ≤ 21)) checked14

#print axioms table14_sound

theorem table13_sound : table13.Sound 13 13 12 :=
  pool_checked_table_sound (previous (by decide : 13 ≤ 21)) checked13

#print axioms table13_sound

end Erdos151.Order67.G11.TwentyOne
