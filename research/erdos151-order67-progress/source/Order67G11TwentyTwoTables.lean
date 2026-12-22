import Order67G11TwentyTwoTablesData
import Order67G11TriangleSevenCoverage
import Order67G11LargeRows
import Order67G11CoreSizeTwentyOne

/-! Use the order-26 and order-27 gains on the colourable branch.
The noncolourable branch uses twenty-one active vertices in one core. -/
namespace Erdos151.Order67.G11.TwentyTwo
open Finset SimpleGraph Generalisation12.Luna RootedColoring G11Core
open TwentyOne (poolCheckTable poolCheckRow)
open scoped Classical

theorem pool_checked_table_sound {H D s : Nat} {p T : Table} {duals : List Dual}
    (prev : p.Sound H D (s-1)) (ok : poolCheckTable 21 p T H D s duals = true) :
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
  have popsize : 21 ≤ (univ.filter fun w => 8 ≤ G.degree w - bareDegree G w).card := by
    refine core.twenty_one.trans (card_le_card ?_)
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,(core.positive w hw).trans (core.degree_le w)⟩
  have hd : G.degree v ≤ s := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  obtain ⟨pop,scan⟩ := row.2.resolve_left (by omega)
  exact large_checkTotal_sound pop (large_physical_bound G hs hu prev scan h4 cap hH hD popsize)

theorem table22_8_sound : table22_8.Sound 22 13 8 :=
  pool_checked_table_sound empty_table_sound checked22_8

theorem table22_9_sound : table22_9.Sound 22 13 9 :=
  pool_checked_table_sound table22_8_sound checked22_9

theorem table22_10_sound : table22_10.Sound 22 13 10 :=
  pool_checked_table_sound table22_9_sound checked22_10

theorem table22_11_sound : table22_11.Sound 22 13 11 :=
  pool_checked_table_sound table22_10_sound checked22_11

private theorem previous {K : Nat} (hk : K ≤ 22) : table22_11.Sound K 13 11 := by
  intro V _ _ L _ _ h4 cap hH hD
  exact table22_11_sound L h4 cap (hH.trans hk) hD

theorem table22_sound : table22.Sound 22 13 12 :=
  pool_checked_table_sound (previous (by decide : 22 ≤ 22)) checked22

#print axioms table22_sound

end Erdos151.Order67.G11.TwentyTwo
