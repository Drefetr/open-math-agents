import Order67G11TwentyThreeTablesData
import Order67G11TriangleTwelveCoverage
import Order67G11LargeRows
import Order67G11CoreSizeTwentyOne
import Order67G11SeventeenCeiling
import Order67G11OfferPrice

/-! Use the order-57 and order-58 gains on the colourable branch.
The noncolourable branch uses twenty-one active vertices in one core. -/
namespace Erdos151.Order67.G11.TwentyThree
open Finset SimpleGraph Generalisation12.Luna RootedColoring G11Core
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
  · exact checkColourAt_sound (TriangleTwelve.twelve_covered hs) G h4 cap hH hD hj row.1 good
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

theorem table23_8_sound : table23_8.Sound 23 13 8 :=
  pool_checked_table_sound empty_table_sound checked23_8

theorem table23_9_sound : table23_9.Sound 23 13 9 :=
  pool_checked_table_sound table23_8_sound checked23_9

theorem table23_10_sound : table23_10.Sound 23 13 10 :=
  pool_checked_table_sound table23_9_sound checked23_10

theorem table23_11_sound : table23_11.Sound 23 13 11 :=
  pool_checked_table_sound table23_10_sound checked23_11

private theorem previous {K : Nat} (hk : K ≤ 23) : table23_11.Sound K 13 11 := by
  intro V _ _ L _ _ h4 cap hH hD
  exact table23_11_sound L h4 cap (hH.trans hk) hD

theorem table23_sound : table23.Sound 23 13 12 :=
  pool_checked_table_sound (previous (by decide : 23 ≤ 23)) checked23

theorem table22_sound : table22.Sound 22 13 12 :=
  pool_checked_table_sound (previous (by decide : 22 ≤ 23)) checked22

theorem table21_sound : table21.Sound 21 13 12 :=
  pool_checked_table_sound (previous (by decide : 21 ≤ 23)) checked21

theorem table20_sound : table20.Sound 20 13 12 :=
  pool_checked_table_sound (previous (by decide : 20 ≤ 23)) checked20

theorem table19_sound : table19.Sound 19 13 12 :=
  pool_checked_table_sound (previous (by decide : 19 ≤ 23)) checked19

theorem table18_sound : table18.Sound 18 13 12 :=
  pool_checked_table_sound (previous (by decide : 18 ≤ 23)) checked18

theorem table17_sound : table17.Sound 17 13 12 :=
  pool_checked_table_sound (previous (by decide : 17 ≤ 23)) checked17

theorem table16_sound : table16.Sound 16 13 12 :=
  pool_checked_table_sound (previous (by decide : 16 ≤ 23)) checked16

theorem table15_sound : table15.Sound 15 13 12 :=
  pool_checked_table_sound (previous (by decide : 15 ≤ 23)) checked15

theorem table14_sound : table14.Sound 14 13 12 :=
  pool_checked_table_sound (previous (by decide : 14 ≤ 23)) checked14

theorem table13_sound : table13.Sound 13 13 12 :=
  pool_checked_table_sound (previous (by decide : 13 ≤ 23)) checked13

private theorem short_sound {K : Nat} {T : Table}
    (hk : K ≤ 17) (prev : T.Sound K 13 12) (stop : (short T).stop = 60)
    (eq : (List.range 60).all (fun n => decide ((short T).price n = T.price n)) = true) :
    (short T).Sound K 13 12 := by
  intro V _ _ L _ _ h4 cap hc hb
  have no := (Seventeen.closed12_sound L h4 cap (hc.trans hk) hb).1
  change (!true || decide (Fintype.card V < 60)) = true at no
  simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq] at no
  refine ⟨?_,?_⟩
  · rw [Table.supports,stop,decide_eq_true no,Bool.or_true]
  · rw [of_decide_eq_true (List.all_eq_true.mp eq _ (List.mem_range.mpr no))]
    exact (prev L h4 cap hc hb).2

theorem priced : Priced childTable 23 13 13 33 := by
  intro b t
  unfold childTable
  generalize hu : t + (if 6 ≤ b then 1 else 0) = u
  rcases u with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · exact ⟨rfl,23,by omega,table23_sound⟩
  · exact ⟨rfl,22,by omega,table22_sound⟩
  · exact ⟨rfl,21,by omega,table21_sound⟩
  · exact ⟨rfl,20,by omega,table20_sound⟩
  · exact ⟨rfl,19,by omega,table19_sound⟩
  · exact ⟨rfl,18,by omega,table18_sound⟩
  · exact ⟨rfl,17,by omega,short_sound (by decide) table17_sound rfl (by decide +kernel)⟩
  · exact ⟨rfl,16,by omega,short_sound (by decide) table16_sound rfl (by decide +kernel)⟩
  · exact ⟨rfl,15,by omega,short_sound (by decide) table15_sound rfl (by decide +kernel)⟩
  · exact ⟨rfl,14,by omega,short_sound (by decide) table14_sound rfl (by decide +kernel)⟩
  · exact ⟨rfl,13,by omega,short_sound (by decide) table13_sound rfl (by decide +kernel)⟩

theorem child_stop (b t : Nat) : (childTable b t).stop =
    if 6 ≤ t+(if 6 ≤ b then 1 else 0) then 60
    else if 3 ≤ t+(if 6 ≤ b then 1 else 0) then 62 else 63 := by
  unfold childTable
  generalize hu : t + (if 6 ≤ b then 1 else 0) = u
  rcases u with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl

theorem child_closed (b t : Nat) : (childTable b t).closed = true := by
  unfold childTable
  generalize hu : t + (if 6 ≤ b then 1 else 0) = u
  rcases u with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl

open G12 in
theorem small_child (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ 23) (v : Fin 67) :
    66-G.degree v+(X v).I.card < (childTable (bareDegree G v) (highBareContacts G v)).stop := by
  have hb (x : Fin 67) : bareDegree G x ≤ 13 := by
    have hd : G.degree x ≤ 13 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 x)
    have := original_partition G x
    omega
  have ok := (selected_price G X priced h4 hc hb v).1
  simpa only [Table.supports,child_closed,Bool.not_true,Bool.false_or,decide_eq_true_eq] using ok

#print axioms priced
#print axioms small_child
end Erdos151.Order67.G11.TwentyThree
