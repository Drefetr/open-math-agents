import Order67ThirteenHighTenNineMateColumns
import Order67ThirteenHighTenGeneralSlack

/-! Each unit of slack supports at most three additional spokes. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x : Fin 67}

theorem NineRow.mate_sum (r : NineRow G H J x) (hH : H.card=13)
    (mark : ∀ v∈J \ H, ∃ y∈H,G.Adj v y) :
    64+(∑ a∈J∩H,spokes G H a)≤3*(∑ a∈J∩H,ordinaryContacts G (lows H) a) := by
  let O := lows H \ J
  let m := fun v => (matesAt G H J v).card
  have hc (a) (aj : a∈J∩H) : m a≤4 := by
    have := r.mate_bound (mem_inter.mp aj).1
    rw [card_erase_of_mem aj,r.width] at this
    exact this
  have high := sum_le_sum hc
  rw [sum_const,smul_eq_mul,r.width] at high
  have low := sum_le_sum (s:=J \ H) (fun b hb => r.low_mate_bound hb)
  rw [←mul_sum] at low
  change (∑ b∈J \ H,m b)≤_ at low
  have split := sum_sdiff (f:=m) (show J∩H⊆J from inter_subset_left)
  rw [sdiff_inter_self_left] at split
  have col := sum_le_sum (s:=O) (fun u hu => r.mate_column hu)
  rw [sum_add_distrib,←mul_sum,←sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at col
  have sw : (∑ u∈O,bareContacts G (J∩H) u)=∑ a∈J∩H,spokes G H a := by
    rw [sum_bareContacts_comm]
    refine sum_congr rfl ?_
    intro a aj
    unfold bareContacts spokes
    congr 1
    ext z
    simp only [O,mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,fun zj => r.ind (mem_inter.mp aj).1 zj h.2.1.ne h.2.1⟩,h.2⟩⟩
  rw [sw] at col
  change (∑ a∈J∩H,spokes G H a)≤(∑ b∈J,m b)+3*(∑ u∈lows H \ J,(ordinaryContacts G J u-2)) at col
  have loc := ordinary_local_of_maximum_independent r.ind (r.size.trans r.rank.symm)
  have slack := general_slack r.ctx hH loc r.size r.width mark
    (nine_three_no_private r.ctx r.rank r.cap r.xh r.xj r.keep r.ind r.size r.width)
  omega

#print axioms NineRow.mate_sum
end Erdos151.Order67.TenSlack
