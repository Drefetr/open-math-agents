import Order67ThirteenHighTenNineExcess
import Order67ThirteenHighTenNineMissing
import Order67ThirteenHighTenGeneralSlack

/-! A third ordinary contact cannot also be a third bare contact. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x : Fin 67}

theorem NineRow.slot_sum (r : NineRow G H J x) (hH : H.card=13)
    (mark : ∀ v∈J \ H, ∃ y∈H,G.Adj v y)
    (score : (∑ v∈J∩H,bareDegree G v)=44) :
    (∑ a∈J∩H,spokes G H a)+(∑ a∈J∩H,slotLoss G H J a)≤20+
      (∑ i∈J \ H,(matesAt G H J i).card)+2*(∑ u∈lows H \ J,(ordinaryContacts G J u-2)) := by
  let O := lows H \ J
  let m := fun v => (matesAt G H J v).card
  have hc (a) (aj : a∈J∩H) : m a+slotLoss G H J a≤4 := by
    have := r.mate_bound (mem_inter.mp aj).1
    rw [card_erase_of_mem aj,r.width] at this
    unfold slotLoss m
    omega
  have high := sum_le_sum hc
  rw [sum_add_distrib,sum_const,smul_eq_mul,r.width] at high
  have split := sum_sdiff (f:=m) (show J∩H⊆J from inter_subset_left)
  rw [sdiff_inter_self_left] at split
  have pt (u) (hu : u∈O) : bareContacts G (J∩H) u≤
      (J.bipartiteBelow (MateAt G H J) u).card+2*(ordinaryContacts G J u-2) := by
    have := r.no_excess score u hu
    have := r.mate_column hu
    omega
  have col := sum_le_sum pt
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
  change (∑ a∈J∩H,spokes G H a)≤(∑ b∈J,m b)+2*(∑ u∈lows H \ J,(ordinaryContacts G J u-2)) at col
  unfold m at *
  omega

#print axioms NineRow.slot_sum
end Erdos151.Order67.TenSlack
