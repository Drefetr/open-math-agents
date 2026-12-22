import Order67ThirteenHighTwelveNoPMixedLeafSets
import Order67ThirteenHighTwelveNoPTenMixedNineSevenPureRound4

/-! The column bound from Generalisation 02. -/
namespace Erdos151.Order67.DiscardedSpokes
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H K C D Y : Finset (Fin 67)} {u p : Fin 67}

/-- Each column contains u. Every demanded high needs an additional slot.
No restriction on the order of K, number of marks, or size of D. -/
theorem column_capacity
    (hu : u ∈ K) (huY : u ∉ Y) (hYK : Y ⊆ K)
    (hD : ∀ l ∈ D, Bare G u l)
    (hHit : ∀ v ∈ Y, 0 < bareContacts G D v) :
    Y.card ≤ D.card + ∑ l ∈ D, (bareContacts G K l - 2) := by
  have hOne (v : Fin 67) (hv : v ∈ Y) : 1 ≤ bareContacts G D v := hHit v hv
  have hl := sum_le_sum hOne
  rw [sum_const, smul_eq_mul, mul_one, sum_bareContacts_comm] at hl
  have hEach (l : Fin 67) (hlD : l ∈ D) :
      bareContacts G Y l ≤ 1 + (bareContacts G K l - 2) := by
    have hs : insert u (Y.filter (Bare G l)) ⊆ K.filter (Bare G l) :=
      insert_subset (mem_filter.mpr ⟨hu,flipBare (hD l hlD)⟩) (filter_subset_filter _ hYK)
    have hn : u ∉ Y.filter (Bare G l) := fun h => huY (mem_filter.mp h).1
    have hc := card_le_card hs
    rw [card_insert_of_notMem hn] at hc
    change bareContacts G Y l + 1 ≤ bareContacts G K l at hc
    omega
  have hr := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hr
  exact hl.trans hr


#print axioms column_capacity
end Erdos151.Order67.DiscardedSpokes
