import Order67ThirteenHighTwelveNoPSevenCone
import Order67ThirteenHighTwelveNoPLargeConeBudget

/-! A mixed probe with seven marks selects five or six and has one unit of additional slack. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
structure SevenMixedProbe (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (u p : Fin 67) where
  anchors : Finset (Fin 67)
  indep : G.IsIndepSet anchors
  card : anchors.card = 12
  width : (anchors ∩ H).card = 7
  center_selected : p ∈ anchors
  root_omitted : u ∉ anchors
  retained : bareContacts G (anchors \ H) u = 5
  count_upper : (anchors ∩ H.filter (fun x => spokes G H x = 8)).card ≤ 6
  budget :
    let U := H.filter (fun x => spokes G H x = 8)
    9 + (∑ x ∈ anchors ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H anchors u +
      (∑ y ∈ (H \ anchors).erase u, (2 - bareContacts G (anchors ∩ H) y - if y ∈ U then 1 else 0)) ≤
        2 * (anchors ∩ U).card

namespace SevenMixedProbe

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}

open Classical in
theorem exists_probe
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun x => spokes G H x = 8).card = 7)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : G.Adj u p) : Nonempty (SevenMixedProbe G H u p) := by
  let U := H.filter fun x => spokes G H x = 8
  have hMiss (l : Fin 67) (hl : l ∈ (lows H).filter (Bare G u)) : ¬ G.Adj p l :=
    fun h => (mem_filter.mp hl).2.2 ⟨p,hup.symm,h⟩
  obtain ⟨J,hJ,hJ12,_,hpJ,hJ7,hRet⟩ := rank_twelve_no_p_seven_cone_terminal ctx hH hAlpha hP h7 huH hu8 hpH hMiss
  have hSub : insert p (J ∩ U) ⊆ J ∩ H := insert_subset (mem_inter.mpr ⟨hpJ,hpH⟩)
    (inter_subset_inter_left (show U ⊆ H from filter_subset _ _))
  have hNot : p ∉ J ∩ U := fun h => hp8 (mem_filter.mp (mem_inter.mp h).2).2
  have hC := card_le_card hSub
  rw [card_insert_of_notMem hNot,hJ7] at hC
  have hBudget := rank_twelve_no_p_large_cone_terminal_budget ctx hH hAlpha hP huH hu8 hJ hJ12 hRet
  change U.card + 2 + (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
    (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - if y ∈ U then 1 else 0)) ≤ 2 * (J ∩ U).card at hBudget
  rw [show U.card = 7 from h7] at hBudget
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  exact ⟨⟨J,hJ,hJ12,hJ7,hpJ,huJ,hRet,by change (J ∩ U).card ≤ 6; omega,hBudget⟩⟩

open Classical in
theorem center_spokes_at_least_four (K : SevenMixedProbe G H u p) (hpH : p ∈ H) :
    4 ≤ spokes G H p := by
  have hP := single_le_sum (s := K.anchors ∩ H) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _)
    (mem_inter.mpr ⟨K.center_selected,hpH⟩)
  have hBudget := K.budget
  dsimp only at hBudget
  have hK := K.count_upper
  omega

open Classical in
theorem mark_count (K : SevenMixedProbe G H u p) :
    let U := H.filter fun x => spokes G H x = 8
    (K.anchors ∩ U).card = 5 ∨ (K.anchors ∩ U).card = 6 := by
  intro U
  have h := K.budget
  dsimp only at h
  change 9 + _ + _ + _ ≤ 2 * (K.anchors ∩ U).card at h
  have hCap : (K.anchors ∩ U).card ≤ 6 := K.count_upper
  omega

#print axioms mark_count
#print axioms exists_probe
#print axioms center_spokes_at_least_four
end SevenMixedProbe
end Erdos151.Order67
