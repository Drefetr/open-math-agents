import Order67ThirteenHighElevenActualLowIncidence
import Order67ThirteenHighOrdinaryProbeFloors
import Order67ThirteenHighTwelveFiveMarksTwoTens

/-! Physical low masks for signed positive-mark certificates. Each endpoint keeps its own support. -/
namespace Erdos151.Order67.RankTwelveMask
open Finset SimpleGraph
open RankElevenLowIncidence (retained highMask)
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (lows)
open ManyHigh (bareRow)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {I H : Finset (Fin 67)}

theorem support_mask_card {S : Finset (Fin 67)} (hS : S ⊆ H) (l : Fin 67) :
    (highMask G H l ∩ S).card = bareContacts G S l := by
  apply congrArg card
  ext z
  simp only [highMask,bareContacts,mem_filter,mem_inter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hS h.1,h.2⟩,h.1⟩⟩

theorem common_support_low_excess (e : Endpoint G H I) {S : Finset (Fin 67)} (hS : S ⊆ e.J ∩ H) :
    (∑ l ∈ lows H, ((highMask G H l ∩ S).card - 2)) ≤ e.lowExcess := by
  let L := lows H
  let f (l : Fin 67) := (highMask G H l ∩ S).card - 2
  have hz : ∑ l ∈ L ∩ e.J, f l = 0 := by
    apply sum_eq_zero
    intro l hl
    have hem : S.filter (Bare G l) = ∅ := eq_empty_iff_forall_notMem.mpr (fun z hz =>
      e.independent (mem_inter.mp hl).2 (mem_inter.mp (hS (mem_filter.mp hz).1)).1
        (mem_filter.mp hz).2.1.ne (mem_filter.mp hz).2.1)
    simp [f,support_mask_card (hS.trans inter_subset_right),bareContacts,hem]
  have he : (L \ e.J) ∪ (L ∩ e.J) = L := by ext l; simp; tauto
  have hd : Disjoint (L \ e.J) (L ∩ e.J) := disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp ha).2 (mem_inter.mp hb).2)
  change (∑ l ∈ L, f l) ≤ _
  rw [← he,sum_union hd,hz,add_zero]
  apply sum_le_sum
  intro l _
  dsimp [f]
  rw [support_mask_card (hS.trans inter_subset_right)]
  exact Nat.sub_le_sub_right (card_le_card (filter_subset_filter _ (hS.trans inter_subset_left))) 2

theorem physical_probe_budget (ctx : ManyHigh.Context G H) (e : Endpoint G H I)
    {i : Fin 67} (hi : i ∈ H) (hOut : i ∉ e.J) {r : ℕ} (hr : r ≤ (retained G H e.J i).card) :
    let S := e.J ∩ H
    let R := retained G H e.J i
    let U := (H \ e.J).erase i
    let d := bareContacts G S
    e.floor + (d i + r - 2) + (∑ j ∈ U, (d j - 2)) +
      (∑ j ∈ U, (bareContacts G R j - (2-d j))) + e.lowExcess ≤ e.raw := by
  intro S R U d
  have hR : R ⊆ e.J \ H := filter_subset _ _
  have hPair (j : Fin 67) : d j + bareContacts G R j ≤ e.totalContacts j := by
    have hLow := card_le_card (filter_subset_filter (Bare G j) hR)
    have hCut := bareContacts_partition (G := G) (I := e.J) (H := H) j
    change bareContacts G R j ≤ bareContacts G (e.J \ H) j at hLow
    change bareContacts G (e.J \ H) j + d j = e.totalContacts j at hCut
    omega
  have hRoot := bareContacts_partition (G := G) (I := e.J) (H := H) i
  change (retained G H e.J i).card + d i = e.totalContacts i at hRoot
  have hPay := sum_le_sum (s := U) (fun j _ =>
    show (d j-2) + (bareContacts G R j - (2-d j)) ≤ e.totalContacts j-2 from by
      have := hPair j
      omega)
  rw [sum_add_distrib] at hPay
  have h := AfterIsolation.endpoint_high_set_raw_floor ctx e (H \ e.J) Subset.rfl
  rw [← sum_erase_add (H \ e.J) (fun j => e.totalContacts j-2) (mem_sdiff.mpr ⟨hi,hOut⟩)] at h
  change e.floor + ((∑ j ∈ U, (e.totalContacts j-2)) + (e.totalContacts i-2)) + e.lowExcess ≤ e.raw at h
  omega

#print axioms support_mask_card
#print axioms common_support_low_excess
#print axioms physical_probe_budget
end Erdos151.Order67.RankTwelveMask
