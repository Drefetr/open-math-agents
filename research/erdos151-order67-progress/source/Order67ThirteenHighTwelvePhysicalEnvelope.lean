import Order67ThirteenHighTwelvePositiveActualRow

/-! Combine a true grade envelope with a physical terminal's high, retained-low and low-side excesses. -/
namespace Erdos151.Order67.RankTwelveMask
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open RankElevenLowIncidence (retained)
open scoped Classical

theorem physical_envelope_budget {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (e : Endpoint G H I) (B : Fin 67 → ℕ)
    (hB : ∀ j ∈ H, 5 ≤ B j ∧ bareDegree G j ≤ B j)
    (hf : 5*e.J.card ≤ e.floor) {i : Fin 67} (hi : i ∈ H) (hout : i ∉ e.J)
    {r : ℕ} (hr : r ≤ (retained G H e.J i).card) :
    let S := e.J ∩ H
    let U := (H \ e.J).erase i
    let R := retained G H e.J i
    let d := bareContacts G S
    (e.floor - 5*e.J.card) + (∑ j ∈ H, (d j-2)) + (r-(2-d i)) +
      (∑ j ∈ U, (bareContacts G R j-(2-d j))) + e.lowExcess ≤ ∑ j ∈ S, (B j-5) := by
  intro S U R d
  have hGrade := sum_le_sum (s := S) (fun j hj =>
    show bareDegree G j ≤ 5 + (B j-5) from by
      have := hB j (mem_inter.mp hj).2
      omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hGrade
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + S.card = e.J.card at hPart
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ j ∈ S, bareDegree G j at hRaw
  have hZero : ∑ j ∈ S, (d j - 2) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hem : S.filter (Bare G j) = ∅ := eq_empty_iff_forall_notMem.mpr (fun k hk =>
      e.independent (mem_inter.mp hj).1 (mem_inter.mp (mem_filter.mp hk).1).1
        (mem_filter.mp hk).2.1.ne (mem_filter.mp hk).2.1)
    simp [d,bareContacts,hem]
  have hSet : H \ S = H \ e.J := by ext j; simp [S]
  have hEx := sum_sdiff (f := fun j => d j-2) (inter_subset_right : S ⊆ H)
  rw [hZero,add_zero,hSet,← sum_erase_add (H \ e.J) (fun j => d j-2) (mem_sdiff.mpr ⟨hi,hout⟩)] at hEx
  change (∑ j ∈ U, (d j-2)) + (d i-2) = (∑ j ∈ H, (d j-2)) at hEx
  have hPay := physical_probe_budget ctx e hi hout hr
  change e.floor + (d i+r-2) + (∑ j ∈ U, (d j-2)) +
    (∑ j ∈ U, (bareContacts G R j-(2-d j))) + e.lowExcess ≤ e.raw at hPay
  omega

theorem physical_center_residual (a steps d : ℕ) :
    (a-steps-d)-(2-d) = a-steps-max 2 d := by omega

#print axioms physical_envelope_budget
#print axioms physical_center_residual
end Erdos151.Order67.RankTwelveMask
