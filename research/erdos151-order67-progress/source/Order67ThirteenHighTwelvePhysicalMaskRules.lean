import Order67ThirteenHighTwelvePositivePrivateRows
import Order67ThirteenHighTwelveAfterIsolation

/-! Degree, marked-pair and retained-compatibility rules for the same physical low masks. -/
namespace Erdos151.Order67.RankTwelveMask
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open RankElevenLowIncidence (highMask retained actual_low_mask retained_mask_contains_root)
open RankTwelveCrossing (flipBare)
open AfterIsolation (highBarePrivateFiber)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {i l : Fin 67}

theorem physical_mask_degree (hi : i ∈ H) :
    ((lows H).filter fun z => i ∈ highMask G H z).card = spokes G H i := by
  apply congrArg card
  ext z
  simpa only [spokes,highMask,mem_filter,hi,true_and] using
    (and_congr_right (fun _ : z ∈ lows H => ⟨flipBare,flipBare⟩) :
      (z ∈ lows H ∧ Bare G z i) ↔ (z ∈ lows H ∧ Bare G i z))

theorem physical_singleton_fibre (hi : i ∈ H) :
    (lows H).filter (fun z => highMask G H z = {i}) = highBarePrivateFiber G H i := by
  ext z
  simp only [highBarePrivateFiber,mem_filter]
  refine and_congr_right fun _ => ⟨fun he => ?_,fun hp => ?_⟩
  · have hm : i ∈ highMask G H z := he ▸ mem_singleton_self i
    refine ⟨flipBare (mem_filter.mp hm).2,fun y hy hyb => ?_⟩
    have hyz : y ∈ highMask G H z := mem_filter.mpr ⟨hy,flipBare hyb⟩
    exact mem_singleton.mp (he ▸ hyz)
  · ext y
    simp only [highMask,mem_filter,mem_singleton]
    exact ⟨fun h => hp.2 y h.1 (flipBare h.2),fun h => h ▸ ⟨hi,flipBare hp.1⟩⟩

theorem physical_marked_pair (h : AfterIsolation.Conclusion G H) {u : Fin 67}
    (hu : u ∈ H) (h8 : spokes G H u = 8) (hi : i ∈ H)
    (hPure : ∀ z ∉ H, G.Adj i z → Bare G i z) :
    ∃ z ∈ lows H, u ∈ highMask G H z ∧ i ∈ highMask G H z := by
  obtain ⟨z,hz,huB,hiE⟩ := (h.1 u hu h8).2 i hi
  exact ⟨z,hz,mem_filter.mpr ⟨hu,flipBare huB⟩,
    mem_filter.mpr ⟨hi,flipBare (hPure z (mem_sdiff.mp hz).2 hiE)⟩⟩

theorem physical_retained_mask (ctx : ManyHigh.Context G H) (hJ : G.IsIndepSet J)
    (hi : i ∈ H) (hl : l ∈ retained G H J i) :
    let S := J ∩ H
    let U := (H \ J).erase i
    let R := retained G H J i
    let T := highMask G H l
    i ∈ T ∧ Disjoint T S ∧
      ((T.erase i).filter (fun j => 2 ≤ bareContacts G S j)).card ≤
      ∑ j ∈ U, (bareContacts G R j - (2-bareContacts G S j)) := by
  intro S U R T
  obtain ⟨hlJ,hlH⟩ := mem_sdiff.mp (mem_filter.mp hl).1
  have hd : Disjoint T S := (actual_low_mask ctx hlH).2.2 J hJ hlJ
  refine ⟨retained_mask_contains_root hi hl,hd,?_⟩
  let A := (T.erase i).filter (fun j => 2 ≤ bareContacts G S j)
  have hAU : A ⊆ U := by
    intro j hj
    obtain ⟨hne,ht⟩ := mem_erase.mp (mem_filter.mp hj).1
    have hjH := (mem_filter.mp ht).1
    exact mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hjH,fun hjJ => disjoint_left.mp hd ht (mem_inter.mpr ⟨hjJ,hjH⟩)⟩⟩
  have hOne (j : Fin 67) (hj : j ∈ A) :
      1 ≤ bareContacts G R j - (2-bareContacts G S j) := by
    have hTwo := (mem_filter.mp hj).2
    have hb := (mem_filter.mp (mem_erase.mp (mem_filter.mp hj).1).2).2
    have hPos : 0 < bareContacts G R j := card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,flipBare hb⟩⟩
    omega
  have hSum := sum_le_sum hOne
  rw [sum_const,smul_eq_mul,mul_one] at hSum
  exact hSum.trans (sum_le_sum_of_subset_of_nonneg hAU (fun _ _ _ => Nat.zero_le _))

#print axioms physical_mask_degree
#print axioms physical_singleton_fibre
#print axioms physical_marked_pair
#print axioms physical_retained_mask
end Erdos151.Order67.RankTwelveMask
