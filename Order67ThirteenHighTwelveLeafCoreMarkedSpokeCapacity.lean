import Order67ThirteenHighTwelveLeafCoreMarkRow
import Order67ThirteenHighTwelveFiveMarksTwoTens

/-! The five retained lows of a mark miss an entire two-regular eight-vertex core. Its three
discarded spokes must then reach all eight vertices. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem eight_regular_half_full {G : SimpleGraph (Fin 67)} {F Q : Finset (Fin 67)}
    (hF : F.card=8) (hQ : Q.card=4) (hs : Q ⊆ F) (hi : G.IsIndepSet Q)
    (hD : ∀ z ∈ F, bareContacts G F z=2) :
    ∀ z ∈ F \ Q, bareContacts G Q z = 2 := by
  let O := F \ Q
  have hc : O.card = 4 := by change (F \ Q).card = 4; rw [card_sdiff_of_subset hs,hF,hQ]
  have hRow (z : Fin 67) (hz : z ∈ Q) : bareContacts G O z=2 := by
    have hZ : bareContacts G Q z = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun y hy =>
      hi hz (mem_filter.mp hy).1 (mem_filter.mp hy).2.1.ne (mem_filter.mp hy).2.1))
    have hh := bareContacts_partition (G := G) (I := F) (H := Q) z
    have hFQ : F ∩ Q = Q := inter_eq_right.mpr hs
    rw [hFQ,hZ,add_zero,hD z (hs hz)] at hh
    exact hh
  have hBound (z : Fin 67) (hz : z ∈ O) : bareContacts G Q z ≤ 2 :=
    (card_le_card (filter_subset_filter (Bare G z) hs)).trans_eq (hD z (mem_sdiff.mp hz).1)
  have hSum : (∑ z ∈ O,bareContacts G Q z) = ∑ _z ∈ O,(2 : ℕ) := by
    rw [sum_bareContacts_comm,sum_congr rfl hRow]
    simp [hQ,hc]
  exact (sum_eq_sum_iff_of_le hBound).mp hSum

theorem leaf_core_marked_spoke_capacity_impossible {G : SimpleGraph (Fin 67)} {H F : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (h : Conclusion G H) (hFH : F ⊆ H)
    (hF : F.card = 8) (hD : ∀ z ∈ F, bareContacts G F z = 2)
    (hPure : ∀ z ∈ F, ∀ l ∉ H, G.Adj z l → Bare G z l)
    {x : Fin 67} (hx : x ∈ H) (hx8 : spokes G H x = 8) (hxF : x ∉ F)
    (e : Endpoint G H (bareRow G x)) (hxJ : x ∉ e.J) (hn : e.J.card=11)
    (hRet : e.retainedLow x=5) (hRaw : e.raw=77) (hFour : (F ∩ e.J).card=4)
    (hPack : ∀ l ∈ lows H, Bare G x l → bareContacts G F l ≤ 2) : False := by
  let Q := F ∩ e.J
  let A := (lows H).filter (Bare G x)
  let D := A \ e.J
  have hAc : A.card = 8 := hx8
  have hInt : (A ∩ e.J).card = e.retainedLow x := by
    unfold Endpoint.retainedLow bareContacts
    congr 1
    ext z
    simp [A,lows,and_assoc,and_left_comm,and_comm]
  have hC := card_sdiff_add_card_inter A e.J
  have hDc : D.card = 3 := by change (A \ e.J).card=3; omega
  have hi : G.IsIndepSet Q := e.independent.mono (by intro z hz; exact (mem_inter.mp hz).2)
  have hFull := eight_regular_half_full hF hFour inter_subset_left hi hD
  have hTot : 5 ≤ e.totalContacts x := hRet ▸ (card_le_card
    (filter_subset_filter (Bare G x) (sdiff_subset : e.J \ H ⊆ e.J)))
  have hf : e.floor=74 := by simp [Endpoint.floor,hn]
  have hAvoid (z : Fin 67) (hz : z ∈ F) (l : Fin 67) (hlL : l ∉ H) (hlJ : l ∈ e.J)
      (hb : Bare G z l) : False := by
    by_cases hzJ : z ∈ e.J
    · exact e.independent hzJ hlJ hb.1.ne hb.1
    have hzQ : z ∈ F \ Q := mem_sdiff.mpr ⟨hz,fun hh => hzJ (mem_inter.mp hh).2⟩
    have hTwo : bareContacts G Q z = 2 := hFull z hzQ
    have hSub : Q ⊆ e.J ∩ H := fun y hy => mem_inter.mpr ⟨(mem_inter.mp hy).2,hFH (mem_inter.mp hy).1⟩
    have hLe : bareContacts G Q z ≤ bareContacts G (e.J ∩ H) z :=
      card_le_card (filter_subset_filter _ hSub)
    have hp : 0 < bareContacts G (e.J \ H) z := card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hlJ,hlL⟩,hb⟩⟩
    have hPart := bareContacts_partition (G := G) (I := e.J) (H := H) z
    change _+_ = e.totalContacts z at hPart
    have hne : x ≠ z := fun he => hxF (he ▸ hz)
    have hXZ : ({x,z} : Finset (Fin 67)) ⊆ H \ e.J :=
      insert_subset (mem_sdiff.mpr ⟨hx,hxJ⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hFH hz,hzJ⟩))
    have hPay := endpoint_high_set_raw_floor ctx e _ hXZ
    rw [sum_pair hne] at hPay
    omega
  have hHit (z : Fin 67) (hz : z ∈ F) : 1 ≤ bareContacts G D z := by
    obtain ⟨l,hl,hxb,hadj⟩ := (h.1 x hx hx8).2 z (hFH hz)
    have hlH := (mem_sdiff.mp hl).2
    have hb := hPure z hz l hlH hadj
    exact card_pos.mpr ⟨l,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hl,hxb⟩,fun hlJ => hAvoid z hz l hlH hlJ hb⟩,hb⟩⟩
  have hLo := sum_le_sum hHit
  rw [sum_const,smul_eq_mul,mul_one,sum_bareContacts_comm] at hLo
  have hUpper := sum_le_sum (s := D) (fun l hl => hPack l
    (mem_filter.mp (mem_sdiff.mp hl).1).1 (mem_filter.mp (mem_sdiff.mp hl).1).2)
  rw [sum_const,smul_eq_mul] at hUpper
  omega

#print axioms eight_regular_half_full
#print axioms leaf_core_marked_spoke_capacity_impossible
end Erdos151.Order67.AfterIsolation
