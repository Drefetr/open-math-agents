import Order67ThirteenHighTwelveNoPEightMixedTwoPairs

/-! The only inactive center in the two-pair profile cannot fill its bare row. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_eight_two_pairs_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI0 : (noPEightIsolates G H).card = 0) (hM4 : (noPEightPairMembers G H).card = 4) : False := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let L := noPMixedLeaves G H
  have hXH : X ⊆ H := sdiff_subset
  have hX8 (x : Fin 67) (hx : x ∈ X) : spokes G H x ≠ 8 :=
    fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hXH hx,h⟩)
  have hShape (p : Fin 67) (hp : p ∈ X) (hPos : 0 < (L p).card) :
      (L p).card = 1 ∧ ∃ q ∈ X.erase p, (L q).card = 0 ∧ ¬ G.Adj p q ∧
        bareDegree G q = 9 ∧ spokes G H q = 7 := by
    obtain ⟨u,hu⟩ := card_pos.mp hPos
    obtain ⟨huU,hpu⟩ := mem_filter.mp hu
    obtain ⟨huH,hu8⟩ := mem_filter.mp huU
    obtain ⟨K⟩ := EightMixedProbe.exists_probe ctx hH hAlpha hP h8 huH hu8 (hXH hp) (hX8 p hp) hpu.1.symm
    exact K.two_pairs_forces_inactive_companion ctx hH hAlpha hP h8 huH hu8 (hXH hp) (hX8 p hp) (flipBare hpu) hM4
  have hBound (p : Fin 67) (hp : p ∈ X) : (L p).card ≤ 1 := by
    by_cases h : 0 < (L p).card
    · exact (hShape p hp h).1.le
    · omega
  obtain ⟨u,huH,hu8,p,hpH,hp8,hup⟩ := rank_twelve_no_p_eight_has_bare_mixed_edge ctx hH hAlpha hP h8
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have hpPos : 0 < (L p).card := card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,flipBare hup⟩⟩
  obtain ⟨_,z,hz,hz0,_,hzB,hzC⟩ := hShape p hpX hpPos
  have hzX := mem_of_mem_erase hz
  have hX5 : X.card = 5 := by
    have hSub : U ⊆ H := filter_subset _ _
    have hU8 : U.card = 8 := h8
    change (H \ U).card = 5
    rw [card_sdiff_of_subset hSub,hH,hU8]
  have hCount := no_p_eight_spoke_high_partition ctx hH hAlpha hP
  change U.card = (∑ x ∈ X, (L x).card) + _ + _ at hCount
  have hU8 : U.card = 8 := h8
  have hSum : (∑ x ∈ X.erase z, (L x).card) = 4 := by
    have hErase := sum_erase_add X (fun x => (L x).card) hzX
    omega
  have hFull (x : Fin 67) (hx : x ∈ X.erase z) : (L x).card = 1 := by
    have hLe : ∀ y ∈ X.erase z, (L y).card ≤ (fun _ => 1) y :=
      fun y hy => hBound y (mem_of_mem_erase hy)
    have hEq : (∑ y ∈ X.erase z, (L y).card) = ∑ _y ∈ X.erase z, (1 : ℕ) := by
      rw [hSum,sum_const,smul_eq_mul,card_erase_of_mem hzX,hX5]
    exact (sum_eq_sum_iff_of_le hLe).mp hEq x hx
  have hNo (y : Fin 67) (hyH : y ∈ H) (hzy : Bare G z y) : False := by
    by_cases hyU : y ∈ U
    · have h : y ∈ L z := mem_filter.mpr ⟨hyU,hzy⟩
      have hPos := card_pos.mpr ⟨y,h⟩
      omega
    · have hyX : y ∈ X := mem_sdiff.mpr ⟨hyH,hyU⟩
      have hy : y ∈ X.erase z := mem_erase.mpr ⟨hzy.1.ne.symm,hyX⟩
      obtain ⟨_,q,hq,hq0,hyq,_,_⟩ := hShape y hyX (by rw [hFull y hy]; decide)
      have hqX := mem_of_mem_erase hq
      have hqz : q = z := by
        by_contra hn
        exact Nat.zero_ne_one (hq0.symm.trans (hFull q (mem_erase.mpr ⟨hn,hqX⟩)))
      exact hyq (hqz.symm ▸ hzy.1.symm)
  have hZero : bareContacts G H z = 0 := card_eq_zero.mpr
    (filter_eq_empty_iff.mpr (fun y hy => hNo y hy))
  obtain ⟨hCut,hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) z
  rw [hRow] at hCut
  omega

#print axioms rank_twelve_no_p_eight_two_pairs_impossible
end Erdos151.Order67
