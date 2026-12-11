import Order67ThirteenHighTwelveNoPTenMixedAllCentersRound4
/-! Mixed terminals are raw-saturated and have no excess outside the marked leaf. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_terminal_saturated_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : G.Adj u p) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧
      J ∩ X = {p} ∧ (J ∩ U).card = 6 ∧ bareContacts G (J \ H) u = 5 ∧
      (∀ y ∈ (H \ J).erase u, (if y ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) y) ∧
      (∑ t ∈ J, bareDegree G t) = 88 ∧
      (∀ t ∈ J ∩ H, bareDegree G t = 9) ∧
      (∀ t, t ∉ J → t ≠ u → bareContacts G J t ≤ 2) := by
  intro U X
  obtain ⟨ J,hJ,hJ12,hJ7,hJX,hJ6,hRet,hp7,hCols⟩ :=
    rank_twelve_no_p_ten_mixed_probe ctx hH hAlpha hP h10 huH hu8 hpH hp8 hup
  have hupBare := rank_twelve_no_p_ten_mixed_bare ctx hH hAlpha hP h10 huH hu8 hpH hp8 hup
  have hpX : p ∈ X := mem_sdiff.mpr ⟨ hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have hpJX : p ∈ J ∩ X := hJX.symm ▸ mem_singleton_self p
  have hpJ := (mem_inter.mp hpJX).1
  have huJ : u ∉ J := fun huJ => hJ huJ hpJ hup.ne hup
  have hLowCard : (J \ H).card = 5 := by
    have hh := card_sdiff_add_card_inter J H
    omega
  have hHighCap (t : Fin 67) (ht : t ∈ J ∩ H) : bareDegree G t ≤ 9 := by
    have htH := (mem_inter.mp ht).2
    by_cases ht8 : spokes G H t = 8
    · have h18 := ctx.grade_add_spokes_le_eighteen (hAlpha ▸ (by decide : 12 ≤ 13)) htH
      have hNot : bareDegree G t ≠ 10 := by
        intro h
        have htP : t ∈ eightTenHighs G H := mem_filter.mpr ⟨ htH,ht8,h⟩
        simpa [hP] using htP
      omega
    · have htX : t ∈ X := mem_sdiff.mpr ⟨ htH,fun h => ht8 (mem_filter.mp h).2⟩
      exact (rank_twelve_no_p_ten_mixed_all_centers_round4 ctx hH hAlpha hP h10 t htX).2.1
  have hHighSum : (∑ t ∈ J ∩ H, bareDegree G t) ≤ 63 := by
    have hh := sum_le_sum hHighCap
    simpa [hJ7] using hh
  have hLowSum : (∑ t ∈ J \ H, bareDegree G t) ≤ 25 := by
    have hh := sum_le_sum (s := J \ H) (fun t ht => ctx.lowGrade t (mem_sdiff.mp ht).2)
    simpa [hLowCard] using hh
  have hRawPart := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRawPart
  have hRawUpper : (∑ t ∈ J, bareDegree G t) ≤ 88 := by omega
  have hpF : p ∈ (J ∩ H).filter (Bare G u) := mem_filter.mpr ⟨ mem_inter.mpr ⟨ hpJ,hpH⟩,hupBare⟩
  have hpPos : 1 ≤ bareContacts G (J ∩ H) u := card_pos.mpr ⟨ p,hpF⟩
  have hSplit := bareContacts_partition (G := G) (I := J) (H := H) u
  have hu6 : 6 ≤ bareContacts G J u := by omega
  let E := univ \ J
  let f : Fin 67 → Nat := fun t => bareContacts G J t - 2
  have huE : u ∈ E := mem_sdiff.mpr ⟨ mem_univ _,huJ⟩
  have hUex : 4 ≤ f u := by dsimp [f]; omega
  have hFloor := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  have hRawEq := bareDegree_sum_eq_effective_add_excess hJ
  change 84 ≤ ∑ t ∈ E, min (bareContacts G J t) 2 at hFloor
  change (∑ t ∈ J, bareDegree G t) = (∑ t ∈ E, min (bareContacts G J t) 2) +
    (∑ t ∈ E, f t) at hRawEq
  have hEx : (∑ t ∈ E, f t) ≤ 4 := by omega
  have hUErase := sum_erase_add E f huE
  have hRest : (∑ t ∈ E.erase u, f t) = 0 := by omega
  have hRaw88 : (∑ t ∈ J, bareDegree G t) = 88 := by omega
  have hHighEq : (∑ t ∈ J ∩ H, bareDegree G t) = ∑ _t ∈ J ∩ H, (9 : Nat) := by
    have : (∑ t ∈ J ∩ H, bareDegree G t) = 63 := by omega
    simp [this,hJ7]
  have hAll9 := (sum_eq_sum_iff_of_le hHighCap).mp hHighEq
  have hNoEx (t : Fin 67) (htJ : t ∉ J) (htu : t ≠ u) : bareContacts G J t ≤ 2 := by
    have htE : t ∈ E.erase u := mem_erase.mpr ⟨ htu,mem_sdiff.mpr ⟨ mem_univ _,htJ⟩⟩
    have hh := single_le_sum (s := E.erase u) (f := f) (fun _ _ => Nat.zero_le _) htE
    rw [hRest] at hh
    dsimp [f] at hh
    omega
  exact ⟨ J,hJ,hJ12,hJ7,hJX,hJ6,hRet,hCols,hRaw88,hAll9,hNoEx⟩
#print axioms rank_twelve_no_p_ten_mixed_terminal_saturated_round4
end Erdos151.Order67
