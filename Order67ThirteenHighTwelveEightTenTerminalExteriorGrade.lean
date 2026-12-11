import Order67ThirteenHighTwelveEightTenTerminalFamily

/-! A selected exterior high of grade at most nine in a hub terminal has eight spokes. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eight_ten_terminal_exterior_nine_eight
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hv : v ∈ H) (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hJ6 : (J ∩ H).card = 6)
    (hRet : 6 ≤ bareContacts G (J \ H) v) (hTot : 8 ≤ bareContacts G J v)
    (hx : x ∈ (J ∩ H) \ eightTenHighs G H) (hx9 : bareDegree G x ≤ 9) :
    spokes G H x = 8 := by
  let P := eightTenHighs G H
  let S := J ∩ H
  let T := J ∩ P
  let E := S \ T
  let d (t : Fin 67) := 8 - spokes G H t
  have hPH : P ⊆ H := filter_subset _ _
  have hTS : T ⊆ S := fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,hPH (mem_inter.mp h).2⟩
  have hxS : x ∈ S := (mem_sdiff.mp hx).1
  have hxP : x ∉ P := (mem_sdiff.mp hx).2
  have hxE : x ∈ E := mem_sdiff.mpr ⟨hxS,fun h => hxP (mem_inter.mp h).2⟩
  have hE : E.card + T.card = 6 := by
    have h := card_sdiff_add_card_inter S T
    rw [inter_eq_right.mpr hTS,hJ6] at h
    exact h
  have hxEpos : 0 < E.card := card_pos.mpr ⟨x,hxE⟩
  have hNoQ (t : Fin 67) (ht : t ∈ H) : bareDegree G t = 11 → spokes G H t ≠ 7 :=
    rank_twelve_seven_eleven_impossible ctx hH hAlpha ht
  obtain ⟨hT4,_,hDef⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hv hJ hJ12 hJ6 hRet hTot
  change 4 ≤ T.card at hT4
  have hSon : S.card = 6 := hJ6
  have hGSum : (∑ t ∈ S, bareDegree G t) = (∑ t ∈ T, bareDegree G t) + (∑ t ∈ E, bareDegree G t) := by
    have h := sum_sdiff (f := bareDegree G) hTS
    change (∑ t ∈ E, bareDegree G t) + (∑ t ∈ T, bareDegree G t) = _ at h
    omega
  have hTC : (∑ t ∈ T, bareDegree G t) = 10 * T.card := by
    rw [sum_congr rfl (fun t ht => (mem_filter.mp (mem_inter.mp ht).2).2.2),sum_const,smul_eq_mul,Nat.mul_comm]
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  have hvNot := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hExcess := single_le_sum (s := univ \ J) (f := fun t => bareContacts G J t - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvNot⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ t ∈ J, bareDegree G t) = effective G J + _ at hRaw
  have hCap := ctx.raw_partition_bound J
  have hSize := (card_sdiff_add_card_inter J H).trans hJ12
  change ∑ t ∈ J, bareDegree G t ≤ 5 * (J \ H).card + ∑ t ∈ S, bareDegree G t at hCap
  have hS60 : 60 ≤ ∑ t ∈ S, bareDegree G t := by omega
  have hESp : (∑ t ∈ E, d t) = spokeDeficit G H J := by
    have hTzero : (∑ t ∈ T, d t) = 0 := by
      apply sum_eq_zero
      intro t ht
      simp [d,(mem_filter.mp (mem_inter.mp ht).2).2.1]
    have h := sum_sdiff (f := d) hTS
    change (∑ t ∈ E, d t) + (∑ t ∈ T, d t) = spokeDeficit G H J at h
    omega
  have hSpCap := ctx.spokesCap x (mem_inter.mp hxS).2
  by_contra hx8
  have hDx : 1 ≤ d x := by dsimp [d]; omega
  have hSizeE : E.card = 1 ∨ E.card = 2 := by omega
  rcases hSizeE with hE1 | hE2
  · have hxOnly : E = {x} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hxE) (by rw [hE1,card_singleton])
      |>.symm
    rw [hxOnly,sum_singleton] at hGSum
    omega
  · have hUpper (t : Fin 67) (ht : t ∈ E) : bareDegree G t ≤ 9 + d t := by
      have htS := (mem_sdiff.mp ht).1
      have htH := (mem_inter.mp htS).2
      have htP : t ∉ P := fun h => (mem_sdiff.mp ht).2 (mem_inter.mpr ⟨(mem_inter.mp htS).1,h⟩)
      have ht8 := ctx.spokesCap t htH
      have h18 := ctx.grade_add_spokes_le_eighteen (hAlpha ▸ (by decide : 12 ≤ 13)) htH
      have htD := single_le_sum (s := E) (f := d) (fun _ _ => Nat.zero_le _) ht
      rw [hESp] at htD
      have hNo10 : ¬ (bareDegree G t = 10 ∧ spokes G H t = 8) :=
        fun ⟨h1,h2⟩ => htP (mem_filter.mpr ⟨htH,h2,h1⟩)
      have hNo11 : ¬ (bareDegree G t = 11 ∧ spokes G H t = 7) := fun ⟨h1,h2⟩ => hNoQ t htH h1 h2
      have hNo12 : bareDegree G t ≠ 12 := fun h => by
        have hFive := rank_twelve_eight_degree_twelve_spokes_le_five ctx hH hAlpha htH h
        dsimp [d] at htD
        omega
      have htLe := (bare_degree_le_independence_number G t).trans hAlpha.le
      dsimp [d] at htD ⊢
      omega
    have hRest := sum_le_sum (s := E.erase x) (f := bareDegree G) (g := fun t => 9+d t)
      (fun t ht => hUpper t (mem_of_mem_erase ht))
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hxE,hE2] at hRest
    have hB := sum_erase_add E (bareDegree G) hxE
    have hD := sum_erase_add E d hxE
    rw [hESp] at hD
    omega

#print axioms rank_twelve_eight_ten_terminal_exterior_nine_eight
end Erdos151.Order67
