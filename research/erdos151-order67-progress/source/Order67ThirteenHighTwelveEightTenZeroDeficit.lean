import Order67ThirteenHighTwelveEightTenHighSum
import Order67ThirteenHighTwelveEightTenFamilyBudget

/-! A zero-deficit terminal selects six family hubs and has excess only at its center. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_raw_ninety_center_saturates
    {G : SimpleGraph (Fin 67)} {J : Finset (Fin 67)} {v : Fin 67}
    (hJ : G.IsIndepSet J) (hFloor : 84 ≤ effective G J)
    (hCap : (∑ x ∈ J, bareDegree G x) ≤ 90) (hTot : 8 ≤ bareContacts G J v) :
    ∀ w ≠ v, bareContacts G J w ≤ 2 := by
  have hvJ := omitted_of_positive_low_contacts (H := ∅) hJ (by simpa using (show 0 < bareContacts G J v by omega))
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  intro w hwv
  by_cases hwJ : w ∈ J
  · have he : J.filter (Bare G w) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxJ,hwx⟩ := mem_filter.mp hx
      exact hJ hwJ hxJ hwx.1.ne hwx.1
    change (J.filter (Bare G w)).card ≤ 2
    simp [he]
  · have hPair := sum_le_sum_of_subset_of_nonneg (s := ({v,w} : Finset (Fin 67))) (t := univ \ J)
      (f := fun x => bareContacts G J x - 2)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
          · exact mem_sdiff.mpr ⟨mem_univ _,hvJ⟩
          · exact mem_sdiff.mpr ⟨mem_univ _,hwJ⟩)
      (by intros; omega)
    simp [Ne.symm hwv] at hPair
    omega

open Classical in
theorem rank_twelve_eight_ten_zero_deficit_terminal
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hv : v ∈ H) (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hJ6 : (J ∩ H).card = 6)
    (hRet : 6 ≤ bareContacts G (J \ H) v) (hTot : 8 ≤ bareContacts G J v)
    (hD : spokeDeficit G H J = 0) :
    J ∩ H = J ∩ eightTenHighs G H ∧ ∀ w ≠ v, bareContacts G J w ≤ 2 := by
  have hNoQ : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 7 :=
    fun x hx hb hc => rank_twelve_seven_eleven_impossible ctx hH hAlpha hx hb hc
  obtain ⟨_,hCount,_⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hv hJ hJ12 hJ6 hRet hTot
  have hSub : J ∩ eightTenHighs G H ⊆ J ∩ H := fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,(filter_subset _ _) (mem_inter.mp hx).2⟩
  have hEq : J ∩ H = J ∩ eightTenHighs G H := by
    symm
    apply eq_of_subset_of_card_le hSub
    omega
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  have hCap := rank_twelve_eight_raw_deficit_bound (I := J) ctx hAlpha
  rw [hJ12,hJ6,hD] at hCap
  exact ⟨hEq,rank_twelve_raw_ninety_center_saturates hJ hFloor hCap hTot⟩

#print axioms rank_twelve_raw_ninety_center_saturates
#print axioms rank_twelve_eight_ten_zero_deficit_terminal
end Erdos151.Order67
