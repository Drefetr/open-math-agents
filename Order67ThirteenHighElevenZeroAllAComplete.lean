import Order67ThirteenHighElevenZeroAllATerminal
import Order67WeightedRetainedLowBudget

/-! Thirteen highs of grade nine and seven low spokes are impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective)

open Classical in
theorem rank_eleven_all_a_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hA : ∀ x ∈ H, bareDegree G x = 9 ∧ spokes G H x = 7) : False := by
  let L := lows H
  have hL : L.card = 54 := by
    change (univ \ H).card = 54
    rw [card_sdiff_of_subset (subset_univ H),card_univ,Fintype.card_fin,hH]
  have hZero : (isolates G H).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := (mem_filter.mp hx).2
    have hh := (hA x (mem_filter.mp hx).1).2
    omega
  have hRows (p : Fin 67) (hp : p ∈ H) :
      ∃ R : Finset (Fin 67), R ⊆ L.filter (Bare G p) ∧ R.card = 5 ∧
        (∑ x ∈ R, (bareContacts G H x - 1)) ≤ 2 := by
    obtain ⟨J,hJ,hJ11,hpJ,hJ6,hr,_,_,_⟩ := rank_eleven_zero_eights_all_a_terminal
      c hH hAlpha hZero hp (hA p hp).1 (hA p hp).2 hA
    let R := bareRetainedLows G H J p
    have hR5 : R.card = 5 := hr
    have hSub : R ⊆ L.filter (Bare G p) := by
      intro x hx
      obtain ⟨hxLow,hxp⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hxLow).2⟩,hxp⟩
    refine ⟨R,hSub,hR5,?_⟩
    have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
      (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
    have hCap := bare_terminal_remaining_excess_cap hJ hp hpJ
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
      (fun x hx => c.spokesCap x (mem_inter.mp hx).2) (floor := 74) hf
    have hDef : (∑ x ∈ J ∩ H, (8 - bareContacts G (univ \ H) x)) = 6 := by
      calc
        _ = ∑ _x ∈ J ∩ H, (1 : ℕ) := sum_congr rfl fun x hx => by
          change 8 - spokes G H x = 1
          rw [(hA x (mem_inter.mp hx).2).2]
        _ = _ := by rw [sum_const,smul_eq_mul,mul_one,hJ6]
    rw [hDef,hJ11,hJ6,hH,show (bareRetainedLows G H J p).card = 5 from hR5] at hCap
    have hh := sum_bareContacts_retained_le_shortage_add_remaining_excess
      (M := H) (m := p) hJ (Subset.rfl : H ⊆ H)
    rw [sum_bareContacts_comm] at hh
    change (∑ x ∈ R, bareContacts G (H.erase p) x) ≤ _ at hh
    have hEq (x : Fin 67) (hx : x ∈ R) : bareContacts G H x - 1 = bareContacts G (H.erase p) x := by
      have hxp := (mem_filter.mp hx).2
      have hpx : Bare G x p := ⟨hxp.1.symm,fun ⟨z,hxz,hzp⟩ => hxp.2 ⟨z,hzp,hxz⟩⟩
      have hin : p ∈ H.filter (Bare G x) := mem_filter.mpr ⟨hp,hpx⟩
      have he : (H.erase p).filter (Bare G x) = (H.filter (Bare G x)).erase p := by
        ext y
        simp only [mem_filter,mem_erase]
        tauto
      change (H.filter (Bare G x)).card - 1 = ((H.erase p).filter (Bare G x)).card
      rw [he,card_erase_of_mem hin]
    rw [sum_congr rfl hEq]
    change (∑ x ∈ R, bareContacts G (H.erase p) x) ≤ 2
    omega
  let R := fun p => if hp : p ∈ H then Classical.choose (hRows p hp) else ∅
  have hSpec (p : Fin 67) (hp : p ∈ H) :
      R p ⊆ L.filter (Bare G p) ∧ (R p).card = 5 ∧
        (∑ x ∈ R p, (bareContacts G H x - 1)) ≤ 2 := by
    simpa only [R,dif_pos hp] using Classical.choose_spec (hRows p hp)
  have hDeg (x : Fin 67) (hx : x ∈ L) : bareContacts G H x ≤ 5 := by
    have hh := card_le_card (filter_subset_filter (Bare G x) (subset_univ H))
    change bareContacts G H x ≤ bareDegree G x at hh
    exact hh.trans (c.lowGrade x (mem_sdiff.mp hx).2)
  exact weighted_retained_rows_impossible hH hL hDeg (fun x hx => (hA x hx).2) R
    (fun p hp => (hSpec p hp).1) (fun p hp => (hSpec p hp).2.1) (fun p hp => (hSpec p hp).2.2)

#print axioms rank_eleven_all_a_impossible
end Erdos151.Order67
