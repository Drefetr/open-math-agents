import Order67ThirteenHighElevenZeroTwelveAException
import Order67WeightedRetainedLowBudget

/-! Thirteen highs of grade nine and seven low spokes are impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective)

open Classical in
theorem rank_eleven_twelve_a_nonzero_exception_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hz : z ∈ H)
    (hA : ∀ x ∈ H.erase z, bareDegree G x = 9 ∧ spokes G H x = 7)
    (hzNot : ¬ (bareDegree G z = 9 ∧ spokes G H z = 7))
    (hzPos : 0 < bareContacts G H z) : False := by
  let M := H.erase z
  have hM12 : M.card = 12 := by rw [card_erase_of_mem hz,hH]
  obtain ⟨hz9,hz5⟩ := rank_eleven_zero_eights_twelve_a_exception c hH hAlpha hZero hz hA hzNot hzPos
  let L := lows H
  have hL : L.card = 54 := by
    change (univ \ H).card = 54
    rw [card_sdiff_of_subset (subset_univ H),card_univ,Fintype.card_fin,hH]
  have hRows (p : Fin 67) (hp : p ∈ M) :
      ∃ R : Finset (Fin 67), R ⊆ L.filter (Bare G p) ∧ R.card = 5 ∧
        (∑ x ∈ R, (bareContacts G H x - 1)) ≤ (if Bare G p z then 0 else 2) := by
    have hpH := (mem_erase.mp hp).2
    obtain ⟨J,hJ,hJ11,hpJ,hJ6,hr,hKeep,_,_⟩ := rank_eleven_zero_eights_twelve_a_terminal
      c hH hAlpha hZero hpH (hA p hp).1 (hA p hp).2 hA
    let R := bareRetainedLows G H J p
    have hR5 : R.card = 5 := hr
    have hSub : R ⊆ L.filter (Bare G p) := by
      intro x hx
      obtain ⟨hxLow,hxp⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hxLow).2⟩,hxp⟩
    refine ⟨R,hSub,hR5,?_⟩
    have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
      (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
    have hCap := bare_terminal_remaining_excess_cap hJ hpH hpJ
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
      (fun x hx => c.spokesCap x (mem_inter.mp hx).2) (floor := 74) hf
    have hh := sum_bareContacts_retained_le_shortage_add_remaining_excess
      (M := H) (m := p) hJ (Subset.rfl : H ⊆ H)
    rw [sum_bareContacts_comm] at hh
    change (∑ x ∈ R, bareContacts G (H.erase p) x) ≤ _ at hh
    have hEq (x : Fin 67) (hx : x ∈ R) : bareContacts G H x - 1 = bareContacts G (H.erase p) x := by
      have hxp := (mem_filter.mp hx).2
      have hpx : Bare G x p := ⟨hxp.1.symm,fun ⟨z,hxz,hzp⟩ => hxp.2 ⟨z,hzp,hxz⟩⟩
      have hin : p ∈ H.filter (Bare G x) := mem_filter.mpr ⟨hpH,hpx⟩
      have he : (H.erase p).filter (Bare G x) = (H.filter (Bare G x)).erase p := by
        ext y
        simp only [mem_filter,mem_erase]
        tauto
      change (H.filter (Bare G x)).card - 1 = ((H.erase p).filter (Bare G x)).card
      rw [he,card_erase_of_mem hin]
    rw [sum_congr rfl hEq]
    let S := J ∩ H
    let d := fun x => 8 - spokes G H x
    have hd (x : Fin 67) (hx : x ∈ S) (hne : x ≠ z) : d x = 1 := by
      have he := (hA x (mem_erase.mpr ⟨hne,(mem_inter.mp hx).2⟩)).2
      simp [d,he]
    have hS6 : S.card = 6 := hJ6
    have hDef : (∑ x ∈ S, d x) = 6 + (if z ∈ S then 2 else 0) := by
      by_cases hzS : z ∈ S
      · have hSum : (∑ x ∈ S.erase z, d x) = 5 := by
          calc
            _ = ∑ _x ∈ S.erase z, (1 : ℕ) := sum_congr rfl fun x hx =>
              hd x (mem_erase.mp hx).2 (mem_erase.mp hx).1
            _ = _ := by rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hzS,hS6]
        have h := sum_erase_add (f := d) S hzS
        have hh : d z = 3 := by simp [d,hz5]
        rw [if_pos hzS]
        omega
      · calc
          _ = ∑ _x ∈ S, (1 : ℕ) := sum_congr rfl fun x hx =>
            hd x hx (fun h => hzS (h ▸ hx))
          _ = _ := by rw [sum_const,smul_eq_mul,mul_one,hS6,if_neg hzS]
    change 74 + R.card + (∑ x ∈ S, d x) + _ + _ ≤ 5 * J.card + S.card + 2 * H.card at hCap
    rw [hR5,hDef,hJ11,hS6,hH] at hCap
    change (∑ x ∈ R, bareContacts G (H.erase p) x) ≤ (if Bare G p z then 0 else 2)
    by_cases hpz : Bare G p z
    · have hzS : z ∈ S := mem_inter.mpr ⟨hKeep (mem_filter.mpr ⟨hz,hpz⟩),hz⟩
      rw [if_pos hpz]
      rw [if_pos hzS] at hCap
      omega
    · rw [if_neg hpz]
      split at hCap <;> omega
  let R := fun p => if hp : p ∈ M then Classical.choose (hRows p hp) else ∅
  have hR (p : Fin 67) (hp : p ∈ M) :
      R p ⊆ L.filter (Bare G p) ∧ (R p).card = 5 ∧
        (∑ x ∈ R p, (bareContacts G H x - 1)) ≤ (if Bare G p z then 0 else 2) := by
    simpa only [R,dif_pos hp] using Classical.choose_spec (hRows p hp)
  have hDeg (x : Fin 67) (hx : x ∈ L) : bareContacts G H x ≤ 5 := by
    have hh := card_le_card (filter_subset_filter (Bare G x) (subset_univ H))
    change bareContacts G H x ≤ bareDegree G x at hh
    exact hh.trans (c.lowGrade x (mem_sdiff.mp hx).2)
  have hBudget := retained_rows_weighted_budget hDeg R (show M ⊆ H from fun _ h => mem_of_mem_erase h)
    (fun p hp => (hR p hp).1)
  have hSp : (∑ p ∈ H, bareContacts G L p) = 89 := by
    have hS : (∑ p ∈ M, bareContacts G L p) = 84 := by
      calc
        _ = ∑ _p ∈ M, (7 : ℕ) := sum_congr rfl fun p hp => (hA p hp).2
        _ = _ := by rw [sum_const,smul_eq_mul,hM12]
    have hh := sum_erase_add (f := bareContacts G L) H hz
    change (∑ p ∈ M, bareContacts G L p) + spokes G H z = _ at hh
    omega
  have hRows60 : (∑ p ∈ M, (R p).card) = 60 := by
    calc
      _ = ∑ _p ∈ M, (5 : ℕ) := sum_congr rfl fun p hp => (hR p hp).2.1
      _ = _ := by rw [sum_const,smul_eq_mul,hM12]
  obtain ⟨p,hp⟩ := card_pos.mp hzPos
  obtain ⟨hpH,hzp⟩ := mem_filter.mp hp
  have hpM : p ∈ M := mem_erase.mpr ⟨hzp.1.ne.symm,hpH⟩
  have hpz : Bare G p z := ⟨hzp.1.symm,fun ⟨x,hxp,hxz⟩ => hzp.2 ⟨x,hxz,hxp⟩⟩
  let cost := fun p => ∑ x ∈ R p, (bareContacts G H x - 1)
  have hp0 : cost p ≤ 0 := by
    have hh := (hR p hpM).2.2
    rw [if_pos hpz] at hh
    exact hh
  have hRest := sum_le_sum (s := M.erase p) (f := cost) (g := fun _ => 2) (fun q hq => by
    have hh := (hR q (mem_of_mem_erase hq)).2.2
    change cost q ≤ _ at hh
    split at hh <;> omega)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hpM,hM12] at hRest
  have hAdd := sum_erase_add (f := cost) M hpM
  rw [hSp,hRows60,hL] at hBudget
  change 2 * 89 + 8 * 60 ≤ 10 * 54 + 5 * (∑ p ∈ M, cost p) at hBudget
  omega

#print axioms rank_eleven_twelve_a_nonzero_exception_impossible
end Erdos151.Order67
